//! Exercise the actual seccomp program on either build host. On Linux also
//! install it in a disposable process and test operations below HostIo.
#[path = "../src/repl/linux.rs"]
mod linux;
#[cfg(target_os = "linux")]
use risp_interpreter::repl;

// Minimal classic BPF interpreter for the four instructions in the filter.
fn check(filter: &[linux::Insn], arch: u32, nr: u32, args: [u32; 4]) -> u32 {
    let mut data = [0u32; 16];
    data[0] = nr;
    data[1] = arch;
    for (j, value) in args.into_iter().enumerate() {
        data[4 + 2 * j] = value;
    }
    let mut a = 0;
    let mut pc = 0;
    loop {
        let i = &filter[pc];
        pc += 1;
        match i.code {
            0x20 => a = data[(i.k / 4) as usize],
            0x15 | 0x45 => {
                let yes = if i.code == 0x15 {
                    a == i.k
                } else {
                    a & i.k != 0
                };
                pc += if yes { i.jt } else { i.jf } as usize;
            }
            0x06 => return i.k,
            _ => panic!("unexpected BPF instruction"),
        }
    }
}

const ALLOW: u32 = 0x7fff0000;
const DENY: u32 = 0x00050001; // errno EPERM
const KILL: u32 = 0x80000000;
const X86: u32 = 0xc000003e;
const ARM: u32 = 0xc00000b7;

#[test]
fn given_a_restricted_worker_then_only_console_fds_work_in_the_correct_direction() {
    for (arch, read, write, writev) in [(X86, 0, 1, 20), (ARM, 63, 64, 66)] {
        let policy = linux::filter(arch);
        for fd in [0, 1, 2, 3, 27, u32::MAX] {
            let args = [fd, 0, 0, 0];
            assert_eq!(
                check(&policy, arch, read, args),
                if fd == 0 { ALLOW } else { DENY }
            );
            for call in [write, writev] {
                assert_eq!(
                    check(&policy, arch, call, args),
                    if matches!(fd, 1 | 2) { ALLOW } else { DENY }
                );
            }
        }
    }
}

#[test]
fn given_an_alternate_abi_or_unlisted_call_then_the_worker_has_no_access() {
    for (arch, allowed) in [
        (X86, &[9, 10, 11, 12, 25, 28, 60, 202, 228, 231, 318][..]),
        (
            ARM,
            &[93, 94, 98, 113, 214, 215, 216, 222, 226, 233, 278][..],
        ),
    ] {
        let policy = linux::filter(arch);
        for nr in 0..1024 {
            let args = [7, 0, 3, 0x22];
            let result = if allowed.contains(&nr) { ALLOW } else { DENY };
            assert_eq!(check(&policy, arch, nr, args), result, "{arch:x} {nr}");
            assert_eq!(check(&policy, arch, nr | 0x40000000, args), DENY);
            assert_eq!(check(&policy, arch ^ 1, nr, args), KILL);
        }
    }
}

#[test]
fn given_an_allocation_then_file_mappings_and_executable_memory_are_denied() {
    for (arch, mmap, mprotect) in [(X86, 9, 10), (ARM, 222, 226)] {
        let policy = linux::filter(arch);
        assert_eq!(check(&policy, arch, mmap, [0, 4096, 3, 2]), DENY);
        for call in [mmap, mprotect] {
            assert_eq!(check(&policy, arch, call, [0, 4096, 3, 0x22]), ALLOW);
            assert_eq!(check(&policy, arch, call, [0, 4096, 5, 0x22]), DENY);
        }
    }
}

#[cfg(all(
    target_os = "linux",
    target_pointer_width = "64",
    target_endian = "little",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod native {
    use super::linux;
    use std::{
        fs,
        io::Write,
        net::UdpSocket,
        os::fd::IntoRawFd,
        process::{Command, Stdio},
        time::{Duration, Instant},
    };

    #[global_allocator]
    static ALLOCATOR: linux::Budget = linux::Budget;

    #[test]
    fn worker() {
        let Ok(mode) = std::env::var("RISP_LINUX_TEST") else {
            return;
        };
        let path = std::env::var_os("RISP_PROBE_PATH").unwrap();
        let fd = fs::File::open(&path).unwrap().into_raw_fd();
        assert!(fd > 2);
        // SAFETY: dedicated child. The raw handle has no remaining owner.
        unsafe { linux::enter() }.unwrap();
        match mode.as_str() {
            "console" => {
                unsafe extern "C" {
                    fn read(fd: i32, buffer: *mut u8, length: usize) -> isize;
                }
                let mut byte = 0u8;
                assert_eq!(unsafe { read(fd, &mut byte, 1) }, -1);
                assert!(fs::read(&path).is_err());
                assert!(fs::write(&path, b"changed").is_err());
                assert!(Command::new("/bin/true").status().is_err());
                assert!(UdpSocket::bind(("127.0.0.1", 0)).is_err());
                let mut message = String::new();
                std::io::stdin().read_line(&mut message).unwrap();
                assert_eq!(message, "from editor\n");
                eprintln!("console works");
                std::process::exit(0);
            }
            "memory" => {
                std::hint::black_box(Vec::<u8>::with_capacity(256 * 1024 * 1024));
            }
            "cpu" => loop {
                std::hint::spin_loop()
            },
            _ => panic!("unknown test"),
        }
    }

    #[test]
    fn given_a_native_worker_then_os_limits_apply_even_without_host_io() {
        let dir = std::env::temp_dir().join(format!("risp-secc-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("note");
        fs::write(&path, "unchanged").unwrap();
        for (mode, code) in [("console", 0), ("memory", 123), ("cpu", 124)] {
            let mut worker = Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "native::worker",
                    "--nocapture",
                    "--test-threads=1",
                ])
                .env("RISP_LINUX_TEST", mode)
                .env("RISP_PROBE_PATH", &path)
                .stdin(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            worker
                .stdin
                .take()
                .unwrap()
                .write_all(b"from editor\n")
                .unwrap();
            let deadline = Instant::now() + Duration::from_secs(30);
            while worker.try_wait().unwrap().is_none() {
                if Instant::now() >= deadline {
                    let _ = worker.kill();
                    let _ = worker.wait();
                    panic!("{mode} timed out");
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            let result = worker.wait_with_output().unwrap();
            let log = String::from_utf8_lossy(&result.stderr);
            assert_eq!(result.status.code(), Some(code), "{mode}: {log}");
            if mode == "console" {
                assert!(log.contains("console works"), "{log}");
            }
            assert_eq!(fs::read_to_string(&path).unwrap(), "unchanged");
        }
        fs::remove_file(path).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
