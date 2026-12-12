//! Test real macOS operations in disposable processes, bypassing the risp
//! HostIo interface. No test command or privilege switch exists in the CLI.
#![cfg(target_os = "macos")]

use risp_interpreter::repl::isolation;
use std::{
    alloc::{GlobalAlloc, Layout, System},
    fs,
    io::{Read, Write},
    net::UdpSocket,
    os::{
        fd::{IntoRawFd, OwnedFd},
        unix::net::UnixStream,
    },
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

#[global_allocator]
static ALLOCATOR: isolation::Budget = isolation::Budget;

#[test]
fn sandbox_worker() {
    let Ok(scenario) = std::env::var("RISP_ISOLATION_TEST") else {
        return;
    };
    let path = std::env::var("RISP_ISOLATION_FILE").unwrap();
    assert_eq!(fs::read_to_string(&path).unwrap(), "unchanged");
    // Model inherited capabilities, including a table larger than one batch.
    let inherited: Vec<_> = (0..80)
        .map(|_| fs::File::open(&path).unwrap().into_raw_fd())
        .collect();
    // SAFETY: this single worker runs alone. We transferred ownership of
    // all non-console descriptors above, so the sandbox can close them.
    unsafe { isolation::enter() }.expect("OS isolation failed");
    unsafe extern "C" {
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn getrlimit(resource: i32, limit: *mut [u64; 2]) -> i32;
    }
    const F_GETFD: i32 = 1;
    const EBADF: i32 = 9;
    for fd in inherited {
        assert_eq!(unsafe { fcntl(fd, F_GETFD) }, -1);
        assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(EBADF));
    }
    // The kernel itself also enforces these ceilings, independently of the
    // monitor thread. Both soft and hard limits must be in place.
    const RLIMIT_CPU: i32 = 0;
    const RLIMIT_CORE: i32 = 4;
    for (resource, maximum) in [(RLIMIT_CPU, 5), (RLIMIT_CORE, 0)] {
        let mut limit = [u64::MAX; 2];
        assert_eq!(unsafe { getrlimit(resource, &mut limit) }, 0);
        assert!(limit[0] <= maximum && limit[1] <= maximum);
    }
    match scenario.as_str() {
        "authority" => {
            // Given a previously readable and writable private file and
            // an already-open handle, when the worker enters its sandbox,
            // then both ambient and inherited access are gone.
            assert!(fs::read(&path).is_err());
            assert!(fs::write(&path, "changed").is_err());
            assert!(Command::new("/usr/bin/true").status().is_err());
            assert!(UdpSocket::bind(("127.0.0.1", 0)).is_err());
            // The same private pipes used by the editor still work.
            let mut line = String::new();
            std::io::stdin().read_line(&mut line).unwrap();
            assert_eq!(line, "from editor\n");
            eprintln!("console only");
        }
        "heap" => {
            // Even a single uncommitted allocation must respect the budget.
            let data = Vec::<u8>::with_capacity(256 * 1024 * 1024 + 1);
            std::hint::black_box(data);
        }
        "grow" => {
            // No individual request exceeds the limit. Growing an existing
            // buffer must still account for other live, zeroed allocations.
            let half = 128 * 1024 * 1024;
            let first = vec![0u8; half];
            let mut second = Vec::<u8>::with_capacity(16);
            second.reserve_exact(half);
            std::hint::black_box((first, second));
        }
        "idle" => {
            // Releasing buffers refunds their space. Waiting for a user
            // longer than the CPU budget must leave the session available.
            for _ in 0..64 {
                std::hint::black_box(Vec::<u8>::with_capacity(8 * 1024 * 1024));
            }
            thread::sleep(Duration::from_millis(5200));
        }
        "native" => {
            // Foreign libraries allocate outside Rust's global allocator.
            // Fault in ordinary native pages so the kernel reports them to
            // the watchdog, even when the guest then waits without using CPU.
            let layout = Layout::array::<u8>(256 * 1024 * 1024).unwrap();
            let pages = unsafe { System.alloc(layout) };
            assert!(!pages.is_null());
            for i in (0..layout.size()).step_by(4096) {
                unsafe { pages.add(i).write_volatile(1) };
            }
            thread::sleep(Duration::from_secs(2));
            unsafe { System.dealloc(pages, layout) };
        }
        "cpu" => loop {
            std::hint::spin_loop()
        },
        _ => panic!("unknown scenario"),
    }
}

fn run(scenario: &str, expected: i32) {
    let dir =
        std::env::temp_dir().join(format!("risp-isolation-{}-{scenario}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("note.txt");
    fs::write(&file, "unchanged").unwrap();
    let (mut reader, writer) = UnixStream::pair().unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "sandbox_worker",
            "--nocapture",
            "--test-threads=1",
        ])
        .env("RISP_ISOLATION_TEST", scenario)
        .env("RISP_ISOLATION_FILE", &file)
        .stdin(Stdio::piped())
        .stdout(OwnedFd::from(writer.try_clone().unwrap()))
        .stderr(OwnedFd::from(writer))
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"from editor\n")
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(25);
    let exit = loop {
        if let Some(exit) = child.try_wait().unwrap() {
            break exit;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("isolated {scenario} probe timed out");
        }
        thread::sleep(Duration::from_millis(10));
    };
    let mut output = String::new();
    reader.read_to_string(&mut output).unwrap();
    let contents = fs::read_to_string(&file).unwrap();
    fs::remove_file(file).unwrap();
    fs::remove_dir(dir).unwrap();
    assert_eq!(exit.code(), Some(expected), "{scenario}: {exit}\n{output}");
    assert_eq!(contents, "unchanged");
    if scenario == "authority" {
        assert!(output.contains("console only"), "{output}");
    }
}

#[test]
fn given_a_restricted_worker_then_only_editor_streams_remain() {
    run("authority", 0);
}

#[test]
fn given_an_oversized_allocation_then_the_worker_stops() {
    run("heap", 123);
}

#[test]
fn given_two_buffers_then_their_combined_growth_is_limited() {
    run("grow", 123);
}

#[test]
fn given_freed_buffers_and_idle_time_then_a_session_can_continue() {
    run("idle", 0);
}

#[test]
fn given_native_memory_growth_then_the_worker_stops() {
    run("native", 123);
}

#[test]
fn given_a_busy_loop_then_the_cpu_limit_stops_it() {
    run("cpu", 124);
}

// The inner process must refuse to inspect even a parseable greeting if it
// cannot install its own profile. sandbox-exec is only a test fixture here.
#[test]
fn given_an_existing_sandbox_then_no_worker_falls_back_to_execution() {
    let wrapper = std::path::Path::new("/usr/bin/sandbox-exec");
    if !wrapper.exists() {
        return;
    }
    use risp_interpreter::{HostIo, ProcessHost};
    let mut owner = ProcessHost::default();
    let snapshot = owner.temp_file().unwrap();
    fs::write(&snapshot, r#"(print "unexpected greeting")"#).unwrap();
    for (flag, extra) in [
        ("--editor-buffer", &[][..]),
        ("--check-editor-buffer", &[][..]),
        ("--inspect-editor-buffer", &["math", "0"][..]),
    ] {
        let out = Command::new(wrapper)
            .args([
                "-p",
                "(version 1)(allow default)(deny file-write*)",
                env!("CARGO_BIN_EXE_risp"),
                "repl",
                flag,
                "draft.risp",
                &snapshot,
            ])
            .args(extra)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(125), "{out:?}");
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("Restricted worker unavailable"));
    }
}
