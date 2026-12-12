//! Linux editor worker. Keep construction of the seccomp filter independent
//! of the build host so both supported ABIs can be checked on every platform.
//! Numbers from Linux UAPI audit.h, seccomp.h, asm/unistd_64.h (x86-64)
//! and asm-generic/unistd.h (AArch64).

const X86_64: u32 = 0xc000003e;
const AARCH64: u32 = 0xc00000b7;

#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct Insn {
    pub(super) code: u16,
    pub(super) jt: u8,
    pub(super) jf: u8,
    pub(super) k: u32,
}

const fn op(code: u16, k: u32) -> Insn {
    Insn {
        code,
        k,
        jt: 0,
        jf: 0,
    }
}

const fn eq(k: u32, jt: u8, jf: u8) -> Insn {
    Insn {
        code: 0x15,
        k,
        jt,
        jf,
    }
}

const fn bits(k: u32, jt: u8, jf: u8) -> Insn {
    Insn {
        code: 0x45,
        k,
        jt,
        jf,
    }
}

pub(super) fn filter(arch: u32) -> Vec<Insn> {
    const ALLOW: Insn = op(0x06, 0x7fff0000);
    const EPERM: Insn = op(0x06, 0x00050001);
    const KILL: Insn = op(0x06, 0x80000000);
    // BPF_LD | BPF_W | BPF_ABS. The two supported ABIs are little endian,
    // so these offsets read the low word of each int argument.
    const ARCH: Insn = op(0x20, 4);
    const NR: Insn = op(0x20, 0);
    const FD: Insn = op(0x20, 16);
    const PROT: Insn = op(0x20, 32);
    const FLAGS: Insn = op(0x20, 40);
    const PROT_EXEC: u32 = 4;
    const MAP_ANONYMOUS: u32 = 0x20;

    let (read, write, writev, mmap, mprotect, runtime) = match arch {
        // Runtime calls, in order: munmap, brk, mremap, madvise, exit,
        // exit_group, futex, clock_gettime and getrandom (hash table seeds).
        X86_64 => (0, 1, 20, 9, 10, [11, 12, 25, 28, 60, 231, 202, 228, 318]),
        AARCH64 => (
            63,
            64,
            66,
            222,
            226,
            [215, 214, 216, 233, 93, 94, 98, 113, 278],
        ),
        _ => return vec![KILL],
    };
    let mut program = vec![ARCH, eq(arch, 1, 0), KILL, NR];
    let mut case = |nr, rules: &[Insn]| {
        program.push(eq(nr, 0, rules.len() as u8));
        program.extend_from_slice(rules);
    };
    case(read, &[FD, eq(0, 0, 1), ALLOW, EPERM]);
    for output in [write, writev] {
        case(output, &[FD, eq(1, 1, 0), eq(2, 0, 1), ALLOW, EPERM]);
    }
    case(
        mmap,
        &[
            PROT,
            bits(PROT_EXEC, 0, 1),
            EPERM,
            FLAGS,
            bits(MAP_ANONYMOUS, 0, 1),
            ALLOW,
            EPERM,
        ],
    );
    case(mprotect, &[PROT, bits(PROT_EXEC, 0, 1), EPERM, ALLOW]);
    for nr in runtime {
        case(nr, &[ALLOW]);
    }
    // Includes x32, files, sockets, process creation, exec, signals,
    // descriptor duplication, loading more filters and changing limits.
    program.push(EPERM);
    program
}

#[cfg(target_os = "linux")]
pub use runtime::{enter, Budget};

#[cfg(target_os = "linux")]
mod runtime {
    use super::{filter, Insn, AARCH64, X86_64};
    use crate::repl::limits::{
        cap, CPU_EXIT, CPU_SECONDS, LINUX_HARD_SECONDS, MEMORY, MEMORY_EXIT,
    };
    use std::{
        alloc::{GlobalAlloc, Layout, System},
        ffi::{c_int, c_long},
        io,
        sync::atomic::{AtomicBool, Ordering::Relaxed},
    };

    #[repr(C)]
    struct Program {
        len: u16,
        instructions: *const Insn,
    }

    #[repr(C)]
    struct Limit {
        soft: u64,
        hard: u64,
    }

    unsafe extern "C" {
        fn syscall(number: c_long, ...) -> c_long;
        fn prctl(option: c_int, ...) -> c_int;
        fn getrlimit(resource: c_int, limit: *mut Limit) -> c_int;
        fn setrlimit(resource: c_int, limit: *const Limit) -> c_int;
        fn signal(sig: c_int, handler: extern "C" fn(c_int)) -> usize;
        fn _exit(code: c_int) -> !;
    }

    extern "C" fn cpu_exhausted(_: c_int) {
        unsafe { _exit(CPU_EXIT) }
    }

    // RLIMIT_AS covers the whole process. Convert allocator failure into a
    // stable editor exit status before Rust can abort or try to print an OOM.
    static RESTRICTED: AtomicBool = AtomicBool::new(false);
    pub struct Budget;

    fn checked(p: *mut u8) -> *mut u8 {
        if p.is_null() && RESTRICTED.load(Relaxed) {
            unsafe { _exit(MEMORY_EXIT) }
        }
        p
    }

    // SAFETY: forward the caller's pointers, sizes and alignment unchanged.
    unsafe impl GlobalAlloc for Budget {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            checked(unsafe { System.alloc(layout) })
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            checked(unsafe { System.alloc_zeroed(layout) })
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { System.dealloc(ptr, layout) }
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            checked(unsafe { System.realloc(ptr, layout, new_size) })
        }
    }

    fn limit(resource: c_int, soft: u64, hard: u64) -> io::Result<()> {
        let mut old = Limit { soft: 0, hard: 0 };
        if unsafe { getrlimit(resource, &mut old) } != 0 {
            return Err(io::Error::last_os_error());
        }
        let cap = Limit {
            soft: cap(old.soft, soft),
            hard: cap(old.hard, hard),
        };
        if unsafe { setrlimit(resource, &cap) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    /// On any error the worker must exit before parsing input.
    ///
    /// # Safety
    /// Use only in a fresh single-use worker. No Rust objects may still own
    /// descriptors above 2 because close_range revokes all of them.
    pub unsafe fn enter() -> io::Result<()> {
        let (arch, seccomp, sigprocmask): (u32, c_long, c_long) = if cfg!(all(
            target_arch = "x86_64",
            target_pointer_width = "64",
            target_endian = "little"
        )) {
            (X86_64, 317, 14)
        } else if cfg!(all(
            target_arch = "aarch64",
            target_pointer_width = "64",
            target_endian = "little"
        )) {
            (AARCH64, 277, 135)
        } else {
            return Err(io::Error::other("unsupported Linux worker ABI"));
        };
        const PR_SET_NO_NEW_PRIVS: c_int = 38;
        const SYS_CLOSE_RANGE: c_long = 436;
        const RLIMIT_CPU: c_int = 0;
        const RLIMIT_CORE: c_int = 4;
        const RLIMIT_AS: c_int = 9;
        const SIGXCPU: c_int = 24;
        const SIG_UNBLOCK: c_long = 1;
        const SECCOMP_SET_MODE_FILTER: c_long = 1;
        const SECCOMP_FILTER_FLAG_TSYNC: c_long = 1;

        // Linux 5.9+ close_range removes even handles above a lowered NOFILE
        // limit. Unsupported kernels and inherited restrictions fail closed.
        if unsafe { syscall(SYS_CLOSE_RANGE, 3u32, u32::MAX, 0u32) } != 0
            || unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1usize, 0usize, 0usize, 0usize) } != 0
        {
            return Err(io::Error::last_os_error());
        }
        let cpu_mask = 1u64 << (SIGXCPU - 1);
        if unsafe { signal(SIGXCPU, cpu_exhausted) } == usize::MAX
            || unsafe {
                syscall(
                    sigprocmask,
                    SIG_UNBLOCK,
                    &cpu_mask as *const u64,
                    0usize,
                    8usize,
                )
            } != 0
        {
            return Err(io::Error::last_os_error());
        }
        limit(RLIMIT_CORE, 0, 0)?;
        limit(RLIMIT_CPU, CPU_SECONDS, LINUX_HARD_SECONDS)?;
        RESTRICTED.store(true, Relaxed);
        limit(RLIMIT_AS, MEMORY as u64, MEMORY as u64)?;

        let instructions = filter(arch);
        let program = Program {
            len: instructions.len() as u16,
            instructions: instructions.as_ptr(),
        };
        // TSYNC can return a positive thread ID if synchronization failed.
        // The kernel copies the program during this call.
        match unsafe {
            syscall(
                seccomp,
                SECCOMP_SET_MODE_FILTER,
                SECCOMP_FILTER_FLAG_TSYNC,
                &program as *const Program,
            )
        } {
            0 => Ok(()),
            -1 => Err(io::Error::last_os_error()),
            _ => Err(io::Error::other("cannot synchronize seccomp filter")),
        }
    }
}
