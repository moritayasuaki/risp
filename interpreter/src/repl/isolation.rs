//! Process-local macOS restrictions for the editor's single-use workers.
//! Install before parsing the private snapshot or accepting interaction input.
//! The profile and limits are fixed by this executable, never by the program.
use super::limits::{
    admits, cap, sample_status, CPU_EXIT, CPU_SECONDS, ISOLATION_EXIT, MEMORY, MEMORY_EXIT,
    SAMPLE_MS,
};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    ffi::{c_char, c_int, CStr},
    io,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
    thread,
    time::Duration,
};

// Darwin sys/resource.h, sys/signal.h, libproc.h and sandbox.h.
const RLIMIT_CPU: c_int = 0;
const RLIMIT_CORE: c_int = 4;
const SIGXCPU: c_int = 24;
const SIG_UNBLOCK: c_int = 2;
const PROC_PIDLISTFDS: c_int = 1;
const CLOCK_PROCESS_CPUTIME_ID: c_int = 12;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Descriptor {
    fd: i32,
    kind: u32,
}

#[repr(C)]
struct Limit {
    soft: u64,
    hard: u64,
}

#[derive(Default)]
#[repr(C)]
struct UsageV0 {
    uuid: [u8; 16],
    user: u64,
    system: u64,
    wakeups: u64,
    interrupts: u64,
    pageins: u64,
    wired: u64,
    resident: u64,
    footprint: u64,
    start: u64,
    exit: u64,
}

unsafe extern "C" {
    fn sandbox_init(profile: *const c_char, flags: u64, error: *mut *mut c_char) -> c_int;
    fn sandbox_free_error(error: *mut c_char);
    fn proc_pidinfo(
        pid: c_int,
        flavor: c_int,
        arg: u64,
        buf: *mut Descriptor,
        size: c_int,
    ) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn getrlimit(resource: c_int, limit: *mut Limit) -> c_int;
    fn setrlimit(resource: c_int, limit: *const Limit) -> c_int;
    fn signal(signum: c_int, handler: extern "C" fn(c_int)) -> usize;
    fn sigprocmask(how: c_int, set: *const u32, old: *mut u32) -> c_int;
    fn proc_pid_rusage(pid: c_int, flavor: c_int, usage: *mut UsageV0) -> c_int;
    fn clock_gettime_nsec_np(clock: c_int) -> u64;
    fn _exit(status: c_int) -> !;
}

// _exit is async-signal-safe. It cannot re-enter the allocator, block on a
// full transcript pipe, or wait for destructors in a resource-starved guest.
extern "C" fn cpu_exhausted(_: c_int) {
    unsafe { _exit(CPU_EXIT) }
}

// macOS RLIMIT_AS does not reliably bound the heap. Reject growth before
// allocating, even for a single large request that would outpace sampling.
// Account from process startup, including the snapshot and pre-existing
// allocations whose later release would otherwise underflow the counter.
static LIVE: AtomicUsize = AtomicUsize::new(0);
static ENFORCE: AtomicBool = AtomicBool::new(false);

pub struct Budget;

fn reserve(size: usize) {
    if !ENFORCE.load(Relaxed) {
        LIVE.fetch_add(size, Relaxed);
        return;
    }
    // Do not publish a reservation before checking it. Atomic retries
    // recheck against the winning thread's new balance.
    if LIVE
        .fetch_update(Relaxed, Relaxed, |live| {
            admits(live, size).then(|| live + size)
        })
        .is_err()
    {
        unsafe { _exit(MEMORY_EXIT) }
    }
}

fn release(size: usize) {
    LIVE.fetch_sub(size, Relaxed);
}

fn checked(ptr: *mut u8, reserved: usize) -> *mut u8 {
    if ptr.is_null() {
        if ENFORCE.load(Relaxed) {
            unsafe { _exit(MEMORY_EXIT) }
        }
        release(reserved);
    }
    ptr
}

// SAFETY: forward the caller's exact pointers, sizes and alignments to System.
// A failed growth request keeps the previous allocation and its accounting.
unsafe impl GlobalAlloc for Budget {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        reserve(layout.size());
        checked(unsafe { System.alloc(layout) }, layout.size())
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        reserve(layout.size());
        checked(unsafe { System.alloc_zeroed(layout) }, layout.size())
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) };
        release(layout.size());
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let growth = size.saturating_sub(layout.size());
        reserve(growth);
        let new = checked(unsafe { System.realloc(ptr, layout, size) }, growth);
        if !new.is_null() {
            release(layout.size().saturating_sub(size));
        }
        new
    }
}

fn limit(resource: c_int, maximum: u64) -> io::Result<()> {
    let mut old = Limit { soft: 0, hard: 0 };
    if unsafe { getrlimit(resource, &mut old) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let value = cap(cap(maximum, old.soft), old.hard);
    let cap = Limit {
        soft: value,
        hard: value,
    };
    if unsafe { setrlimit(resource, &cap) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

// Inspect the actual table, including inherited descriptors above the current
// soft limit. Drain in batches and verify that only stdio remains. No other
// thread or live Rust handle can be using these descriptors (see enter).
unsafe fn console_only() -> io::Result<()> {
    let mut fds = [Descriptor::default(); 64];
    loop {
        let bytes = unsafe {
            proc_pidinfo(
                std::process::id() as c_int,
                PROC_PIDLISTFDS,
                0,
                fds.as_mut_ptr(),
                size_of_val(&fds) as c_int,
            )
        };
        if bytes <= 0 {
            return Err(io::Error::last_os_error());
        }
        if bytes as usize % size_of::<Descriptor>() != 0 {
            return Err(io::Error::other("incomplete file descriptor list"));
        }
        let mut closed = false;
        for descriptor in &fds[..bytes as usize / size_of::<Descriptor>()] {
            if descriptor.fd > 2 {
                if unsafe { close(descriptor.fd) } != 0 {
                    return Err(io::Error::last_os_error());
                }
                closed = true;
            }
        }
        if !closed {
            return Ok(());
        }
    }
}

fn sandbox() -> io::Result<()> {
    // Explicit deny-default Seatbelt policy. Existing stdio pipes continue
    // working. No path, network, process-launch, or service exceptions.
    let profile = super::limits::MAC_PROFILE;
    let mut error = std::ptr::null_mut();
    let rc = unsafe { sandbox_init(profile.as_ptr(), 0, &mut error) };
    if rc != 0 {
        let reason = if error.is_null() {
            io::Error::last_os_error().to_string()
        } else {
            let msg = unsafe { CStr::from_ptr(error) }
                .to_string_lossy()
                .into_owned();
            unsafe { sandbox_free_error(error) };
            msg
        };
        return Err(io::Error::other(format!(
            "cannot install macOS sandbox: {reason}"
        )));
    }
    Ok(())
}

// Also monitor native allocations, retained pages and stack growth using the
// kernel's physical footprint. CPU time excludes time waiting on stdin.
fn sample() -> io::Result<()> {
    let mut usage = UsageV0::default();
    if unsafe { proc_pid_rusage(std::process::id() as c_int, 0, &mut usage) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let cpu = unsafe { clock_gettime_nsec_np(CLOCK_PROCESS_CPUTIME_ID) };
    match sample_status(usage.footprint, cpu) {
        0 => Ok(()),
        ISOLATION_EXIT => Err(io::Error::other("process memory measurement unavailable")),
        status => unsafe { _exit(status) },
    }
}

/// Call only in a fresh CLI worker. A setup error must end the worker.
///
/// # Safety
/// The process must be single-threaded. All descriptors above stderr must
/// be unowned, as they will be closed before installing the sandbox.
pub unsafe fn enter() -> io::Result<()> {
    unsafe { console_only() }?;
    if LIVE.load(Relaxed) == 0 {
        return Err(io::Error::other("memory accounting unavailable"));
    }
    ENFORCE.store(true, Relaxed);
    if LIVE.load(Relaxed) > MEMORY {
        unsafe { _exit(MEMORY_EXIT) }
    }
    limit(RLIMIT_CORE, 0)?;
    let cpu_mask = 1u32 << (SIGXCPU - 1);
    if unsafe { signal(SIGXCPU, cpu_exhausted) } == usize::MAX
        || unsafe { sigprocmask(SIG_UNBLOCK, &cpu_mask, std::ptr::null_mut()) } != 0
    {
        return Err(io::Error::last_os_error());
    }
    limit(RLIMIT_CPU, CPU_SECONDS)?;
    sandbox()?;
    sample()?;
    thread::Builder::new().spawn(|| loop {
        thread::sleep(Duration::from_millis(SAMPLE_MS));
        if sample().is_err() {
            unsafe { _exit(ISOLATION_EXIT) }
        }
    })?;
    Ok(())
}
