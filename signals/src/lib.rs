//! Opt-in process-wide cancellation notification for a Risp runtime host.
//! SIGINT and SIGTERM have independent registrations and a shared pending flag.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;

static PENDING: AtomicBool = AtomicBool::new(false);
static INTERRUPT_INSTALLED: Mutex<bool> = Mutex::new(false);
static TERMINATION_INSTALLED: Mutex<bool> = Mutex::new(false);

#[derive(Clone, Copy)]
enum Signal {
    Interrupt,
    Termination,
}

/// Install the interrupt handler for the lifetime of this process. Calling
/// this twice preserves any notification that arrived between the calls.
pub fn enable_interrupts() -> io::Result<()> {
    register(Signal::Interrupt, &INTERRUPT_INSTALLED)
}

/// Opt in to cooperative service shutdown on Linux and macOS. All installed
/// signals share the flag consumed by `take_interrupt`.
pub fn enable_termination() -> io::Result<()> {
    register(Signal::Termination, &TERMINATION_INSTALLED)
}

fn register(signal: Signal, state: &Mutex<bool>) -> io::Result<()> {
    let mut installed = state.lock().unwrap_or_else(|err| err.into_inner());
    if !*installed {
        install(signal)?;
        *installed = true;
    }
    Ok(())
}

/// Consume all configured cancellation signals received since the previous poll.
pub fn take_interrupt() -> bool {
    PENDING.swap(false, Ordering::Relaxed)
}

// Both platforms provide BSD-style persistent signal() handlers. SIGINT=2,
// SIGTERM=15 and SIG_ERR=(handler_t)-1 are part of their C ABIs.
#[cfg(any(target_os = "macos", target_os = "linux"))]
fn install(request: Signal) -> io::Result<()> {
    use std::ffi::{c_int, c_void};
    extern "C" fn interrupted(_: c_int) {
        // The handler performs one lock-free atomic store only.
        PENDING.store(true, Ordering::Relaxed);
    }
    unsafe extern "C" {
        fn signal(sig: c_int, handler: extern "C" fn(c_int)) -> *mut c_void;
    }
    let number = match request {
        Signal::Interrupt => 2,
        Signal::Termination => 15,
    };
    // SAFETY: both signal numbers are valid, and the callback remains valid for the
    // process lifetime. The previous disposition is inspected as an opaque
    // pointer and never dereferenced or called.
    if unsafe { signal(number, interrupted) } as usize == usize::MAX {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(windows)]
fn install(request: Signal) -> io::Result<()> {
    if let Signal::Termination = request {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "SIGTERM handling is unavailable on Windows",
        ));
    }
    extern "system" fn interrupted(kind: u32) -> i32 {
        if kind == 0 {
            // CTRL_C_EVENT
            PENDING.store(true, Ordering::Relaxed);
            1
        } else {
            0
        }
    }
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn SetConsoleCtrlHandler(handler: extern "system" fn(u32) -> i32, add: i32) -> i32;
    }
    // SAFETY: the callback has the documented console control handler ABI
    // and static lifetime. All other console events retain their disposition.
    if unsafe { SetConsoleCtrlHandler(interrupted, 1) } == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux", windows)))]
fn install(_: Signal) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "cancellation signal handling is unavailable on this target",
    ))
}
