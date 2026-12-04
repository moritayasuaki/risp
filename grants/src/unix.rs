//! Bind directory descriptors at grant time. Only single entry names are
//! passed to *at calls once bound. None of these calls follows a symlink.
use super::denied;
use std::collections::hash_map::RandomState;
use std::ffi::{CStr, CString, OsStr};
use std::fs::File;
use std::hash::BuildHasher;
use std::io::{self, Read, Seek, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::raw::{c_char, c_int};
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path};
use std::sync::atomic::{AtomicU64, Ordering};

// Values from the supported targets' fcntl.h. Keep other targets fail-closed.
#[cfg(target_os = "macos")]
mod flags {
    pub const DIRECTORY: i32 = 0x100000;
    pub const NOFOLLOW: i32 = 0x100;
    pub const CLOEXEC: i32 = 0x1000000;
    pub const NONBLOCK: i32 = 0x4;
    pub const NOCTTY: i32 = 0x20000;
    pub const INSPECT: i32 = 0x8000; // O_EVTONLY
    pub const CREATE_EXCL: i32 = 0x200 | 0x800;
    pub const ELOOP: i32 = 62;
}
#[cfg(target_os = "linux")]
mod flags {
    #[cfg(target_arch = "aarch64")]
    pub const DIRECTORY: i32 = 0x4000;
    #[cfg(not(target_arch = "aarch64"))]
    pub const DIRECTORY: i32 = 0x10000;
    pub const NOFOLLOW: i32 = DIRECTORY << 1;
    pub const CLOEXEC: i32 = 0x80000;
    pub const NONBLOCK: i32 = 0x800;
    pub const NOCTTY: i32 = 0x100;
    pub const INSPECT: i32 = 0x200000; // O_PATH
    pub const CREATE_EXCL: i32 = 0x40 | 0x80;
    pub const ELOOP: i32 = 40;
}

unsafe extern "C" {
    fn openat(parent: c_int, name: *const c_char, flags: c_int, ...) -> c_int;
    fn renameat(from: c_int, name: *const c_char, to: c_int, target: *const c_char) -> c_int;
    fn unlinkat(parent: c_int, name: *const c_char, flags: c_int) -> c_int;
}

fn name(value: &OsStr) -> io::Result<CString> {
    CString::new(value.as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "NUL in file name"))
}

fn open(parent: &File, name: &CStr, flags: c_int) -> io::Result<File> {
    // SAFETY: parent and the terminated name live through the call. 0600 is
    // the variadic mode argument used for O_CREAT, promoted to an int.
    let fd = unsafe {
        openat(
            parent.as_raw_fd(),
            name.as_ptr(),
            flags | flags::CLOEXEC | flags::NOFOLLOW | flags::NONBLOCK | flags::NOCTTY,
            0o600 as c_int,
        )
    };
    if fd < 0 {
        let err = io::Error::last_os_error();
        if err.raw_os_error() == Some(flags::ELOOP) {
            return Err(denied("symlink in file grant"));
        }
        return Err(err);
    }
    // SAFETY: openat returned a new, uniquely owned descriptor.
    Ok(unsafe { File::from_raw_fd(fd) })
}

fn regular(file: File) -> io::Result<File> {
    if file.metadata()?.is_file() {
        Ok(file)
    } else {
        Err(denied("file grants require a regular file"))
    }
}

pub struct Target {
    parent: File,
    leaf: CString,
    readable: bool,
    input: Option<File>,
}

impl Target {
    pub fn new(raw: &str, read: bool, write: bool) -> io::Result<Self> {
        let path = Path::new(raw);
        let mut components = path.components();
        let Some(Component::Normal(leaf)) = components.next_back() else {
            return Err(denied("file grant requires a file name"));
        };
        if raw.ends_with('/') || raw.ends_with("/.") {
            return Err(denied("file grant requires a file name"));
        }
        let mut parent = File::open(if path.is_absolute() { "/" } else { "." })?;
        for component in components {
            match component {
                Component::Normal(directory) => {
                    parent = open(&parent, &name(directory)?, flags::DIRECTORY)?
                }
                Component::RootDir | Component::CurDir => (),
                _ => return Err(denied("parent traversal in file grant")),
            }
        }
        let leaf = name(leaf)?;
        let input = if read {
            match open(&parent, &leaf, 0).and_then(regular) {
                Err(e) if write && e.kind() == io::ErrorKind::NotFound => None,
                result => Some(result?),
            }
        } else {
            None
        };
        let target = Self {
            parent,
            leaf,
            readable: read,
            input,
        };
        if write {
            target.check_output()?;
        }
        Ok(target)
    }

    fn check_output(&self) -> io::Result<()> {
        // The inspection descriptor supplies metadata without opening an
        // existing device for writing. Publication requires write authority on
        // the parent and atomically replaces the named entry (even a hard link).
        match open(&self.parent, &self.leaf, flags::INSPECT).and_then(regular) {
            Ok(_) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }

    pub fn read(&mut self) -> io::Result<String> {
        let input = self
            .input
            .as_mut()
            .ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        input.rewind()?;
        let mut text = String::new();
        input.read_to_string(&mut text)?;
        Ok(text)
    }

    pub fn write(&mut self, text: &str) -> io::Result<()> {
        self.check_output()?;
        let (temp, mut file) = self.stage()?;
        let parent = self.parent.as_raw_fd();
        let publish = file.write_all(text.as_bytes()).and_then(|()| {
            // SAFETY: both entry names and the pinned directory are live here.
            // renameat replaces a directory entry and never follows its target,
            // even if another actor has exchanged it since check_output.
            if unsafe { renameat(parent, temp.as_ptr(), parent, self.leaf.as_ptr()) } == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        });
        if let Err(error) = publish {
            // SAFETY: this entry was created exclusively by stage().
            unsafe { unlinkat(parent, temp.as_ptr(), 0) };
            return Err(error);
        }
        if self.readable {
            self.input = Some(file);
        }
        Ok(())
    }

    fn stage(&self) -> io::Result<(CString, File)> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let random = RandomState::new();
        for _ in 0..32 {
            let token = random.hash_one(NEXT.fetch_add(1, Ordering::Relaxed));
            let temp = CString::new(format!(".risp-write-{token:016x}")).unwrap();
            if temp == self.leaf {
                continue;
            }
            // O_RDWR lets later reads on a read+write grant see this exact inode.
            match open(&self.parent, &temp, 2 | flags::CREATE_EXCL) {
                Ok(file) => return Ok((temp, file)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not allocate a temporary output",
        ))
    }
}
