//! Exact, caller-supplied file grants. Shared by the interpreter and both
//! native backends. Guest strings are opaque grant names, never ambient paths.
use std::collections::BTreeMap;
use std::io::{self, Write};

mod invocation;
pub use invocation::Invocation;

#[cfg(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
))]
#[path = "unix.rs"]
mod platform;

#[cfg(not(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
)))]
mod platform {
    use super::*;
    pub struct Target;
    impl Target {
        pub fn new(_: &str, _: bool, _: bool) -> io::Result<Self> {
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "restricted file grants are unavailable on this platform",
            ))
        }
        pub fn read(&mut self) -> io::Result<String> {
            unreachable!()
        }
        pub fn write(&mut self, _: &str) -> io::Result<()> {
            unreachable!()
        }
    }
}
use platform::Target;

#[derive(Debug)]
pub struct Denied(String);

impl std::fmt::Display for Denied {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "permission denied: {}", self.0)
    }
}
impl std::error::Error for Denied {}

pub fn denied(action: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::PermissionDenied, Denied(action.into()))
}

struct Grant {
    read: bool,
    write: WriteRight,
    target: Target,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum WriteRight {
    #[default]
    None,
    Once,
    Reusable,
}

fn rights<'a>(
    reads: &'a [String],
    writes: &'a [String],
    once: &'a [String],
) -> io::Result<BTreeMap<&'a String, (bool, WriteRight)>> {
    let mut grants: BTreeMap<_, (bool, WriteRight)> = BTreeMap::new();
    for path in reads {
        grants.entry(path).or_default().0 = true;
    }
    for path in writes {
        grants.entry(path).or_default().1 = WriteRight::Reusable;
    }
    for path in once {
        let right = &mut grants.entry(path).or_default().1;
        if *right == WriteRight::Reusable {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("conflicting --write and --write-once grants for {path:?}"),
            ));
        }
        *right = WriteRight::Once;
    }
    Ok(grants)
}

pub struct FileGrants {
    files: BTreeMap<String, Grant>,
    stderr: bool,
}

impl FileGrants {
    pub fn new(reads: &[String], writes: &[String], stderr: bool) -> io::Result<Self> {
        Self::with_once(reads, writes, &[], stderr)
    }

    pub fn with_once(
        reads: &[String],
        writes: &[String],
        once: &[String],
        stderr: bool,
    ) -> io::Result<Self> {
        let mut files = BTreeMap::new();
        for (path, (read, write)) in rights(reads, writes, once)? {
            let target = Target::new(path, read, write != WriteRight::None).map_err(|e| {
                io::Error::new(e.kind(), format!("opening file grant {path:?}: {e}"))
            })?;
            files.insert(
                path.clone(),
                Grant {
                    read,
                    write,
                    target,
                },
            );
        }
        Ok(Self { files, stderr })
    }

    pub fn read_file(&mut self, name: &str) -> io::Result<String> {
        self.files
            .get_mut(name)
            .filter(|g| g.read)
            .ok_or_else(|| denied(format!("read-file {name:?}")))?
            .target
            .read()
    }

    pub fn write_file(&mut self, name: &str, text: &str) -> io::Result<()> {
        let grant = self
            .files
            .get_mut(name)
            .filter(|g| g.write != WriteRight::None)
            .ok_or_else(|| denied(format!("write-file {name:?}")))?;
        // Spend the authority before touching the OS. A failed attempt cannot
        // replenish the right, even if the script catches the error and retries.
        if grant.write == WriteRight::Once {
            grant.write = WriteRight::None;
        }
        grant.target.write(text)
    }

    pub fn eprint(&mut self, text: &str) -> io::Result<()> {
        if !self.stderr {
            return Err(denied("eprint"));
        }
        let mut stderr = io::stderr().lock();
        stderr.write_all(text.as_bytes())?;
        stderr.write_all(b"\n")?;
        stderr.flush()
    }
}
