//! Files, clocks and bounded child execution shared by the interpreter and emitted Rust.
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::hash::{BuildHasher, RandomState};
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub(crate) fn unix_seconds(time: SystemTime) -> io::Result<i64> {
    // Round down also before the epoch: half a second before 1970 is -1.
    let seconds = match time.duration_since(UNIX_EPOCH) {
        Ok(after) => i128::from(after.as_secs()),
        Err(error) => {
            let before = error.duration();
            -i128::from(before.as_secs()) - i128::from(before.subsec_nanos() != 0)
        }
    };
    i64::try_from(seconds).map_err(|_| io::Error::other("timestamp exceeds signed 64-bit seconds"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timestamps_floor_on_each_side_of_the_epoch() {
        for (nanos, before, after) in [
            (0, 0, 0),
            (1, -1, 0),
            (1_000_000_000, -1, 1),
            (1_000_000_001, -2, 1),
        ] {
            let delta = Duration::from_nanos(nanos);
            assert_eq!(unix_seconds(UNIX_EPOCH - delta).unwrap(), before);
            assert_eq!(unix_seconds(UNIX_EPOCH + delta).unwrap(), after);
        }
    }
}

pub(crate) fn file_info(path: &str) -> io::Result<(String, (i64, i64))> {
    let metadata = match fs::symlink_metadata(path) {
        Ok(value) => value,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(("missing".into(), (0, 0))),
        Err(e) => return Err(e),
    };
    let kind = if metadata.is_file() {
        "file"
    } else if metadata.is_dir() {
        "directory"
    } else if metadata.is_symlink() {
        "symlink"
    } else {
        "other"
    };
    let length =
        i64::try_from(metadata.len()).map_err(|_| io::Error::other("file size exceeds I64"))?;
    Ok((kind.into(), (length, unix_seconds(metadata.modified()?)?)))
}

fn prospective_path(path: &str) -> io::Result<PathBuf> {
    if path.is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "empty path"));
    }
    // Resolve each existing link before handling the following "..". A missing
    // suffix describes the path a caller would obtain by creating directories.
    let mut result = PathBuf::new();
    for part in std::path::absolute(path)?.components() {
        if matches!(part, Component::Normal(_) | Component::ParentDir)
            && !result.as_os_str().is_empty()
        {
            match fs::metadata(&result) {
                Ok(meta) if !meta.is_dir() => {
                    return Err(io::Error::new(
                        io::ErrorKind::NotADirectory,
                        format!("{} is not a directory", result.display()),
                    ));
                }
                Ok(_) => (),
                Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                Err(e) => return Err(e),
            }
        }
        match part {
            Component::CurDir => (),
            Component::ParentDir => {
                result.pop();
            }
            Component::Normal(part) => {
                result.push(part);
                match fs::symlink_metadata(&result) {
                    Ok(_) => result = fs::canonicalize(&result)?,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e),
                }
            }
            _ => result.push(part),
        }
    }
    Ok(result)
}

pub(crate) fn path_within(path: &str, root: &str) -> io::Result<bool> {
    let path = prospective_path(path)?;
    let root = prospective_path(root)?;
    if path.starts_with(&root) {
        return Ok(true);
    }
    // Case and Unicode normalization can yield different spellings of one
    // directory on a case-insensitive Unix volume, even after realpath.
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        for root_ancestor in root.ancestors() {
            let root_meta = match fs::metadata(root_ancestor) {
                Ok(meta) => meta,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(e),
            };
            let suffix = root.strip_prefix(root_ancestor).expect("ancestor");
            for ancestor in path.ancestors() {
                match fs::metadata(ancestor) {
                    Ok(m) if (m.dev(), m.ino()) == (root_meta.dev(), root_meta.ino()) => {
                        return Ok(path
                            .strip_prefix(ancestor)
                            .expect("ancestor")
                            .starts_with(suffix));
                    }
                    Ok(_) => (),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e),
                }
            }
            break;
        }
    }
    Ok(false)
}

/// Each host gets a private directory on demand. Files are freshly created,
/// even in a shared OS temporary directory, and removed on ordinary unwinding.
pub(crate) struct TempFiles {
    root: PathBuf,
    files: BTreeSet<PathBuf>,
    next: u64,
}

impl TempFiles {
    pub(crate) fn new() -> io::Result<Self> {
        Self::in_dir(&std::env::temp_dir())
    }

    fn in_dir(parent: &Path) -> io::Result<Self> {
        let parent = fs::canonicalize(parent)?;
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        let random = RandomState::new();
        for attempt in 0..128 {
            let token = random.hash_one((std::process::id(), attempt));
            let root = parent.join(format!("risp-temp-{token:016x}"));
            match builder.create(&root) {
                Ok(()) => {
                    return Ok(Self {
                        root,
                        files: BTreeSet::new(),
                        next: 0,
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not reserve a private temporary directory",
        ))
    }

    pub(crate) fn create(&mut self) -> io::Result<(PathBuf, File)> {
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        loop {
            let path = self.root.join(self.next.to_string());
            self.next = self
                .next
                .checked_add(1)
                .ok_or_else(|| io::Error::other("temporary names exhausted"))?;
            match options.open(&path) {
                Ok(file) => {
                    self.files.insert(path.clone());
                    return Ok((path, file));
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub(crate) fn forget(&mut self, path: &Path) {
        self.files.remove(path);
    }
}

impl Drop for TempFiles {
    fn drop(&mut self) {
        if fs::symlink_metadata(&self.root).is_ok_and(|m| m.is_dir()) {
            for path in &self.files {
                let _ = fs::remove_file(path);
            }
            let _ = fs::remove_dir(&self.root);
        }
    }
}

fn snapshot(file: File) -> io::Result<String> {
    let mut text = String::new();
    // A grandchild may still have the inherited writer. Read only the bytes
    // present after the immediate child exits, without waiting for EOF on a pipe.
    let length = file.metadata()?.len();
    file.take(length).read_to_string(&mut text)?;
    Ok(text)
}

pub(crate) fn replace_copy(source: &str, destination: &str) -> io::Result<()> {
    let info = fs::symlink_metadata(source)?;
    if !info.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "replace-copy source must be a regular file",
        ));
    }
    let mut input = File::open(source)?;
    let opened = input.metadata()?;
    if !opened.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "replace-copy source changed",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if (info.dev(), info.ino()) != (opened.dev(), opened.ino()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "replace-copy source changed",
            ));
        }
    }
    let destination = Path::new(destination);
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut scratch = TempFiles::in_dir(parent)?;
    let (path, mut output) = scratch.create()?;
    io::copy(&mut input, &mut output)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        output.set_permissions(fs::Permissions::from_mode(
            opened.permissions().mode() & 0o777,
        ))?;
    }
    output.sync_all()?;
    drop(output);
    // The only mutation of the destination entry is this same-volume rename.
    // A hard link or symlink at that entry is replaced without writing through it.
    fs::rename(path, destination)
}

pub(crate) fn run_process_with(
    program: &str,
    args: &[String],
    cwd: &str,
    vars: &BTreeMap<String, String>,
    millis: u32,
) -> io::Result<(u32, (String, String))> {
    if vars
        .iter()
        .any(|(k, v)| k.is_empty() || k.contains(['=', '\0']) || v.contains('\0'))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid child environment",
        ));
    }
    let mut command = Command::new(program);
    command.args(args).envs(vars).stdin(Stdio::null());
    if !cwd.is_empty() {
        command.current_dir(cwd);
    }
    // Private files drain both streams concurrently even if a child writes far
    // beyond a pipe's capacity. Inherited grandchild descriptors cannot hang the caller.
    let mut outputs = TempFiles::new()?;
    let (out_path, out_writer) = outputs.create()?;
    let (err_path, err_writer) = outputs.create()?;
    let (stdout, stderr) = (File::open(out_path)?, File::open(err_path)?);
    let mut child = command.stdout(out_writer).stderr(err_writer).spawn()?;
    drop(command); // close the parent's writers before reading or deleting the files
    let mut wait = || -> io::Result<_> {
        if millis == 0 {
            return child.wait();
        }
        let until = Instant::now() + Duration::from_millis(u64::from(millis));
        loop {
            if let Some(status) = child.try_wait()? {
                return Ok(status);
            }
            let remaining = until.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    format!("child timed out after {millis} ms"),
                ));
            }
            std::thread::sleep(remaining.min(Duration::from_millis(5)));
        }
    };
    let status = match wait() {
        Ok(status) => super::process_pipeline::exit_code(status)?,
        Err(error) => {
            let _ = child.kill();
            child.wait()?;
            return Err(error);
        }
    };
    Ok((status, (snapshot(stdout)?, snapshot(stderr)?)))
}
