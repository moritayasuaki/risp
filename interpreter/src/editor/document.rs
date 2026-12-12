//! A document keeps its original file open so a replacement can be detected
//! even when it has the same name, bytes, size and modification time.
use risp_interpreter::{HostIo, Ready, Value};
use std::{
    fs::{self, File, Metadata},
    hash::{BuildHasher, RandomState},
    io::{self, Read, Seek, Write},
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const CONFLICT: &str =
    "The file changed on disk. Your edits are still open. Use Save As to keep a separate copy.";

pub(super) struct Document {
    path: PathBuf,
    file: File,
}

impl Document {
    pub(super) fn path(&self) -> &Path {
        &self.path
    }

    pub(super) fn open(controller: &Ready, path: &Path) -> Result<(Self, String)> {
        let path = path.canonicalize()?;
        let initial = fs::symlink_metadata(&path)?;
        if !initial.is_file() {
            return Err("Open requires a regular file".into());
        }
        let file = File::open(&path)?;
        if !same_file(&initial, &file.metadata()?) {
            return Err("File changed while opening. Please try again.".into());
        }
        let Value::String(text) = transfer(controller, &path, &file, None)? else {
            return Err("Expected text from editor-read".into());
        };
        if text.contains('\0') {
            return Err("The document contains a NUL byte. Open a UTF-8 risp source file.".into());
        }
        Ok((Self { path, file }, text))
    }

    pub(super) fn save(
        controller: &Ready,
        path: &Path,
        source: String,
        current: Option<(&Self, &str)>,
    ) -> Result<Self> {
        // Never follow a new symlink installed at the active document's name.
        let target = if current.is_some_and(|(doc, _)| doc.path == path) {
            path.to_owned()
        } else {
            match path.canonicalize() {
                Ok(path) => path,
                Err(e) if e.kind() == io::ErrorKind::NotFound && !path.is_symlink() => path
                    .parent()
                    .ok_or("Missing document directory")?
                    .canonicalize()?
                    .join(path.file_name().ok_or("Missing document name")?),
                Err(e) => return Err(e.into()),
            }
        };
        let active = current.filter(|(doc, _)| doc.path == target);
        let original = match fs::symlink_metadata(&target) {
            Ok(meta) if meta.is_file() => Some(meta),
            Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e.into()),
            _ if active.is_some() => return Err(CONFLICT.into()),
            Ok(_) => return Err("Save As requires a regular file".into()),
            Err(_) => None,
        };
        // Keep edits off a replacement file's volume and never inherit its
        // permissions when the original name has been redirected.
        if let (Some((doc, _)), Some(before)) = (active, &original) {
            if !same_file(before, &doc.file.metadata()?) {
                return Err(CONFLICT.into());
            }
        }
        let parent = target.parent().ok_or("Missing document directory")?;
        let scratch = Scratch::create(parent)?;
        let file = &scratch.file;
        if !matches!(
            transfer(controller, &scratch.path, file, Some(source))?,
            Value::Unit
        ) {
            return Err("Expected Unit from editor-write".into());
        }
        if let Some(original) = &original {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                file.set_permissions(fs::Permissions::from_mode(
                    original.permissions().mode() & 0o777,
                ))?;
            }
            #[cfg(not(unix))]
            file.set_permissions(original.permissions())?;
        }
        file.sync_all()?;
        let saved = Self {
            path: target,
            file: file.try_clone()?,
        };
        if let Some((doc, base)) = active {
            if !doc.matches(base)? {
                return Err(CONFLICT.into());
            }
        }
        if !scratch.owns_name() {
            return Err("The staging file changed during Save".into());
        }
        if let Some(before) = original {
            // A portable rename cannot atomically compare the destination's
            // identity. Revalidate as close to publication as possible.
            let after = fs::symlink_metadata(&saved.path).map_err(|_| CONFLICT)?;
            if !same_file(&before, &after)
                || before.len() != after.len()
                || before.modified().ok() != after.modified().ok()
                || before.permissions() != after.permissions()
            {
                return Err(CONFLICT.into());
            }
            fs::rename(&scratch.path, &saved.path)?;
        } else {
            // Publish a new name only if it is still unused. Drop unlinks the
            // scratch name, leaving the completed file at its chosen name.
            fs::hard_link(&scratch.path, &saved.path)?;
        }
        Ok(saved)
    }

    fn matches(&self, base: &str) -> io::Result<bool> {
        let mut file = &self.file;
        file.rewind()?;
        let mut bytes = Vec::new();
        file.take(base.len() as u64 + 1).read_to_end(&mut bytes)?;
        Ok(bytes == base.as_bytes())
    }
}

fn same_file(a: &Metadata, b: &Metadata) -> bool {
    if !a.is_file() || !b.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        (a.dev(), a.ino()) == (b.dev(), b.ino())
    }
    #[cfg(not(unix))]
    {
        a.created().ok() == b.created().ok() && a.len() == b.len()
    }
}

struct Scratch {
    path: PathBuf,
    file: File,
}

impl Scratch {
    fn create(parent: &Path) -> io::Result<Self> {
        let mut options = fs::OpenOptions::new();
        options.create_new(true).read(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let names = RandomState::new();
        for i in 0..128 {
            let path = parent.join(format!(".risp-save-{:016x}", names.hash_one(i)));
            match options.open(&path) {
                Ok(file) => return Ok(Self { path, file }),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::other(
            "Could not stage save in document directory",
        ))
    }

    fn owns_name(&self) -> bool {
        match (self.file.metadata(), fs::symlink_metadata(&self.path)) {
            (Ok(held), Ok(found)) => same_file(&held, &found),
            _ => false,
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if self.owns_name() {
            let _ = fs::remove_file(&self.path);
        }
    }
}

// The embedded controller gets one operation on one open descriptor. The
// supplied path is a label to check, never a pathname to reopen for writing.
struct Transfer<'a> {
    path: &'a str,
    file: Option<&'a File>,
    writing: bool,
    completed: bool,
}

fn transfer(controller: &Ready, path: &Path, file: &File, source: Option<String>) -> Result<Value> {
    let path = path.to_str().ok_or("Editor paths must be UTF-8")?;
    let mut host = Transfer {
        path,
        file: Some(file),
        writing: source.is_some(),
        completed: false,
    };
    let mut args = vec![Value::String(path.into())];
    let action = if let Some(source) = source {
        args.push(Value::String(source));
        "editor-write"
    } else {
        "editor-read"
    };
    match controller.invoke_with_host(action, &[], args, None, &mut host)? {
        Value::Success(v) if host.completed => Ok(*v),
        Value::Failure(e) => Err(e.into()),
        _ => Err("The document operation did not complete".into()),
    }
}

fn denied<T>() -> io::Result<T> {
    Err(io::Error::new(
        io::ErrorKind::PermissionDenied,
        "Outside document access",
    ))
}

impl HostIo for Transfer<'_> {
    fn read_file(&mut self, path: &str) -> io::Result<String> {
        if self.writing || self.path != path {
            return denied();
        }
        let Some(mut file) = self.file.take() else {
            return denied();
        };
        let mut source = String::new();
        file.read_to_string(&mut source)?;
        self.completed = true;
        Ok(source)
    }
    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        if !self.writing || self.path != path {
            return denied();
        }
        let Some(mut file) = self.file.take() else {
            return denied();
        };
        file.write_all(text.as_bytes())?;
        self.completed = true;
        Ok(())
    }
    fn read_line(&mut self) -> io::Result<String> {
        denied()
    }
    fn print(&mut self, _: &str) -> io::Result<()> {
        denied()
    }
    fn eprint(&mut self, _: &str) -> io::Result<()> {
        denied()
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        denied()
    }
}
