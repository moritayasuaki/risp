//! Concurrent pipelines with literal argv. Intermediate bytes travel in OS pipes.
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::thread;

pub fn exit_code(status: ExitStatus) -> io::Result<u32> {
    if let Some(code) = status.code() {
        return Ok(code as u32);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return Ok(128 + signal as u32);
        }
    }
    Err(io::Error::other("missing exit status"))
}

fn invalid(reason: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, reason)
}

fn validate(commands: &[Vec<String>]) -> io::Result<()> {
    if commands.is_empty() {
        return Err(invalid("pipeline needs at least one command"));
    }
    for argv in commands {
        if argv.first().is_none_or(String::is_empty) {
            return Err(invalid("pipeline stage needs an executable"));
        }
        if argv.iter().any(|s| s.contains('\0')) {
            return Err(invalid("NUL in pipeline argv"));
        }
    }
    Ok(())
}

struct Children(Vec<Child>);

impl Children {
    fn spawn(commands: &[Vec<String>], input: Stdio, output: Stdio) -> io::Result<Self> {
        let mut running = Self(Vec::with_capacity(commands.len()));
        let mut next = Some(input);
        let mut sink = Some(output);
        for (i, argv) in commands.iter().enumerate() {
            let last = i + 1 == commands.len();
            let mut child = Command::new(&argv[0])
                .args(&argv[1..])
                .stdin(next.take().expect("first input or previous output"))
                .stdout(if last {
                    sink.take().unwrap()
                } else {
                    Stdio::piped()
                })
                .stderr(Stdio::inherit())
                .spawn()
                .map_err(|e| {
                    io::Error::new(
                        e.kind(),
                        format!("pipeline stage {} ({}): {e}", i + 1, argv[0]),
                    )
                })?;
            if !last {
                next = Some(child.stdout.take().expect("piped stdout").into());
            }
            running.0.push(child);
        }
        Ok(running)
    }

    fn wait(mut self) -> io::Result<Vec<u32>> {
        let mut statuses = Vec::with_capacity(self.0.len());
        for child in &mut self.0 {
            statuses.push(exit_code(child.wait()?)?);
        }
        self.0.clear();
        Ok(statuses)
    }
}

impl Drop for Children {
    fn drop(&mut self) {
        // A later spawn or a pipe operation can fail while earlier stages are alive.
        for child in &mut self.0 {
            let _ = child.kill();
        }
        for child in &mut self.0 {
            let _ = child.wait();
        }
    }
}

fn input_file(path: &str) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.read(true);
    #[cfg(windows)]
    {
        // An open input may not also be opened for writing, even via another name.
        use std::os::windows::fs::OpenOptionsExt;
        options.share_mode(1);
    }
    options.open(path)
}

pub fn run(commands: &[Vec<String>], input: &str, output: &str) -> io::Result<Vec<u32>> {
    validate(commands)?;
    let source = if input.is_empty() {
        None
    } else {
        Some(input_file(input)?)
    };
    let sink = if output.is_empty() {
        Stdio::inherit()
    } else {
        let file = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(false)
            .open(output)?;
        #[cfg(unix)]
        if let Some(src) = &source {
            use std::os::unix::fs::MetadataExt;
            let (src, dst) = (src.metadata()?, file.metadata()?);
            if (src.dev(), src.ino()) == (dst.dev(), dst.ino()) {
                return Err(invalid("pipeline input and output refer to the same file"));
            }
        }
        #[cfg(not(any(unix, windows)))]
        if source.is_some() && std::fs::canonicalize(input)? == std::fs::canonicalize(output)? {
            return Err(invalid("pipeline input and output refer to the same file"));
        }
        if file.metadata()?.is_file() {
            file.set_len(0)?;
        }
        Stdio::from(file)
    };
    Children::spawn(
        commands,
        source.map_or_else(Stdio::inherit, Stdio::from),
        sink,
    )?
    .wait()
}

pub fn capture(commands: &[Vec<String>], input: &[u8]) -> io::Result<(Vec<u32>, Vec<u8>)> {
    validate(commands)?;
    let mut running = Children::spawn(commands, Stdio::piped(), Stdio::piped())?;
    let mut writer = running.0.first_mut().unwrap().stdin.take().unwrap();
    let mut reader = running.0.last_mut().unwrap().stdout.take().unwrap();
    thread::scope(move |scope| {
        let feed =
            thread::Builder::new().spawn_scoped(scope, move || match writer.write_all(input) {
                Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
                other => other,
            })?;
        let mut out = Vec::new();
        reader.read_to_end(&mut out)?;
        let statuses = running.wait()?;
        feed.join()
            .map_err(|_| io::Error::other("pipeline input thread failed"))??;
        Ok((statuses, out))
    })
}
