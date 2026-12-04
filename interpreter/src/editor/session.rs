//! The native pipes are kept off the GUI thread, including writes to busy children.
use risp_interpreter::ProcessHost;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver, Sender, SyncSender};
use std::thread;

pub(super) struct Session {
    child: Child,
    reaped: bool,
    input: Option<Sender<String>>,
    output: Receiver<String>,
    // ProcessHost owns and removes the private snapshot once the child is reaped.
    _snapshot: ProcessHost,
}

fn read_output(mut stream: impl Read, events: SyncSender<String>) {
    let mut chunk = [0u8; 8192];
    let mut pending = Vec::new();
    loop {
        let n = match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        };
        pending.extend_from_slice(&chunk[..n]);
        // A pipe may split a UTF-8 character across two reads.
        let mut cursor = 0;
        while cursor < pending.len() {
            match std::str::from_utf8(&pending[cursor..]) {
                Ok(_) => {
                    cursor = pending.len();
                    break;
                }
                Err(e) => {
                    cursor += e.valid_up_to();
                    if let Some(bad) = e.error_len() {
                        cursor += bad;
                    } else {
                        break;
                    }
                }
            }
        }
        if cursor != 0 {
            let text = String::from_utf8_lossy(&pending[..cursor]).into_owned();
            if events.send(text).is_err() {
                return;
            }
            pending.drain(..cursor);
        }
    }
    if !pending.is_empty() {
        let _ = events.send(String::from_utf8_lossy(&pending).into_owned());
    }
}

impl Session {
    pub(super) fn start(
        exe: &Path,
        document: &Path,
        snapshot: &str,
        owner: ProcessHost,
    ) -> io::Result<Self> {
        let mut cmd = Command::new(exe);
        cmd.args(["repl", "--editor-buffer"])
            .arg(document)
            .arg(snapshot)
            .current_dir(
                document
                    .parent()
                    .ok_or_else(|| io::Error::other("missing document directory"))?,
            )
            .stdin(Stdio::piped());
        let (events, output) = mpsc::sync_channel(32);
        #[cfg(unix)]
        let stream = {
            use std::os::fd::OwnedFd;
            use std::os::unix::{net::UnixStream, process::CommandExt};
            let (reader, writer) = UnixStream::pair()?;
            cmd.process_group(0)
                .stdout(OwnedFd::from(writer.try_clone()?))
                .stderr(OwnedFd::from(writer));
            reader
        };
        #[cfg(not(unix))]
        cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = cmd.spawn()?;
        #[cfg(unix)]
        thread::spawn(move || read_output(stream, events));
        #[cfg(not(unix))]
        {
            let err = child.stderr.take().unwrap();
            let out = child.stdout.take().unwrap();
            let errors = events.clone();
            thread::spawn(move || read_output(err, errors));
            thread::spawn(move || read_output(out, events));
        }
        let (input, receiver) = mpsc::channel::<String>();
        let mut stdin = child.stdin.take().unwrap();
        thread::spawn(move || {
            for text in receiver {
                if stdin.write_all(text.as_bytes()).is_err() {
                    break;
                }
            }
        });
        Ok(Self {
            child,
            reaped: false,
            input: Some(input),
            output,
            _snapshot: owner,
        })
    }

    pub(super) fn send(&self, text: String) -> io::Result<()> {
        self.input
            .as_ref()
            .ok_or_else(|| io::Error::other("input is closed"))?
            .send(text)
            .map_err(|_| io::Error::other("session has ended"))
    }
    pub(super) fn accepting(&self) -> bool {
        self.input.is_some()
    }
    pub(super) fn eof(&mut self) {
        self.input.take();
    }

    pub(super) fn poll(
        &mut self,
        mut display: impl FnMut(String),
    ) -> io::Result<Option<ExitStatus>> {
        for _ in 0..8 {
            match self.output.try_recv() {
                Ok(text) => display(text),
                Err(mpsc::TryRecvError::Empty) => break,
                Err(mpsc::TryRecvError::Disconnected) => {
                    let status = self.child.try_wait()?;
                    self.reaped = status.is_some();
                    return Ok(status);
                }
            }
        }
        Ok(None)
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        self.input.take();
        if self.reaped {
            return;
        }
        #[cfg(unix)]
        {
            unsafe extern "C" {
                fn kill(pid: i32, signal: i32) -> i32;
            }
            // This child leads its own process group. Stop includes children
            // waiting on the same inherited pipes.
            unsafe {
                kill(-(self.child.id() as i32), 9);
            }
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
