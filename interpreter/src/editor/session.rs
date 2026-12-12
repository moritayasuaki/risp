//! The native pipes are kept off the GUI thread, including writes to busy children.
use risp_interpreter::ProcessHost;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver, SyncSender};
use std::thread;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Purpose {
    Restricted,
    Full,
    Check,
    Inspect(&'static str, usize),
}

pub(super) struct Session {
    pub(super) purpose: Purpose,
    child: Child,
    reaped: bool,
    input: Option<SyncSender<String>>,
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
        purpose: Purpose,
    ) -> io::Result<Self> {
        let mut cmd = Command::new(exe);
        let mode = match purpose {
            Purpose::Restricted => "--editor-buffer",
            Purpose::Full => "--trusted-editor-buffer",
            Purpose::Check => "--check-editor-buffer",
            Purpose::Inspect(..) => "--inspect-editor-buffer",
        };
        let interactive = matches!(purpose, Purpose::Restricted | Purpose::Full);
        cmd.args(["repl", mode])
            .arg(document)
            .arg(snapshot)
            .stdin(if interactive {
                Stdio::piped()
            } else {
                Stdio::null()
            });
        if let Purpose::Inspect(mode, cursor) = purpose {
            cmd.arg(mode).arg(cursor.to_string());
        }
        if purpose == Purpose::Full {
            cmd.current_dir(
                document
                    .parent()
                    .ok_or_else(|| io::Error::other("missing document directory"))?,
            );
        } else {
            cmd.env_clear();
            #[cfg(unix)]
            cmd.current_dir("/");
        }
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
        let input = child.stdin.take().map(|mut stdin| {
            let (input, receiver) = mpsc::sync_channel::<String>(16);
            thread::spawn(move || {
                for text in receiver {
                    if stdin.write_all(text.as_bytes()).is_err() {
                        break;
                    }
                }
            });
            input
        });
        Ok(Self {
            purpose,
            child,
            reaped: false,
            input,
            output,
            _snapshot: owner,
        })
    }

    pub(super) fn send(&self, text: String) -> io::Result<()> {
        self.input
            .as_ref()
            .ok_or_else(|| io::Error::other("input is closed"))?
            .try_send(text)
            .map_err(|e| match e {
                mpsc::TrySendError::Full(_) => {
                    io::Error::other("Session input is busy. Try again.")
                }
                mpsc::TrySendError::Disconnected(_) => io::Error::other("session has ended"),
            })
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
