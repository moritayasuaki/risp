//! The editor's default authority is limited to its own three pipes.
//! No guest name or argument can select a different host.
use crate::{HostIo, ProcessHost};
use risp_grants::denied;
use std::io;

pub(super) struct Console<'a>(pub(super) &'a mut ProcessHost);

impl HostIo for Console<'_> {
    fn print(&mut self, text: &str) -> io::Result<()> {
        self.0.print(text)
    }
    fn eprint(&mut self, text: &str) -> io::Result<()> {
        self.0.eprint(text)
    }
    fn read_line(&mut self) -> io::Result<String> {
        self.0.read_line()
    }
    fn read_stdin_bytes(&mut self, max: &u32) -> io::Result<Vec<u8>> {
        self.0.read_stdin_bytes(max)
    }
    fn write_stdout_bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.0.write_stdout_bytes(bytes)
    }
    fn write_stderr_bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.0.write_stderr_bytes(bytes)
    }

    // All other optional HostIo defaults report Unsupported. Deny service
    // transports directly so they never use the subprocess fallback.
    fn read_file(&mut self, _: &str) -> io::Result<String> {
        Err(denied("read-file"))
    }
    fn write_file(&mut self, _: &str, _: &str) -> io::Result<()> {
        Err(denied("write-file"))
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        Err(denied("signal-pending"))
    }
    fn env_get(&mut self, _: &str) -> io::Result<Option<String>> {
        Err(denied("env-get"))
    }
    fn run_process(&mut self, _: &str, _: &[String]) -> io::Result<(u32, (String, String))> {
        Err(denied("run-process"))
    }
    fn http_transport(&mut self, _: &[String]) -> io::Result<(u32, (String, String))> {
        Err(denied("http-transport"))
    }
    fn sqlite_transport(&mut self, _: &[String], _: &str) -> io::Result<(u32, (String, String))> {
        Err(denied("sqlite-transport"))
    }
}
