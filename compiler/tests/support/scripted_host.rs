use std::{
    collections::{BTreeMap, VecDeque},
    io,
};

#[derive(Debug, Default)]
struct ScriptedHost {
    events: Vec<(String, String)>,
    input: VecDeque<String>,
    pending: bool,
    stdout: Vec<u8>,
    stdout_limit: Option<usize>,
    stderr: Vec<u8>,
    files: BTreeMap<String, Vec<u8>>,
}

impl ScriptedHost {
    fn new() -> Self {
        Self {
            events: Vec::new(),
            input: ["hello", "saved text", "source", "remaining"]
                .map(str::to_owned)
                .into(),
            pending: true,
            stdout: Vec::new(),
            stdout_limit: None,
            stderr: Vec::new(),
            files: [
                ("source".into(), "A🌍B".as_bytes().to_vec()),
                ("damaged".into(), b"old contents".to_vec()),
            ]
            .into(),
        }
    }

    fn with_copy_fixture() -> Self {
        let mut host = Self::new();
        host.files
            .insert("image".into(), vec![0xff, 0x00, 0x80, 0x41]);
        host.files
            .insert("backup".into(), b"older, longer contents".to_vec());
        host
    }

    fn event(&mut self, request: String, reply: impl Into<String>) {
        self.events.push((request, reply.into()));
    }
}

impl HostIo for ScriptedHost {
    fn control_event(&mut self, event: ControlEvent) {
        self.event(format!("{event:?}"), "ok");
    }

    fn print(&mut self, s: &str) -> io::Result<()> {
        if let Some(limit) = self.stdout_limit {
            let left = limit.saturating_sub(self.stdout.len());
            if left <= s.len() {
                self.stdout.extend_from_slice(&s.as_bytes()[..left]);
                self.event(format!("print {s:?}"), "partial write");
                return Err(io::Error::other("partial write"));
            }
        }
        self.stdout.extend_from_slice(s.as_bytes());
        self.stdout.push(b'\n');
        self.event(format!("print {s:?}"), "ok");
        Ok(())
    }

    fn eprint(&mut self, s: &str) -> io::Result<()> {
        self.stderr.extend_from_slice(s.as_bytes());
        self.stderr.push(b'\n');
        self.event(format!("eprint {s:?}"), "ok");
        Ok(())
    }

    fn next_line(&mut self) -> io::Result<Option<String>> {
        let next = self.input.pop_front();
        self.event("next-line".into(), format!("{next:?}"));
        Ok(next)
    }

    fn read_line(&mut self) -> io::Result<String> {
        let Some(line) = self.input.pop_front() else {
            self.event("read-line".into(), "end of input");
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of input"));
        };
        self.event("read-line".into(), line.clone());
        Ok(line)
    }

    fn read_file(&mut self, path: &str) -> io::Result<String> {
        let Some(bytes) = self.files.get(path) else {
            self.event(format!("read-file {path:?}"), "file not found");
            return Err(io::Error::new(io::ErrorKind::NotFound, "file not found"));
        };
        let data = String::from_utf8(bytes.clone()).expect("source is UTF-8");
        self.event(format!("read-file {path:?}"), data.clone());
        Ok(data)
    }

    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        let request = format!("write-file {path:?} {text:?}");
        if path == "damaged" {
            self.files.insert(
                path.into(),
                text.as_bytes().iter().take(2).copied().collect(),
            );
            self.event(request, "partial write");
            Err(io::Error::other("partial write"))
        } else {
            self.files.insert(path.into(), text.as_bytes().to_vec());
            self.event(request, "ok");
            Ok(())
        }
    }

    fn copy_file(&mut self, source: &str, destination: &str) -> io::Result<()> {
        let prefix = self.files[source].iter().take(2).copied().collect();
        self.files.insert(destination.into(), prefix);
        self.event(format!("copy-file {source:?} {destination:?}"), "disk full");
        Err(io::Error::other("disk full"))
    }

    fn signal_pending(&mut self) -> io::Result<bool> {
        let pending = std::mem::take(&mut self.pending);
        self.event("signal-pending".into(), pending.to_string());
        Ok(pending)
    }
}
