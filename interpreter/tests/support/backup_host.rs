use std::collections::BTreeMap;
use std::io;

const NOW: i64 = 1_700_000_000;
const CUTOFF: i64 = NOW - 86_400;

#[derive(Debug)]
struct BackupHost {
    scenario: String,
    entries: BTreeMap<String, (&'static str, i64, Vec<u8>)>,
    events: Vec<String>,
    printed: Vec<String>,
    mutations: Vec<String>,
}

impl BackupHost {
    fn new(scenario: &str) -> Self {
        let entries = BTreeMap::from([
            ("a-old.log".into(), ("file", CUTOFF - 1, vec![0xaa])),
            ("b-edge.log".into(), ("file", CUTOFF, vec![0xff, 0])),
            ("c-dir.log".into(), ("directory", NOW, vec![])),
            ("d-link.log".into(), ("symlink", NOW, vec![])),
            ("nested".into(), ("directory", NOW, vec![])),
            ("nested/new.log".into(), ("file", NOW, vec![0, 0x80, 0xfe])),
            ("out".into(), ("directory", NOW, vec![])),
            ("out/ignored.log".into(), ("file", NOW, vec![0x42])),
        ]);
        Self {
            scenario: scenario.into(),
            entries,
            events: vec![],
            printed: vec![],
            mutations: vec![],
        }
    }

    fn change(&mut self, observation: String) {
        self.mutations.push(observation.clone());
        self.events.push(observation);
    }
}

impl HostIo for BackupHost {
    fn print(&mut self, text: &str) -> io::Result<()> {
        self.events.push(format!("print {text}"));
        self.printed.push(text.into());
        Ok(())
    }
    fn unix_time(&mut self) -> io::Result<i64> {
        self.events.push("clock".into());
        Ok(NOW)
    }
    fn glob(&mut self, base: &str, pattern: &str) -> io::Result<Vec<String>> {
        assert_eq!((base, pattern), (".", "**/*.log"));
        self.events.push("glob".into());
        Ok(self
            .entries
            .keys()
            .filter(|p| p.ends_with(".log"))
            .cloned()
            .collect())
    }
    fn file_info(&mut self, path: &str) -> io::Result<(String, (i64, i64))> {
        self.events.push(format!("info {path}"));
        if self.scenario == "read-error" && path == "nested/new.log" {
            return Err(io::Error::other("metadata unavailable"));
        }
        let (kind, size, modified) = self
            .entries
            .get(path)
            .map(|(kind, time, data)| (*kind, data.len() as i64, *time))
            .unwrap_or(("missing", 0, 0));
        Ok((kind.into(), (size, modified)))
    }
    fn path_within(&mut self, path: &str, root: &str) -> io::Result<bool> {
        self.events.push(format!("within {path} {root}"));
        Ok(std::path::Path::new(path).starts_with(root))
    }
    fn make_dir(&mut self, path: &str) -> io::Result<()> {
        self.change(format!("mkdir {path}"));
        self.entries
            .entry(path.to_owned())
            .or_insert(("directory", NOW, vec![]));
        Ok(())
    }
    fn replace_copy(&mut self, source: &str, destination: &str) -> io::Result<()> {
        self.change(format!("replace {source} {destination}"));
        if self.scenario == "write-error" && source == "nested/new.log" {
            return Err(io::Error::other("destination full"));
        }
        self.entries.insert(
            destination.into(),
            ("file", NOW, self.entries[source].2.clone()),
        );
        Ok(())
    }
    fn eprint(&mut self, _: &str) -> io::Result<()> {
        panic!("unexpected stderr")
    }
    fn read_line(&mut self) -> io::Result<String> {
        panic!("unexpected stdin")
    }
    fn read_file(&mut self, _: &str) -> io::Result<String> {
        panic!("unexpected read-file")
    }
    fn write_file(&mut self, _: &str, _: &str) -> io::Result<()> {
        panic!("unexpected write-file")
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        panic!("unexpected signal query")
    }
}
