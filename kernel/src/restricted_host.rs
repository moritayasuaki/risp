//! The opt-in script host. This exact adapter is also embedded in restricted
//! native builds. It never delegates to the ambient process host.
use super::host_io::HostIo;
use risp_grants::{denied, Denied, FileGrants};
use std::collections::BTreeMap;
use std::io::{self, BufRead};

pub struct RestrictedHost {
    grants: FileGrants,
    site: usize,
    first_denial: Option<(usize, String)>,
}

impl RestrictedHost {
    pub fn new(reads: &[String], writes: &[String], stderr: bool) -> io::Result<Self> {
        Self::with_once(reads, writes, &[], stderr)
    }

    pub fn with_once(
        reads: &[String],
        writes: &[String],
        once: &[String],
        stderr: bool,
    ) -> io::Result<Self> {
        Ok(Self {
            grants: FileGrants::with_once(reads, writes, once, stderr)?,
            site: 0,
            first_denial: None,
        })
    }

    /// Retain a bounded diagnostic even when guest code handles a checked error.
    pub fn take_denial(&mut self) -> Option<(usize, String)> {
        self.first_denial.take()
    }

    fn record<T>(&mut self, result: io::Result<T>) -> io::Result<T> {
        if self.first_denial.is_none() {
            if let Err(err) = &result {
                if err.get_ref().is_some_and(|reason| reason.is::<Denied>()) {
                    self.first_denial = Some((self.site, err.to_string()));
                }
            }
        }
        result
    }
}

// The list is deliberately explicit: none of the fallback HostIo adapters
// (e.g. service requests via an external command) is a granted operation.
macro_rules! unavailable {
    ($name:ident($($arg:ident : $ty:ty),*) -> $result:ty, $operation:literal) => {
        fn $name(&mut self, $($arg: $ty),*) -> io::Result<$result> {
            self.record(Err(denied($operation)))
        }
    };
}

impl HostIo for RestrictedHost {
    fn set_request_site(&mut self, offset: usize) {
        self.site = offset;
    }

    fn eprint(&mut self, text: &str) -> io::Result<()> {
        let result = self.grants.eprint(text);
        self.record(result)
    }
    fn read_file(&mut self, path: &str) -> io::Result<String> {
        let result = self.grants.read_file(path);
        self.record(result)
    }
    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        let result = self.grants.write_file(path, text);
        self.record(result)
    }
    unavailable!(print(_text: &str) -> (), "print");
    unavailable!(read_line() -> String, "read-line");
    unavailable!(next_line() -> Option<String>, "next-line");
    unavailable!(signal_pending() -> bool, "signal-pending");
    unavailable!(open_read(_path: &str) -> Box<dyn BufRead>, "open-read");
    unavailable!(file_info(_path: &str) -> (String, (i64, i64)), "file-info");
    unavailable!(path_within(_path: &str, _root: &str) -> bool, "path-within");
    unavailable!(unix_time() -> i64, "unix-time");
    unavailable!(sleep_ms(_millis: &u32) -> (), "sleep-ms");
    unavailable!(append_file(_path: &str, _text: &str) -> (), "append-file");
    unavailable!(temp_file() -> String, "temp-file");
    unavailable!(run_process_with(_program: &str, _args: &[String], _cwd: &str,
        _env: &BTreeMap<String, String>, _millis: &u32) -> (u32, (String, String)), "run-process-with");
    unavailable!(read_file_bytes(_path: &str) -> Vec<u8>, "read-file-bytes");
    unavailable!(write_file_bytes(_path: &str, _bytes: &[u8]) -> (), "write-file-bytes");
    unavailable!(read_stdin_bytes(_max: &u32) -> Vec<u8>, "read-stdin-bytes");
    unavailable!(write_stdout_bytes(_bytes: &[u8]) -> (), "write-stdout-bytes");
    unavailable!(write_stderr_bytes(_bytes: &[u8]) -> (), "write-stderr-bytes");
    unavailable!(run_pipeline(_commands: &[Vec<String>], _input: &str, _output: &str) -> Vec<u32>, "run-pipeline");
    unavailable!(pipeline_bytes(_commands: &[Vec<String>], _input: &[u8]) -> (Vec<u32>, Vec<u8>), "pipeline-bytes");
    unavailable!(list_dir(_path: &str) -> Vec<String>, "list-dir");
    unavailable!(copy_file(_src: &str, _dest: &str) -> (), "copy-file");
    unavailable!(replace_copy(_src: &str, _dest: &str) -> (), "replace-copy");
    unavailable!(rename_path(_src: &str, _dest: &str) -> (), "rename-path");
    unavailable!(remove_file(_path: &str) -> (), "remove-file");
    unavailable!(make_dir(_path: &str) -> (), "make-dir");
    unavailable!(remove_dir(_path: &str) -> (), "remove-dir");
    unavailable!(glob(_base: &str, _pattern: &str) -> Vec<String>, "glob");
    unavailable!(env_get(_key: &str) -> Option<String>, "env-get");
    unavailable!(run_process(_program: &str, _args: &[String]) -> (u32, (String, String)), "run-process");
    unavailable!(http_transport(_args: &[String]) -> (u32, (String, String)), "http-transport");
    unavailable!(sqlite_transport(_args: &[String], _request: &str) -> (u32, (String, String)), "sqlite-transport");
}
