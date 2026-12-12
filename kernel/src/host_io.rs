//! Runtime effects supplied by the caller. This module also compiles in the
//! standalone Safe Rust backend, so stream and file behavior is identical.

use std::io::{self, BufRead, Write};
use std::process::Command;
use std::{env, fs};

/// Observable control transfers, ordered with the host's I/O operations.
/// IDs are allocated afresh from zero for each top-level invocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ControlEvent {
    Create(u64),
    Resume(u64),
}

/// One invocation may be connected to process I/O or to an embedding host.
pub trait HostIo {
    fn control_event(&mut self, _event: ControlEvent) {}
    /// Set after evaluating operands, immediately before dispatch to the host.
    fn set_request_site(&mut self, _offset: usize) {}
    fn replace_copy(&mut self, _source: &str, _destination: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "atomic replacement unavailable",
        ))
    }
    fn print(&mut self, text: &str) -> io::Result<()>;
    fn eprint(&mut self, text: &str) -> io::Result<()>;
    fn read_line(&mut self) -> io::Result<String>;
    /// Return None at normal end of input. Empty lines are Some("").
    fn next_line(&mut self) -> io::Result<Option<String>> {
        match self.read_line() {
            Ok(line) => Ok(Some(line)),
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(None),
            Err(e) => Err(e),
        }
    }
    fn read_file(&mut self, path: &str) -> io::Result<String>;
    /// Open an independent, owned cursor so callbacks may reuse this host while reading.
    fn open_read(&mut self, _path: &str) -> io::Result<Box<dyn BufRead>> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "streaming file reads unavailable",
        ))
    }
    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()>;
    fn signal_pending(&mut self) -> io::Result<bool>;
    fn file_info(&mut self, _path: &str) -> io::Result<(String, (i64, i64))> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "file metadata unavailable",
        ))
    }
    fn path_within(&mut self, _path: &str, _root: &str) -> io::Result<bool> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "path resolution unavailable",
        ))
    }
    fn unix_time(&mut self) -> io::Result<i64> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "wall clock unavailable",
        ))
    }
    fn sleep_ms(&mut self, _millis: &u32) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "sleep unavailable",
        ))
    }
    fn append_file(&mut self, _path: &str, _text: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "file append unavailable",
        ))
    }
    fn temp_file(&mut self) -> io::Result<String> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "temporary files unavailable",
        ))
    }
    fn run_process_with(
        &mut self,
        _program: &str,
        _args: &[String],
        _cwd: &str,
        _overrides: &std::collections::BTreeMap<String, String>,
        _millis: &u32,
    ) -> io::Result<(u32, (String, String))> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "configured subprocesses unavailable",
        ))
    }
    fn read_file_bytes(&mut self, _path: &str) -> io::Result<Vec<u8>> {
        unsupported()
    }
    fn write_file_bytes(&mut self, _path: &str, _value: &[u8]) -> io::Result<()> {
        unsupported()
    }
    fn read_stdin_bytes(&mut self, _max: &u32) -> io::Result<Vec<u8>> {
        unsupported()
    }
    fn write_stdout_bytes(&mut self, _value: &[u8]) -> io::Result<()> {
        unsupported()
    }
    fn write_stderr_bytes(&mut self, _value: &[u8]) -> io::Result<()> {
        unsupported()
    }
    fn run_pipeline(
        &mut self,
        _commands: &[Vec<String>],
        _input: &str,
        _output: &str,
    ) -> io::Result<Vec<u32>> {
        unsupported()
    }
    fn pipeline_bytes(
        &mut self,
        _commands: &[Vec<String>],
        _input: &[u8],
    ) -> io::Result<(Vec<u32>, Vec<u8>)> {
        unsupported()
    }
    /// Return the immediate entry names, in lexical order.
    fn list_dir(&mut self, _path: &str) -> io::Result<Vec<String>> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "directory listing unavailable",
        ))
    }
    /// Copy the contents of one regular file, including arbitrary binary data.
    fn copy_file(&mut self, _source: &str, _destination: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "file copying unavailable",
        ))
    }
    fn rename_path(&mut self, _source: &str, _destination: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "path renaming unavailable",
        ))
    }
    fn remove_file(&mut self, _path: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "file removal unavailable",
        ))
    }
    /// Create the directory and missing parent directories.
    fn make_dir(&mut self, _path: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "directory creation unavailable",
        ))
    }
    /// Remove an empty directory.
    fn remove_dir(&mut self, _path: &str) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "directory removal unavailable",
        ))
    }
    fn glob(&mut self, _base: &str, _pattern: &str) -> io::Result<Vec<String>> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "path globbing unavailable",
        ))
    }
    fn env_get(&mut self, _name: &str) -> io::Result<Option<String>> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "environment unavailable",
        ))
    }
    /// Hosts may implement standard clients directly or forward their literal process requests.
    fn http_transport(&mut self, args: &[String]) -> io::Result<(u32, (String, String))> {
        parse_http_transport(args)?;
        self.run_process("curl", args)
    }
    fn sqlite_transport(
        &mut self,
        args: &[String],
        request_command: &str,
    ) -> io::Result<(u32, (String, String))> {
        if args.len() != 4 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid SQLite request",
            ));
        }
        let mut argv = vec![request_command.to_owned()];
        argv.extend_from_slice(args);
        self.run_process("risp", &argv)
    }
    /// Run an executable with literal argv and closed stdin. Return exit status and UTF-8 streams.
    fn run_process(
        &mut self,
        _program: &str,
        _args: &[String],
    ) -> io::Result<(u32, (String, String))> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "subprocesses unavailable",
        ))
    }
}

// Both backends accept the same fixed wire shape from http-curl-args. User data
// occupies argument values only; neither backend accepts arbitrary curl flags here.
struct HttpTransport<'a> {
    method: &'a str,
    url: &'a str,
    headers: Vec<String>,
    body: &'a str,
}
fn parse_http_transport(args: &[String]) -> io::Result<HttpTransport<'_>> {
    let invalid = || {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid HTTP transport request",
        )
    };
    let token = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
    };
    let mut it = args.iter().map(String::as_str);
    for fixed in [
        "--disable",
        "--silent",
        "--show-error",
        "--globoff",
        "--proto",
        "=http,https",
        "--connect-timeout",
        "10",
        "--max-time",
        "30",
        "--write-out",
        "%{stderr}%{response_code} %{method}\\n%{header_json}",
    ] {
        if it.next() != Some(fixed) {
            return Err(invalid());
        }
    }
    let method = match it.next() {
        Some("--head") => "HEAD",
        Some("--request") => it
            .next()
            .filter(|m| token(m) && *m != "HEAD")
            .ok_or_else(invalid)?,
        _ => return Err(invalid()),
    };
    let mut headers = Vec::new();
    let mut op = it.next();
    while op == Some("--header") {
        let field = it.next().ok_or_else(invalid)?;
        let name = field
            .split_once(':')
            .map(|(n, _)| n)
            .or_else(|| field.strip_suffix(';'));
        if !name.is_some_and(token) || field.bytes().any(|b| (b < 32 && b != b'\t') || b == 127) {
            return Err(invalid());
        }
        headers.push(field.to_owned());
        op = it.next();
    }
    let body = if op == Some("--data-raw") {
        let s = it
            .next()
            .filter(|s| method != "HEAD" && !s.is_empty() && !s.contains('\0'))
            .ok_or_else(invalid)?;
        op = it.next();
        s
    } else {
        ""
    };
    if op != Some("--url") {
        return Err(invalid());
    }
    let url = it.next().ok_or_else(invalid)?;
    let (scheme, address) = url.split_once("://").ok_or_else(invalid)?;
    if it.next().is_some()
        || !(scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https"))
        || address.is_empty()
        || url.chars().any(|c| c.is_control() || c == ' ')
    {
        return Err(invalid());
    }
    Ok(HttpTransport {
        method,
        url,
        headers,
        body,
    })
}

/// The successful value and diagnostic are stored in separate fields. An
/// error carries the neutral value of the declared result type.
pub fn outcome<T: Default>(result: io::Result<T>) -> (bool, (T, String)) {
    match result {
        Ok(value) => (true, (value, String::new())),
        Err(error) => (false, (T::default(), error.to_string())),
    }
}

#[derive(Default)]
pub struct ProcessHost {
    temporary: Option<super::everyday_io::TempFiles>,
    signal_probe: Option<fn() -> bool>,
    allow_read_ahead: bool,
    #[cfg(any(unix, windows))]
    input_file: Option<fs::File>,
}

impl ProcessHost {
    /// The probe consumes an interrupt notification. Installing operating
    /// system signal handlers is the responsibility of the process owner.
    pub fn with_signal_probe(probe: fn() -> bool) -> Self {
        Self {
            signal_probe: Some(probe),
            ..Self::default()
        }
    }

    /// Enable read-ahead for a complete script known never to give stdin to a child.
    pub fn allow_stdin_read_ahead(&mut self) {
        self.allow_read_ahead = true;
    }

    fn with_input<T>(
        &mut self,
        read: impl FnOnce(&mut dyn BufRead) -> io::Result<T>,
    ) -> io::Result<T> {
        #[cfg(any(unix, windows))]
        if !self.allow_read_ahead {
            if self.input_file.is_none() {
                #[cfg(unix)]
                let handle = {
                    use std::os::fd::AsFd;
                    io::stdin().as_fd().try_clone_to_owned()?
                };
                #[cfg(windows)]
                let handle = {
                    use std::os::windows::io::AsHandle;
                    io::stdin().as_handle().try_clone_to_owned()?
                };
                self.input_file = Some(fs::File::from(handle));
            }
            // Never pull the next line or chunk off the descriptor. The next
            // reader may be a child that inherits the original stdin handle.
            return read(&mut io::BufReader::with_capacity(
                1,
                self.input_file.as_mut().unwrap(),
            ));
        }
        read(&mut io::stdin().lock())
    }

    /// The REPL and the script it evaluates share one input position.
    pub fn read_command_line(&mut self, line: &mut String) -> io::Result<usize> {
        self.with_input(|input| input.read_line(line))
    }
}

fn unsupported<T>() -> io::Result<T> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "binary I/O or pipelines unavailable on this host",
    ))
}

fn write_raw(mut out: impl Write, bytes: &[u8]) -> io::Result<()> {
    out.write_all(bytes)?;
    out.flush()
}

fn print_line(mut stream: impl Write, text: &str) -> io::Result<()> {
    stream.write_all(text.as_bytes())?;
    stream.write_all(b"\n")?;
    stream.flush()
}

fn input_line(mut stream: impl BufRead) -> io::Result<String> {
    let mut line = String::new();
    if stream.read_line(&mut line)? == 0 {
        return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of input"));
    }
    if line.ends_with('\n') {
        line.pop();
        if line.ends_with('\r') {
            line.pop();
        }
    }
    Ok(line)
}

fn entry_name(name: std::ffi::OsString) -> io::Result<String> {
    name.into_string()
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 directory entry"))
}

fn regular_file(meta: fs::Metadata) -> io::Result<fs::Metadata> {
    if meta.is_file() {
        Ok(meta)
    } else {
        Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "copy requires regular files",
        ))
    }
}

impl HostIo for ProcessHost {
    fn replace_copy(&mut self, source: &str, destination: &str) -> io::Result<()> {
        super::everyday_io::replace_copy(source, destination)
    }
    fn file_info(&mut self, path: &str) -> io::Result<(String, (i64, i64))> {
        super::everyday_io::file_info(path)
    }
    fn path_within(&mut self, path: &str, root: &str) -> io::Result<bool> {
        super::everyday_io::path_within(path, root)
    }
    fn unix_time(&mut self) -> io::Result<i64> {
        super::everyday_io::unix_seconds(std::time::SystemTime::now())
    }
    fn sleep_ms(&mut self, millis: &u32) -> io::Result<()> {
        std::thread::sleep(std::time::Duration::from_millis(u64::from(*millis)));
        Ok(())
    }
    fn append_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?
            .write_all(text.as_bytes())
    }
    fn temp_file(&mut self) -> io::Result<String> {
        if self.temporary.is_none() {
            self.temporary = Some(super::everyday_io::TempFiles::new()?);
        }
        let (path, _) = self.temporary.as_mut().unwrap().create()?;
        path.into_os_string().into_string().map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 temporary directory")
        })
    }
    fn run_process_with(
        &mut self,
        program: &str,
        args: &[String],
        cwd: &str,
        overrides: &std::collections::BTreeMap<String, String>,
        millis: &u32,
    ) -> io::Result<(u32, (String, String))> {
        super::everyday_io::run_process_with(program, args, cwd, overrides, *millis)
    }
    #[cfg(feature = "native-services")]
    fn http_transport(&mut self, args: &[String]) -> io::Result<(u32, (String, String))> {
        let request = parse_http_transport(args)?;
        Ok(
            match risp_services::http_reply(
                request.method,
                request.url,
                &request.headers,
                request.body,
            ) {
                Ok(reply) => (0, reply),
                Err(e) => (1, (String::new(), e)),
            },
        )
    }
    #[cfg(feature = "native-services")]
    fn sqlite_transport(
        &mut self,
        args: &[String],
        _request_command: &str,
    ) -> io::Result<(u32, (String, String))> {
        let [path, mode, sql, params] = args else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid SQLite request",
            ));
        };
        Ok(match risp_services::execute(path, mode, sql, params) {
            Ok(value) => (0, (value, String::new())),
            Err(e) => (1, (String::new(), e)),
        })
    }

    fn read_file_bytes(&mut self, path: &str) -> io::Result<Vec<u8>> {
        fs::read(path)
    }
    fn write_file_bytes(&mut self, path: &str, value: &[u8]) -> io::Result<()> {
        fs::write(path, value)
    }
    fn read_stdin_bytes(&mut self, max: &u32) -> io::Result<Vec<u8>> {
        if *max == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "stdin chunk size must be positive",
            ));
        }
        // The limit is a maximum; one successful read (including a short read)
        // makes its bytes available immediately.
        let mut chunk = vec![0u8; (*max).min(64 * 1024) as usize];
        let n = self.with_input(|input| loop {
            match input.read(&mut chunk) {
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                result => break result,
            }
        })?;
        chunk.truncate(n);
        Ok(chunk)
    }
    fn write_stdout_bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        write_raw(io::stdout().lock(), bytes)
    }
    fn write_stderr_bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        write_raw(io::stderr().lock(), bytes)
    }
    fn run_pipeline(
        &mut self,
        commands: &[Vec<String>],
        input: &str,
        output: &str,
    ) -> io::Result<Vec<u32>> {
        super::process_pipeline::run(commands, input, output)
    }
    fn pipeline_bytes(
        &mut self,
        commands: &[Vec<String>],
        input: &[u8],
    ) -> io::Result<(Vec<u32>, Vec<u8>)> {
        super::process_pipeline::capture(commands, input)
    }

    fn print(&mut self, text: &str) -> io::Result<()> {
        print_line(io::stdout().lock(), text)
    }

    fn eprint(&mut self, text: &str) -> io::Result<()> {
        print_line(io::stderr().lock(), text)
    }

    fn read_line(&mut self) -> io::Result<String> {
        self.with_input(|input| input_line(input))
    }

    fn open_read(&mut self, path: &str) -> io::Result<Box<dyn BufRead>> {
        Ok(Box::new(io::BufReader::new(fs::File::open(path)?)))
    }
    fn read_file(&mut self, path: &str) -> io::Result<String> {
        fs::read_to_string(path)
    }

    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        fs::write(path, text.as_bytes())
    }

    fn list_dir(&mut self, path: &str) -> io::Result<Vec<String>> {
        let mut names = Vec::new();
        for entry in fs::read_dir(path)? {
            names.push(entry_name(entry?.file_name())?);
        }
        names.sort();
        Ok(names)
    }

    fn copy_file(&mut self, source: &str, destination: &str) -> io::Result<()> {
        // Reject an existing named pipe before a blocking open.
        regular_file(fs::metadata(source)?)?;
        match fs::metadata(destination) {
            Ok(meta) => {
                regular_file(meta)?;
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        let mut source_options = fs::OpenOptions::new();
        source_options.read(true);
        // While the input handle is open Windows denies writer handles to the
        // same file, including a second name for it.
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            source_options.share_mode(1); // FILE_SHARE_READ
        }
        let mut input = source_options.open(source)?;
        let _input_info = regular_file(input.metadata()?)?;
        // Check the opened handles before truncation so aliases and renames
        // between opening and checking cannot destroy the input.
        let mut options = fs::OpenOptions::new();
        options.write(true).create(true).truncate(false);
        #[cfg(not(any(unix, windows)))]
        options.read(true);
        let mut output = options.open(destination)?;
        let _output_info = regular_file(output.metadata()?)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if (_input_info.dev(), _input_info.ino()) == (_output_info.dev(), _output_info.ino()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "source and destination are the same file",
                ));
            }
        }
        #[cfg(any(unix, windows))]
        {
            output.set_len(0)?;
            io::copy(&mut input, &mut output)?;
        }
        // On other platforms the standard library exposes no file identity.
        // Compare contents before changing the opened destination. This also
        // handles identical files reachable through different names.
        #[cfg(not(any(unix, windows)))]
        {
            use std::io::{Read, Seek};
            let mut bytes = Vec::new();
            let mut old = Vec::new();
            input.read_to_end(&mut bytes)?;
            output.read_to_end(&mut old)?;
            if old == bytes {
                return Ok(());
            }
            output.rewind()?;
            output.set_len(0)?;
            output.write_all(&bytes)?;
        }
        Ok(())
    }

    fn rename_path(&mut self, source: &str, destination: &str) -> io::Result<()> {
        fs::rename(source, destination)
    }

    fn remove_file(&mut self, path: &str) -> io::Result<()> {
        fs::remove_file(path)?;
        if let Some(temporary) = &mut self.temporary {
            temporary.forget(std::path::Path::new(path));
        }
        Ok(())
    }

    fn make_dir(&mut self, path: &str) -> io::Result<()> {
        fs::create_dir_all(path)
    }

    fn remove_dir(&mut self, path: &str) -> io::Result<()> {
        fs::remove_dir(path)
    }

    fn glob(&mut self, base: &str, pattern: &str) -> io::Result<Vec<String>> {
        super::path_glob::paths(base, pattern)
    }

    fn env_get(&mut self, name: &str) -> io::Result<Option<String>> {
        if name.is_empty() || name.contains(['=', '\0']) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid environment variable name",
            ));
        }
        match env::var(name) {
            Ok(value) => Ok(Some(value)),
            Err(env::VarError::NotPresent) => Ok(None),
            Err(env::VarError::NotUnicode(_)) => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "non-UTF-8 environment value",
            )),
        }
    }

    fn run_process(
        &mut self,
        program: &str,
        args: &[String],
    ) -> io::Result<(u32, (String, String))> {
        let out = Command::new(program).args(args).output()?;
        let status = super::process_pipeline::exit_code(out.status)?;
        let text = |bytes| {
            String::from_utf8(bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
        };
        Ok((status, (text(out.stdout)?, text(out.stderr)?)))
    }

    fn signal_pending(&mut self) -> io::Result<bool> {
        let probe = self.signal_probe.ok_or_else(|| {
            io::Error::new(io::ErrorKind::Unsupported, "no interrupt source configured")
        })?;
        Ok(probe())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn line_input_distinguishes_blank_unterminated_and_eof() {
        let mut input = Cursor::new(b"\r\nhello\nworld\r");
        assert_eq!(input_line(&mut input).unwrap(), "");
        assert_eq!(input_line(&mut input).unwrap(), "hello");
        assert_eq!(input_line(&mut input).unwrap(), "world\r");
        assert_eq!(
            input_line(&mut input).unwrap_err().kind(),
            io::ErrorKind::UnexpectedEof
        );
        assert_eq!(
            input_line(&[0xff][..]).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
    }

    #[cfg(unix)]
    #[test]
    fn directory_rejects_non_utf8_names() {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;

        let error = entry_name(OsString::from_vec(vec![0xff])).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert_eq!(entry_name("文".into()).unwrap(), "文");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn list_dir_reads_names_as_strict_utf8() {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;

        let dir = env::temp_dir().join(format!("risp-list-dir-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let bad = dir.join(OsString::from_vec(vec![0xff]));
        // Some mounted volumes enforce Unicode names even on Linux.
        if fs::write(&bad, b"").is_ok() {
            let result = ProcessHost::default().list_dir(dir.to_str().unwrap());
            fs::remove_file(bad).unwrap();
            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::InvalidData);
        }
        fs::remove_dir(dir).unwrap();
    }
}
