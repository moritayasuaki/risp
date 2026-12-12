//! Process fixture for observations outside risp's UTF-8 subprocess interface.
//! All decisions about what to execute and compare belong to the risp driver.
use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Read, Write};
use std::process::{Command, ExitStatus, Stdio};
use std::thread;

fn status_code(status: ExitStatus) -> i32 {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status
            .code()
            .unwrap_or_else(|| 128 + status.signal().unwrap())
    }
    #[cfg(not(unix))]
    status.code().unwrap_or(1)
}

fn argument(arg: &String) -> OsString {
    #[cfg(unix)]
    if arg == "@invalid-utf8@" {
        use std::os::unix::ffi::OsStringExt;
        return OsString::from_vec(vec![255]);
    }
    arg.into()
}

#[cfg(unix)]
fn synchronized(cmd: &mut Command) -> io::Result<std::process::Output> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // The guest flushes 'ready' before blocking on each line. Wait for both
    // polls before proceeding, so one delivery cannot satisfy both rounds.
    let pid = child.id().to_string();
    let mut bytes = Vec::new();
    let mut read = |n| -> io::Result<()> {
        let from = bytes.len();
        bytes.resize(from + n, 0);
        child
            .stdout
            .as_mut()
            .unwrap()
            .read_exact(&mut bytes[from..])
    };
    for signal in ["-INT", "-TERM"] {
        read(b"ready\n".len())?;
        if !Command::new("/bin/kill")
            .args([signal, &pid])
            .status()?
            .success()
        {
            return Err(io::Error::other("signal delivery failed"));
        }
        child.stdin.as_mut().unwrap().write_all(b"\n")?;
        read(b"pending\nclear\n".len())?;
    }
    let mut result = child.wait_with_output()?;
    bytes.append(&mut result.stdout);
    result.stdout = bytes;
    Ok(result)
}

fn capture(cmd: &mut Command, data: Vec<u8>, mode: &str) -> io::Result<std::process::Output> {
    #[cfg(unix)]
    if mode == "signals" {
        return synchronized(cmd);
    }
    #[cfg(unix)]
    if mode == "closed" {
        use std::os::fd::OwnedFd;
        let (write, read) = std::os::unix::net::UnixStream::pair()?;
        drop(read);
        return cmd.stdout(Stdio::from(OwnedFd::from(write))).output();
    }
    if mode == "devices" {
        cmd.env("RISP_SCRIPT_EMPTY", "");
    } else if mode != "capture" {
        return Err(io::Error::other("unsupported fixture mode"));
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    let writer = thread::spawn(move || stdin.write_all(&data));
    let result = child.wait_with_output()?;
    if let Err(e) = writer.join().unwrap() {
        if e.kind() != io::ErrorKind::BrokenPipe {
            return Err(e);
        }
    }
    Ok(result)
}

fn main() -> io::Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode, input, out, err, cwd, program, argv @ ..] => {
            let mut cmd = Command::new(program);
            cmd.args(argv.iter().map(argument));
            if !cwd.is_empty() {
                cmd.current_dir(cwd);
            }
            let data = fs::read(input)?;
            let result = capture(&mut cmd, data, mode)?;
            fs::write(out, result.stdout)?;
            fs::write(err, result.stderr)?;
            println!("{}", status_code(result.status));
        }
        _ => {
            return Err(io::Error::other(
                "unsupported verification fixture arguments",
            ))
        }
    }
    Ok(())
}
