// Exercise the desktop session transport without a display or a widget library.
#[path = "../src/editor/session.rs"]
mod session;

use risp_interpreter::{HostIo, ProcessHost};
use session::Session;
use std::fs;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant};

fn start(document: &Path, source: &str) -> (Session, PathBuf) {
    start_as(document, source, session::Purpose::Restricted)
}

fn start_as(document: &Path, source: &str, purpose: session::Purpose) -> (Session, PathBuf) {
    let mut owner = ProcessHost::default();
    let snapshot = owner.temp_file().unwrap();
    fs::write(&snapshot, source).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let path = Path::new(&snapshot);
        for item in [path, path.parent().unwrap()] {
            assert_eq!(fs::metadata(item).unwrap().permissions().mode() & 0o077, 0);
        }
    }
    let session = Session::start(
        Path::new(env!("CARGO_BIN_EXE_risp")),
        document,
        &snapshot,
        owner,
        purpose,
    )
    .unwrap();
    assert_eq!(session.purpose, purpose);
    (session, snapshot.into())
}

// None waits for a successful exit. Some(text) requires output while the
// child is alive, so buffering the transcript until exit cannot pass.
fn read_until(session: &mut Session, output: &mut String, marker: Option<&str>) {
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        let exit = session.poll(|chunk| output.push_str(&chunk)).unwrap();
        if let Some(status) = exit {
            assert!(status.success() && marker.is_none(), "{status}: {output}");
            return;
        }
        if marker.is_some_and(|text| output.contains(text)) {
            return;
        }
        assert!(
            Instant::now() < deadline,
            "timed out waiting for {marker:?}"
        );
        thread::sleep(Duration::from_millis(5));
    }
}

fn assert_released(snapshot: &Path) {
    assert!(!snapshot.exists());
    assert!(!snapshot.parent().unwrap().exists());
}

#[test]
fn unsaved_program_streams_both_outputs_and_accepts_utf8_before_eof() {
    let mut owner = ProcessHost::default();
    let document = PathBuf::from(owner.temp_file().unwrap());
    let original = "; saved version\n";
    fs::write(&document, original).unwrap();
    let (mut session, snapshot) = start(
        &document,
        "(def echo () () Unit (print (read-line)))\n(print \"ready\")",
    );
    let mut output = String::new();
    read_until(&mut session, &mut output, Some("ready\n"));
    assert!(session.accepting());
    session.send("(eprint \"diagnostic\")\n".into()).unwrap();
    read_until(&mut session, &mut output, Some("diagnostic\n"));

    // The multi-byte character crosses an 8192-byte output chunk boundary.
    let line = format!("{}雪 from stdin", "a".repeat(8191));
    session
        .send(format!("(echo)\n{line}\n:effects (echo)\n"))
        .unwrap();
    session.eof();
    assert!(!session.accepting());
    assert!(session.send("(print \"late\")\n".into()).is_err());
    read_until(&mut session, &mut output, None);
    assert_eq!(
        output,
        format!("ready\ndiagnostic\n{line}\n(print read-line)\n")
    );
    drop(session);
    assert_released(&snapshot);
    assert_eq!(fs::read_to_string(&document).unwrap(), original);
}

#[test]
fn stop_a_read_and_start_fresh_without_creating_the_document() {
    let mut owner = ProcessHost::default();
    let marker = PathBuf::from(owner.temp_file().unwrap());
    let document = marker.with_file_name("new document.risp");
    let (mut first, first_snapshot) = start(&document, "(print \"waiting\")\n(print (read-line))");
    let mut output = String::new();
    read_until(&mut first, &mut output, Some("waiting\n"));
    drop(first);
    assert_released(&first_snapshot);

    let (mut next, next_snapshot) = start(&document, "(add 1 2)");
    next.eof();
    output.clear();
    read_until(&mut next, &mut output, None);
    assert_eq!(output, "(word 3)\n");
    drop(next);
    assert_released(&next_snapshot);
    assert!(!document.exists());
}

#[test]
fn given_a_private_snapshot_then_only_execution_sessions_accept_input() {
    let mut owner = ProcessHost::default();
    let document = PathBuf::from(owner.temp_file().unwrap());
    for purpose in [
        session::Purpose::Check,
        session::Purpose::Inspect("modules", 0),
        session::Purpose::Full,
        session::Purpose::Restricted,
    ] {
        let (mut session, snapshot) = start_as(&document, "(print \"ready\")", purpose);
        assert_eq!(
            session.accepting(),
            matches!(
                purpose,
                session::Purpose::Full | session::Purpose::Restricted
            )
        );
        session.eof();
        let mut output = String::new();
        read_until(&mut session, &mut output, None);
        if matches!(purpose, session::Purpose::Inspect(..)) {
            assert_eq!(output, "Modules  none");
        } else if purpose == session::Purpose::Check {
            assert!(
                output.contains("(print)") && !output.contains("ready"),
                "{output}"
            );
        } else {
            assert_eq!(output, "ready\n");
        }
        drop(session);
        assert_released(&snapshot);
    }
}
