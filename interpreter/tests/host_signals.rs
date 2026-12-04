#![cfg(any(target_os = "macos", target_os = "linux"))]

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

#[test]
fn interrupt_survives_repeated_delivery() {
    assert_cancellation(&["--trap-int"], ["-INT", "-INT"]);
}

#[test]
fn termination_survives_repeated_delivery() {
    assert_cancellation(&["--trap-term"], ["-TERM", "-TERM"]);
}

#[test]
fn interrupt_and_termination_can_share_one_pending_flag() {
    assert_cancellation(&["--trap-int", "--trap-term"], ["-INT", "-TERM"]);
}

fn assert_cancellation(flags: &[&str], signals: [&str; 2]) {
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let source = std::env::temp_dir().join(format!(
        "risp-signal-{}-{stamp}-{}.risp",
        std::process::id(),
        signals.join("")
    ));
    let program = concat!(
        include_str!("../../examples/interrupt.risp"),
        "(def twice () () Unit (begin (drop (interrupt)) ",
        "(drop (if (signal-pending) (print \"stale\") (print \"clear\"))) (interrupt)))"
    );
    fs::File::create_new(&source)
        .unwrap()
        .write_all(program.as_bytes())
        .unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_risp"))
        .args(["run", source.to_str().unwrap(), "twice"])
        .args(flags)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn();
    let mut child = child.unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    let mut stdin = child.stdin.take().unwrap();
    for (round, signal) in signals.into_iter().enumerate() {
        // The flushed greeting means the child has installed its handler and
        // will wait for a line before polling its signal source.
        assert_eq!(lines.next().unwrap().unwrap(), "Press Ctrl-C, then Enter.");
        let status = Command::new("kill")
            .args([signal, &child.id().to_string()])
            .status()
            .unwrap();
        assert!(status.success());
        stdin.write_all(b"\n").unwrap();
        assert_eq!(lines.next().unwrap().unwrap(), "Interrupt received.");
        if round == 0 {
            assert_eq!(lines.next().unwrap().unwrap(), "clear");
        }
    }
    drop(stdin);
    assert!(child.wait().unwrap().success());
    fs::remove_file(source).unwrap();
}
