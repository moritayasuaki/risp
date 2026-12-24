//! Compare the validated module's Lean execution with the interpreter and
//! the same emitted bytes compiled against the compiler tests' scripted host.
use risp_compiler::emit_module;
use risp_kernel::{prepare, Ready};
use std::{env, fs, path::Path, process::Command};

#[derive(Clone, Copy, Debug)]
struct Case {
    path: Option<&'static str>,
    lines: &'static [&'static str],
    pending: bool,
    stdout_limit: Option<usize>,
    // Request number and byte count in the virtual host's failure schedule.
    partial_write: Option<(usize, usize)>,
}

const NORMAL: Case = Case {
    path: None,
    lines: &[],
    pending: false,
    stdout_limit: None,
    partial_write: None,
};

fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap_or_else(|err| panic!("{cmd:?}: {err}"));
    assert!(
        output.status.success(),
        "{cmd:?}: {}\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("text output")
}

// This module and the native runner compile exactly the same HostIo methods.
// Compare requests and final status to Lean, and replies, unread input,
// control IDs, all file bytes and both streams to the native execution.
#[allow(dead_code)]
mod interpreter {
    use super::Case;
    use risp_kernel::{ControlEvent, HostIo, Kind, Ready, Value};
    include!("../../../compiler/tests/support/scripted_host.rs");

    pub fn observe(program: &Ready, sample: &str, case: Case) -> (String, String) {
        let path = case.path;
        let mut host = ScriptedHost {
            input: case.lines.iter().copied().map(str::to_owned).collect(),
            pending: case.pending,
            stdout_limit: case.stdout_limit,
            ..Default::default()
        };
        let mut expected = ScriptedHost {
            input: host.input.clone(),
            ..Default::default()
        };
        let args = path.into_iter().map(|p| Value::String(p.into())).collect();
        let result = program.invoke_with_host("main", &[], args, None, &mut host);
        let status = if case.partial_write.is_some() {
            let error = result.unwrap_err();
            assert_eq!(error.kind, Kind::HostError);
            assert!(error.message.contains("partial write"));
            "failed"
        } else {
            assert_eq!(result.unwrap(), Value::Unit);
            "ok"
        };
        // Independent checks on the shared fixture, especially truncation on
        // partial writes and suppression of a queued action after failure.
        match (sample, path) {
            ("resume", None) => expected.stdout = b"body\nsecond\nfirst\n42\n".to_vec(),
            ("handler-callbacks", None) => expected.stdout = b"info: ready\n".to_vec(),
            ("handler-nested", None) => {
                if case.stdout_limit.is_some() {
                    // The innermost action fails before the middle frame can delegate.
                    expected.stdout = b"body\nau".to_vec();
                    expected.stderr = b"outer\nmiddle\n".to_vec();
                } else {
                    expected.stdout = b"body\naudit\nforwarded\nfirst\n".to_vec();
                    expected.stderr = b"outer\nmiddle\nouter\n".to_vec();
                }
            }
            ("handler-recursive", None) => {
                if case.stdout_limit.is_some() {
                    // Failure in the base case skips every deferred countdown label.
                    expected.stdout = b"bo".to_vec();
                } else {
                    expected.stdout = b"body\n".to_vec();
                    expected.stderr = b"1\n2\n3\n".to_vec();
                }
            }
            ("handler-tree", None) => {
                // Each child unwinds its own frame before the parent prints.
                expected.stderr = b"1\n1\n2\n".to_vec();
                expected.stdout = b"4\n".to_vec();
            }
            ("handler-higher", None) => {
                // All three indirect calls resume before the base case prints.
                if case.stdout_limit.is_some() {
                    expected.stdout = b"do".to_vec();
                } else {
                    expected.stdout = b"done\n".to_vec();
                    expected.stderr = b"1\n2\n3\n".to_vec();
                }
            }
            ("handler-higher-mutual", Some(dest)) => {
                assert_eq!(expected.input.pop_front().unwrap(), "hello");
                let bytes = if dest == "damaged" {
                    // The captured writer fails after its own operation resumes.
                    b"he".to_vec()
                } else {
                    expected.stderr = b"save\nsend\nreceive\nsend\n".to_vec();
                    b"hello".to_vec()
                };
                expected.files.insert(dest.into(), bytes);
            }
            ("handler-file-input", Some(dest)) => {
                let line = expected.input.pop_front().unwrap();
                if dest == "damaged" {
                    // A truncated save leaves half a character and skips the load.
                    expected.files.insert(dest.into(), vec![0xf0, 0x9f]);
                } else {
                    expected.stdout = if line.is_empty() {
                        b"(empty)\n".to_vec()
                    } else {
                        format!("read: {line}\n").into_bytes()
                    };
                    expected.stderr = b"done\n".to_vec();
                    expected.files.insert(dest.into(), line.into_bytes());
                }
            }
            ("handler-contexts", None) => {
                if case.stdout_limit.is_some() {
                    // Failure before A resumes prevents entry to B's handler.
                    expected.stdout = b"a".to_vec();
                } else {
                    expected.stdout = b"a\n".to_vec();
                    expected.stderr = b"b\n".to_vec();
                }
            }
            ("handler-pipeline", None) => {
                assert_eq!(expected.input.pop_front().unwrap(), "🌍");
                if case.stdout_limit.is_some() {
                    // Split a UTF-8 character. No deferred log or final answer runs.
                    expected.stdout = b"3-2-1-\xf0\x9f".to_vec();
                } else {
                    expected.stdout = "3-2-1-🌍\ndone\n".as_bytes().to_vec();
                    expected.stderr = b"1\n2\n3\n".to_vec();
                }
            }
            ("handler-guards", None) => {
                let first = expected.input.pop_front().unwrap();
                let backup = expected.input.pop_front().unwrap();
                let label = if first.is_empty() { backup } else { first };
                if case.stdout_limit.is_some() {
                    // The swapped label fails mid-character, skipping both logs.
                    expected.stdout = "備".as_bytes()[..2].to_vec();
                } else {
                    if label.is_empty() {
                        expected.stderr = b"missing label\n".to_vec();
                    } else {
                        expected.stdout = format!("{label}\n").into_bytes();
                    }
                    expected.stderr.extend_from_slice(b"backup\nfirst\n");
                }
            }
            ("handler-equations", None) => {
                let cue = expected.input.pop_front().unwrap();
                let played = if cue == "ドン" {
                    "ドンドン"
                } else {
                    &cue
                };
                if let Some(limit) = case.stdout_limit {
                    // A partial write cuts off the first character of the second beat.
                    expected.stdout = played.as_bytes()[..limit].to_vec();
                } else {
                    expected.stdout = format!("{played}\n").into_bytes();
                    expected.stderr = b"played\n".to_vec();
                }
            }
            ("handler-line-tail" | "handler-indirect-tail", None) => {
                let text = expected.input.pop_front().unwrap();
                // Compute the suffixes independently from byte boundaries.
                for (offset, _) in text.char_indices() {
                    expected
                        .stdout
                        .extend_from_slice(&text.as_bytes()[offset..]);
                    expected.stdout.push(b'\n');
                }
                if let Some(limit) = case.stdout_limit {
                    // An interrupted second print cancels every deferred log.
                    expected.stdout.truncate(limit);
                } else {
                    for (offset, _) in text.char_indices().rev() {
                        expected
                            .stderr
                            .extend_from_slice(&text.as_bytes()[offset..]);
                        expected.stderr.push(b'\n');
                    }
                }
            }
            ("handler-file-tail" | "handler-closure-tail", Some(dest)) => {
                let text = expected.input.pop_front().unwrap();
                if dest == "damaged" {
                    expected
                        .files
                        .insert(dest.into(), text.as_bytes()[..2].to_vec());
                } else {
                    let tag = if sample == "handler-closure-tail" {
                        format!("{dest}: ")
                    } else {
                        "> ".to_owned()
                    };
                    for (offset, _) in text.char_indices().rev() {
                        expected.stderr.extend_from_slice(tag.as_bytes());
                        expected
                            .stderr
                            .extend_from_slice(&text.as_bytes()[offset..]);
                        expected.stderr.push(b'\n');
                    }
                    expected.files.insert(dest.into(), text.into_bytes());
                }
            }
            ("handler-lex", None) => {
                // The next read happens only after the outer prefix resumes.
                let x = expected.input.pop_front().unwrap();
                let y = expected.input.pop_front().unwrap();
                match (x.as_str(), y.as_str()) {
                    ("", "") => {}
                    ("a", "") => {
                        assert_eq!(expected.input.pop_front().as_deref(), Some(""));
                        expected.stdout = b"a\n".to_vec();
                        expected.stderr = b"a\n".to_vec();
                    }
                    ("ab", "z") => {
                        assert_eq!(expected.input.pop_front().as_deref(), Some("🌍"));
                        if case.stdout_limit.is_some() {
                            // Stop halfway through the reset value. No pending
                            // action runs and the second reset remains unread.
                            expected.stdout = b"z\nab\n\xf0\x9f".to_vec();
                        } else {
                            assert_eq!(expected.input.pop_front().as_deref(), Some("c"));
                            expected.stdout = "z\nab\n🌍\nb\nc\n".as_bytes().to_vec();
                            expected.stderr = "c\nb\n🌍\nab\nz\n".as_bytes().to_vec();
                        }
                    }
                    _ => unreachable!(),
                }
            }
            ("handler-lex-closure", Some(dest)) => {
                let text = expected.input.pop_front().unwrap();
                if dest == "damaged" {
                    // The file write fails before reading the rows.
                    expected.files.insert(dest.into(), vec![0xf0, 0x9f]);
                } else {
                    let rows = expected.input.pop_front().unwrap();
                    if !text.is_empty() && !rows.is_empty() {
                        assert_eq!((text.as_str(), rows.as_str()), ("猫X", "ab"));
                        if case.stdout_limit.is_some() {
                            // A failure after reloading the file cancels both
                            // deferred labels from the first row.
                            expected.stdout = "b/猫X\nb/X\n/".as_bytes().to_vec();
                            expected.stdout.push(0xe7);
                        } else {
                            expected.stdout = "b/猫X\nb/X\n/猫X\n/X\n".as_bytes().to_vec();
                            expected.stderr = "/X\n/猫X\nb/X\nb/猫X\n".as_bytes().to_vec();
                        }
                    }
                    expected.files.insert(dest.into(), text.into_bytes());
                }
            }
            ("handler-sct", None) => {
                let x = expected.input.pop_front().unwrap();
                let y = expected.input.pop_front().unwrap();
                match (x.as_str(), y.as_str()) {
                    ("", "z") => {}
                    ("ab", "") => {
                        // The second argument becomes the first after one turn.
                        expected.stdout = b"ab\n".to_vec();
                        expected.stderr = b"ab\n".to_vec();
                    }
                    ("ab", "🌍") => {
                        if case.stdout_limit.is_some() {
                            expected.stdout = b"ab\n\xf0\x9f".to_vec();
                        } else {
                            expected.stdout = "ab\n🌍\nb\n".as_bytes().to_vec();
                            expected.stderr = "b\n🌍\nab\n".as_bytes().to_vec();
                        }
                    }
                    _ => unreachable!(),
                }
            }
            ("handler-sct-closure", Some(dest)) => {
                let text = expected.input.pop_front().unwrap();
                if dest == "damaged" {
                    // Failure before the rotation keeps both counters unread.
                    expected.files.insert(dest.into(), vec![0xf0, 0x9f]);
                } else {
                    let x = expected.input.pop_front().unwrap();
                    let y = expected.input.pop_front().unwrap();
                    if !text.is_empty() && !x.is_empty() {
                        assert_eq!((text.as_str(), x.as_str(), y.as_str()), ("猫X", "ab", "z"));
                        if case.stdout_limit.is_some() {
                            // The second file scan fails in the middle of 猫,
                            // so no deferred action from either scan runs.
                            expected.stdout = "z/猫X\nz/X\nb/".as_bytes().to_vec();
                            expected.stdout.push(0xe7);
                        } else {
                            expected.stdout =
                                "z/猫X\nz/X\nb/猫X\nb/X\n/猫X\n/X\n".as_bytes().to_vec();
                            expected.stderr =
                                "/X\n/猫X\nb/X\nb/猫X\nz/X\nz/猫X\n".as_bytes().to_vec();
                        }
                    }
                    expected.files.insert(dest.into(), text.into_bytes());
                }
            }
            ("handler-antichain", None) => {
                assert_eq!(expected.input.pop_front().as_deref(), Some("abc"));
                assert_eq!(expected.input.pop_front().as_deref(), Some("xy"));
                // The first poll consumes the signal. The retained label
                // becomes visible only after four callback invocations.
                let last = if case.pending { "a" } else { "*" };
                expected.stdout = format!("abc/a\nxy/b\nbc/c\ny/d\nc/{last}\n").into_bytes();
                expected.stderr = format!("c/{last}\ny/d\nbc/c\nxy/b\nabc/a\n").into_bytes();
            }
            ("handler-symbolic" | "handler-correlated" | "handler-reordered", None) => {
                for input in ["abc", "xy", "a", "b", "c", "-", "-"] {
                    assert_eq!(expected.input.pop_front().as_deref(), Some(input));
                }
                // A pending signal suppresses the command to set flag a.
                // Both remaining commands and both no-ops still run.
                // The paired programs use different slot orders but must
                // display the same labels for every switch.
                let labels = match (sample, case.pending) {
                    ("handler-correlated" | "handler-reordered", true) => [
                        "abc/00-00-00-00",
                        "xy/11-00-00-00",
                        "bc/11-00-11-00",
                        "y/11-00-11-11",
                        "c/11-00-11-11",
                    ],
                    ("handler-correlated" | "handler-reordered", false) => [
                        "abc/00-00-00-00",
                        "xy/00-11-00-00",
                        "bc/00-11-11-00",
                        "y/00-11-11-11",
                        "c/00-11-11-11",
                    ],
                    (_, true) => ["abc/0000", "xy/1000", "bc/1010", "y/1011", "c/1011"],
                    (_, false) => ["abc/0000", "xy/0100", "bc/0110", "y/0111", "c/0111"],
                };
                for label in labels {
                    expected.stdout.extend_from_slice(label.as_bytes());
                    expected.stdout.push(b'\n');
                }
                for label in labels.into_iter().rev() {
                    expected.stderr.extend_from_slice(label.as_bytes());
                    expected.stderr.push(b'\n');
                }
            }
            ("handler-descent", None) => {
                // An interrupted print suppresses all deferred labels and
                // leaves any later lines unread.
                for _ in 0..3 {
                    let line = expected.input.pop_front().unwrap();
                    expected.stdout.extend_from_slice(line.as_bytes());
                    expected.stdout.push(b'\n');
                    if let Some(limit) = case.stdout_limit {
                        if expected.stdout.len() > limit {
                            expected.stdout.truncate(limit);
                            break;
                        }
                    }
                }
                if case.stdout_limit.is_none() {
                    expected.stderr = b"1\n2\n3\n".to_vec();
                }
            }
            ("handler-complete", None) => {
                let label = expected.input.pop_front().unwrap();
                let pair = format!("{label}/{label}\n");
                if let Some(limit) = case.stdout_limit {
                    // An interrupted second copy prevents the deferred log.
                    expected.stdout = pair.as_bytes()[..limit].to_vec();
                } else {
                    expected.stdout = pair.into_bytes();
                    expected.stderr = b"paired\n".to_vec();
                }
            }
            ("handler-multi", None) => {
                assert_eq!(expected.input.pop_front().unwrap(), "red");
                assert_eq!(expected.input.pop_front().unwrap(), "blue");
                if case.stdout_limit.is_some() {
                    // The second echo fails before transfer and cancels the first suffix.
                    expected.stdout = b"> red\n> b".to_vec();
                } else {
                    expected.stdout = b"> red\n> blue\n".to_vec();
                    expected.stderr = b"blue\nred\n".to_vec();
                }
            }
            ("handler-generic", None) => {
                if case.stdout_limit.is_some() {
                    // The U32 callback fails after the String callback succeeded.
                    expected.stdout = b"ready\n4".to_vec();
                } else {
                    expected.stdout = b"ready\n42\n".to_vec();
                    expected.stderr = b"1\n1\n2\n".to_vec();
                }
            }
            ("handler-mutual", Some(dest)) => {
                if expected.input.pop_front().unwrap() == "write" {
                    assert_eq!(expected.input.pop_front().unwrap(), "hello");
                    let bytes = if dest == "damaged" {
                        // All four tokens have resumed. A failed write skips every log.
                        b"he".to_vec()
                    } else {
                        expected.stderr = b"pong\nping\npong\nping\n".to_vec();
                        b"hello".to_vec()
                    };
                    expected.files.insert(dest.into(), bytes);
                } else {
                    expected.stdout = format!("{dest}\n").into_bytes();
                    expected.stderr = b"ping\npong\nping\n".to_vec();
                }
            }
            ("handler-round-trip", Some(dest)) => {
                assert_eq!(expected.input.pop_front().unwrap(), "hello");
                let bytes = if dest == "damaged" {
                    b"go".to_vec()
                } else {
                    expected.stderr = b"saved\n".to_vec();
                    b"got hello".to_vec()
                };
                expected.files.insert(dest.into(), bytes);
            }
            _ => unreachable!(),
        }
        assert_eq!(host.files, expected.files);
        assert_eq!(host.stdout, expected.stdout);
        assert_eq!(host.stderr, expected.stderr);
        assert_eq!(host.input, expected.input);
        assert_eq!(host.pending, expected.pending);
        let mut trace = String::new();
        for (request, _) in &host.events {
            trace.push_str(request);
            trace.push('\n');
        }
        let input: Vec<u8> = host
            .input
            .iter()
            .flat_map(|s| s.bytes().chain([b'\n']))
            .collect();
        trace.push_str(&format!(
            "stdin {input:?}\nstdout {:?}\nstderr {:?}\n",
            host.stdout, host.stderr
        ));
        for (name, bytes) in &host.files {
            trace.push_str(&format!("file {name:?} {bytes:?}\n"));
        }
        (
            format!("{trace}{status}\n"),
            format!("{host:?}\n{status}\n"),
        )
    }
}

fn compile(program: &Ready, rust: &str, driver: &Path, bin: &Path) {
    // The compiler numbers private functions by their source body offset,
    // including lifted lambdas. Locate main without hard-coding its index.
    let mut functions: Vec<_> = program.functions().iter().collect();
    functions.sort_by_key(|(_, f)| f.body.offset);
    let id = functions
        .iter()
        .position(|(name, _)| *name == "main")
        .unwrap();
    let args = match functions[id].1.signature.params.len() {
        0 => "",
        1 => "path.expect(\"path\"), ",
        _ => panic!("unsupported fixture arity"),
    };
    let mut source = rust.to_owned();
    source.push_str("\nmod scripted {\nuse super::{HostIo, risp_host::ControlEvent};\n");
    source.push_str(include_str!(
        "../../../compiler/tests/support/scripted_host.rs"
    ));
    source.push_str(&format!(
        r#"
    pub fn run() {{
        let mut host = ScriptedHost::default();
        let mut args = std::env::args().skip(1);
        let path = args.next().filter(|s| !s.is_empty());
        host.stdout_limit = args.next().filter(|n| !n.is_empty()).map(|n| n.parse().unwrap());
        host.pending = args.next().unwrap().parse().unwrap();
        host.input = args.collect();
        let result = super::g{id}({args}&mut super::ControlRun::new(&mut host));
        let status = match result {{
            Ok(()) => "ok",
            Err(error) if error.to_string().contains("partial write") => "failed",
            Err(error) => panic!("unexpected error: {{error}}"),
        }};
        println!("{{host:?}}\n{{status}}");
    }}
}}
fn main() {{ scripted::run() }}
"#
    ));
    fs::write(driver, source).unwrap();
    let rustc = env::var_os("RUSTC")
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "rustc".into());
    run(Command::new(rustc)
        .arg("--edition=2021")
        .arg(driver)
        .arg("-o")
        .arg(bin));
}

fn main() {
    let scratch = env::args_os()
        .nth(1)
        .expect("verification scratch directory");
    let dir = Path::new(&scratch);
    let module = dir.join("handler_trace_module.rs");
    let driver = dir.join("handler_trace_driver.rs");
    let bin = dir.join(format!("handler_trace_driver{}", env::consts::EXE_SUFFIX));
    let write = Case {
        path: Some("log"),
        lines: &["hello"],
        ..NORMAL
    };
    let damaged = Case {
        path: Some("damaged"),
        partial_write: Some((1, 2)),
        ..write
    };
    let relay = Case {
        lines: &["hello", "unread"],
        ..write
    };
    let relay_failure = Case {
        lines: relay.lines,
        ..damaged
    };
    let save = Case {
        lines: &["write", "hello", "unread"],
        ..write
    };
    let failure = Case {
        path: Some("damaged"),
        partial_write: Some((2, 2)),
        ..save
    };
    let preview = Case {
        lines: &["preview", "unread"],
        ..write
    };
    let audit_failure = Case {
        stdout_limit: Some(b"body\nau".len()),
        partial_write: Some((3, 2)),
        ..NORMAL
    };
    let base_failure = Case {
        stdout_limit: Some(2),
        partial_write: Some((0, 2)),
        ..NORMAL
    };
    let console = Case {
        lines: &["red", "blue", "unread"],
        ..NORMAL
    };
    let echo_failure = Case {
        stdout_limit: Some(b"> red\n> b".len()),
        partial_write: Some((3, 3)),
        ..console
    };
    let number_failure = Case {
        stdout_limit: Some(b"ready\n4".len()),
        partial_write: Some((1, 1)),
        ..NORMAL
    };
    let context_failure = Case {
        stdout_limit: Some(1),
        partial_write: Some((0, 1)),
        ..NORMAL
    };
    let pipeline = Case {
        lines: &["🌍", "unread"],
        ..NORMAL
    };
    let pipeline_failure = Case {
        stdout_limit: Some(8),
        partial_write: Some((1, 8)),
        ..pipeline
    };
    let note = Case {
        path: Some("note"),
        lines: &["🌍", "unread"],
        ..NORMAL
    };
    let empty_note = Case {
        lines: &["", "unread"],
        ..note
    };
    let damaged_note = Case {
        lines: note.lines,
        ..damaged
    };
    let swap = Case {
        lines: &["", "備考", "unread"],
        ..NORMAL
    };
    let guards = [
        console,
        Case {
            lines: &["猫", "猫", "unread"],
            ..NORMAL
        },
        Case {
            lines: &["", "", "unread"],
            ..NORMAL
        },
        swap,
        Case {
            stdout_limit: Some(2),
            partial_write: Some((2, 2)),
            ..swap
        },
    ];
    let beat = Case {
        lines: &["ドン", "unread"],
        ..NORMAL
    };
    let equations = [
        beat,
        Case {
            lines: &["ドンドン", "unread"],
            ..NORMAL
        },
        Case {
            lines: &["", "unread"],
            ..NORMAL
        },
        Case {
            stdout_limit: Some(7),
            partial_write: Some((1, 7)),
            ..beat
        },
    ];
    let label = Case {
        lines: &["猫", "unread"],
        ..NORMAL
    };
    let complete = [
        label,
        Case {
            lines: &["", "unread"],
            ..NORMAL
        },
        Case {
            lines: &["a/b", "unread"],
            ..NORMAL
        },
        Case {
            stdout_limit: Some(6),
            partial_write: Some((1, 6)),
            ..label
        },
    ];
    let copy = Case {
        lines: &["a", "猫", "c", "unread"],
        ..NORMAL
    };
    let descent = [
        copy,
        Case {
            lines: &["", "🐢", "", "unread"],
            ..NORMAL
        },
        Case {
            stdout_limit: Some(3),
            partial_write: Some((3, 1)),
            ..copy
        },
        Case {
            stdout_limit: Some(7),
            partial_write: Some((5, 1)),
            ..copy
        },
    ];
    let line_tail = Case {
        lines: &["a🌍猫", "unread"],
        ..NORMAL
    };
    let line_tails = [
        line_tail,
        Case {
            lines: &["", "unread"],
            ..NORMAL
        },
        Case {
            stdout_limit: Some("a🌍猫\n".len() + 2),
            partial_write: Some((2, 2)),
            ..line_tail
        },
    ];
    let file_tail = Case {
        lines: &["🌍a", "unread"],
        ..note
    };
    let captured = Case {
        path: Some("記録"),
        ..file_tail
    };
    let lex = Case {
        lines: &["ab", "z", "🌍", "c", "unread"],
        ..NORMAL
    };
    let resets = [
        lex,
        Case {
            lines: &["a", "", "", "unread"],
            ..NORMAL
        },
        Case {
            lines: &["", "", "unread"],
            ..NORMAL
        },
        Case {
            stdout_limit: Some(b"z\nab\n".len() + 2),
            partial_write: Some((5, 2)),
            ..lex
        },
    ];
    let reload = Case {
        lines: &["猫X", "ab", "unread"],
        ..captured
    };
    let reloads = [
        reload,
        Case {
            lines: &["", "ab", "unread"],
            ..reload
        },
        Case {
            lines: &["🌍", "", "unread"],
            ..reload
        },
        Case {
            lines: &["🌍", "ab", "unread"],
            ..damaged_note
        },
        Case {
            stdout_limit: Some("b/猫X\nb/X\n".len() + 2),
            partial_write: Some((7, 2)),
            ..reload
        },
    ];
    let rotation = Case {
        lines: &["ab", "🌍", "unread"],
        ..NORMAL
    };
    let rotations = [
        rotation,
        Case {
            lines: &["", "z", "unread"],
            ..NORMAL
        },
        Case {
            lines: &["ab", "", "unread"],
            ..NORMAL
        },
        Case {
            stdout_limit: Some(b"ab\n".len() + 2),
            partial_write: Some((3, 2)),
            ..rotation
        },
    ];
    let scan = Case {
        lines: &["猫X", "ab", "z", "unread"],
        ..captured
    };
    let scans = [
        scan,
        Case {
            lines: &["", "ab", "z", "unread"],
            ..scan
        },
        Case {
            lines: &["猫X", "", "z", "unread"],
            ..scan
        },
        Case {
            lines: &["🌍", "ab", "z", "unread"],
            ..damaged_note
        },
        Case {
            stdout_limit: Some("z/猫X\nz/X\n".len() + 3),
            partial_write: Some((8, 3)),
            ..scan
        },
    ];
    let labels = Case {
        lines: &["abc", "xy"],
        ..NORMAL
    };
    let signaled = Case {
        pending: true,
        ..labels
    };
    let commands = Case {
        lines: &["abc", "xy", "a", "b", "c", "-", "-", "unread"],
        ..NORMAL
    };
    let interrupted = Case {
        pending: true,
        ..commands
    };
    let mut count = 0;
    for (sample, cases) in [
        ("resume", &[NORMAL][..]),
        ("handler-callbacks", &[NORMAL]),
        ("handler-round-trip", &[write, damaged]),
        ("handler-nested", &[NORMAL, audit_failure]),
        ("handler-recursive", &[NORMAL, base_failure]),
        ("handler-tree", &[NORMAL]),
        ("handler-mutual", &[preview, save, failure]),
        ("handler-higher", &[NORMAL, base_failure]),
        ("handler-higher-mutual", &[relay, relay_failure]),
        ("handler-multi", &[console, echo_failure]),
        ("handler-generic", &[NORMAL, number_failure]),
        ("handler-contexts", &[NORMAL, context_failure]),
        ("handler-pipeline", &[pipeline, pipeline_failure]),
        ("handler-file-input", &[note, empty_note, damaged_note]),
        ("handler-guards", &guards),
        ("handler-equations", &equations),
        ("handler-complete", &complete),
        ("handler-descent", &descent),
        ("handler-line-tail", &line_tails),
        ("handler-file-tail", &[file_tail, empty_note, damaged_note]),
        ("handler-indirect-tail", &line_tails),
        (
            "handler-closure-tail",
            &[captured, empty_note, damaged_note],
        ),
        ("handler-lex", &resets),
        ("handler-lex-closure", &reloads),
        ("handler-sct", &rotations),
        ("handler-sct-closure", &scans),
        ("handler-antichain", &[labels, signaled]),
        ("handler-symbolic", &[commands, interrupted]),
        ("handler-correlated", &[commands, interrupted]),
        ("handler-reordered", &[commands, interrupted]),
    ] {
        let src = format!("examples/{sample}.risp");
        let program = prepare(&fs::read_to_string(&src).unwrap()).unwrap();
        let rust = emit_module(&program).unwrap();
        fs::write(&module, &rust).unwrap();
        for (index, &case) in cases.iter().enumerate() {
            let (trace, snapshot) = interpreter::observe(&program, sample, case);
            let mut lean = Command::new(".lake/build/bin/handlerCheck");
            lean.arg("trace")
                .arg(&src)
                .arg(&module)
                .arg("main")
                .arg("--state");
            if let Some(dest) = case.path {
                lean.args(["--arg", dest]);
            }
            if case.pending {
                lean.arg("--signal");
            }
            if !case.lines.is_empty() {
                lean.arg("--input")
                    .arg(format!("{}\n", case.lines.join("\n")));
            }
            if let Some((request, bytes)) = case.partial_write {
                lean.arg("--partial-write")
                    .arg(request.to_string())
                    .arg(bytes.to_string());
            }
            assert_eq!(run(&mut lean), trace, "Lean: {sample} {case:?}");
            if index == 0 {
                compile(&program, &rust, &driver, &bin);
            }
            let mut native = Command::new(&bin);
            native.arg(case.path.unwrap_or_default());
            native.arg(case.stdout_limit.map(|n| n.to_string()).unwrap_or_default());
            native.arg(case.pending.to_string());
            native.args(case.lines);
            assert_eq!(run(&mut native), snapshot, "native: {sample} {case:?}");
            count += 1;
        }
    }
    println!("Verified {count} handler traces across Lean, the interpreter and native Rust.");
}
