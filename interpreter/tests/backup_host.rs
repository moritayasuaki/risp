use risp_interpreter::{modules, HostIo, Value};
use std::{env, fs, path::Path, process::Command};

include!("support/backup_host.rs");

#[test]
fn real_backup_with_fixed_replies_agrees_on_selection_writes_and_failures() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/backup.risp");
    let ready = modules::load_file(&source).unwrap().prepare().unwrap();
    assert_eq!(
        ready.effect_scheme("main").unwrap().to_string(),
        "(print make-dir glob file-info unix-time path-within replace-copy)"
    );
    let mut rust = ready.emit_script().unwrap();
    // Replace only the process-device construction. The deployed argv wrapper,
    // main, imported CLI implementation and linked backup policy run unchanged.
    let host_setup = include_str!("../../compiler/src/process.in");
    assert_eq!(rust.matches(host_setup).count(), 1);
    rust = rust.replacen(host_setup,
        "let mut process_host = BackupHost::new(&std::env::var(\"RISP_BACKUP_SCENARIO\").unwrap());\nlet host = &mut process_host;\n",
        1);
    rust.push_str(include_str!("support/backup_host.rs"));
    rust.push_str("impl BackupHost { fn allow_stdin_read_ahead(&mut self) {} }\n");
    rust.push_str("impl Drop for BackupHost { fn drop(&mut self) { println!(\"{self:?}\"); } }\n");
    let dir = env::temp_dir().join(format!("risp-backup-host-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let src = dir.join("script.rs");
    fs::write(&src, rust).unwrap();
    let bin = dir.join(format!("backup{}", env::consts::EXE_SUFFIX));
    let build = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .args(["--edition=2024", "-Awarnings"])
        .arg(&src)
        .arg("-o")
        .arg(&bin)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );

    for scenario in ["preview", "copy", "read-error", "write-error"] {
        let mut host = BackupHost::new(scenario);
        let before = host.entries.clone();
        let mut args = vec!["--output", "out", "--since", "24h", "**/*.log"];
        if scenario == "preview" {
            args.insert(0, "--dry-run");
        }
        let values = ready
            .script_arguments(args.iter().map(|s| s.to_string()).collect())
            .unwrap();
        let result = ready.invoke_with_host("main", &[], values, None, &mut host);
        let diagnostic = match result {
            Ok(Value::Success(value)) if *value == Value::Unit => String::new(),
            Ok(Value::Failure(message)) => message,
            Err(error) => error.to_string(),
            result => panic!("unexpected main result {result:?}"),
        };
        let all_writes = [
            "mkdir out",
            "replace b-edge.log out/b-edge.log",
            "mkdir out/nested",
            "replace nested/new.log out/nested/new.log",
        ];
        match scenario {
            "preview" => {
                assert!(diagnostic.is_empty());
                assert_eq!(host.printed, ["b-edge.log", "nested/new.log"]);
                assert!(host.mutations.is_empty());
                assert_eq!(host.entries, before);
            }
            "copy" => {
                assert!(diagnostic.is_empty());
                assert_eq!(host.printed, ["b-edge.log", "nested/new.log"]);
                assert_eq!(host.mutations, all_writes);
                assert_eq!(host.entries["out/b-edge.log"].2, [0xff, 0]);
                assert_eq!(host.entries["out/nested/new.log"].2, [0, 0x80, 0xfe]);
                assert_eq!(host.entries["out/ignored.log"].2, [0x42]);
            }
            "read-error" => {
                assert_eq!(diagnostic, "metadata unavailable");
                assert!(host.mutations.is_empty() && host.printed.is_empty());
                assert_eq!(host.entries, before);
            }
            "write-error" => {
                assert!(diagnostic.ends_with("replace-copy: destination full"));
                assert_eq!(host.printed, ["b-edge.log"]);
                assert_eq!(host.mutations, all_writes);
                assert_eq!(host.entries["out/b-edge.log"].2, [0xff, 0]);
                assert!(!host.entries.contains_key("out/nested/new.log"));
            }
            _ => unreachable!(),
        }
        assert_eq!(host.events.iter().filter(|e| *e == "clock").count(), 1);
        let native = Command::new(&bin)
            .args(args)
            .env("RISP_BACKUP_SCENARIO", scenario)
            .output()
            .unwrap();
        assert_eq!(
            native.status.code(),
            Some(i32::from(!diagnostic.is_empty()))
        );
        assert_eq!(
            String::from_utf8(native.stderr).unwrap().trim_end(),
            diagnostic
        );
        // Exact order of every request, stdout line, attempted mutation and every final file.
        assert_eq!(
            String::from_utf8(native.stdout).unwrap().trim_end(),
            format!("{host:?}")
        );
    }
    fs::remove_dir_all(dir).unwrap();
}
