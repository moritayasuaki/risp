use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Project(PathBuf);
impl Project {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!(
            "risp-script-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
    fn file(&self, name: &str, source: &str) -> PathBuf {
        let p = self.0.join(name);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, source).unwrap();
        p
    }
    fn cli(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_risp"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }
    fn native(&self, path: &str) -> PathBuf {
        let rust = success(self.cli(&["emit-script", path]));
        let rs = self.file("generated.rs", &rust);
        let exe = self
            .0
            .join(format!("script{}", std::env::consts::EXE_SUFFIX));
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        success(
            Command::new(rustc)
                .args([
                    OsStr::new("--edition=2021"),
                    rs.as_os_str(),
                    OsStr::new("-o"),
                    exe.as_os_str(),
                ])
                .output()
                .unwrap(),
        );
        exe
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
fn native(exe: &Path, cwd: &Path, args: &[&str]) -> Output {
    Command::new(exe)
        .current_dir(cwd)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn word_main_sets_status_after_effects_in_both_engines() {
    let p = Project::new();
    let body = r#"(begin (let ok Bool (string-equal arg "ok"))
                        (write-file "saved" arg)
                        (if ok 256 4294967295))"#;
    for (path, params, body) in [
        ("fixed.risp", "((arg String))", body.to_owned()),
        (
            "list.risp",
            "((args (List String)))",
            format!(r#"(begin (let arg String (list-get-or args 0 "ok")) {body})"#),
        ),
    ] {
        p.file(path, &format!("(def main () {params} U32 {body})"));
        let exe = p.native(path);
        for (arg, status) in [("ok", 0), ("failed", 255)] {
            for compiled in [false, true] {
                let o = if compiled {
                    native(&exe, &p.0, &[arg])
                } else {
                    p.cli(&["run", path, "--", arg])
                };
                assert_eq!(o.status.code(), Some(status));
                assert!(o.stdout.is_empty() && o.stderr.is_empty());
                assert_eq!(fs::read_to_string(p.0.join("saved")).unwrap(), arg);
                fs::remove_file(p.0.join("saved")).unwrap();
            }
        }
    }
    let named = p.cli(&["run", "fixed.risp", "main", r#"(string "failed")"#]);
    assert_eq!(success(named), "(word 4294967295)\n");
}

#[test]
fn fixed_and_list_entry_take_fresh_raw_args_in_both_engines() {
    let p = Project::new();
    p.file(
        "fixed.risp",
        "#!/usr/bin/env risp\n(def main () ((s String)) Unit (print s))",
    );
    let exe = p.native("fixed.risp");
    for s in ["", "quoted \"text\" 🦀", "--trap-int", "(string \"raw\")"] {
        let interpreted = p.cli(&["fixed.risp", s]);
        let compiled = native(&exe, &p.0, &[s]);
        assert_eq!(success(interpreted), format!("{s}\n"));
        assert_eq!(success(compiled), format!("{s}\n"));
    }
    let interpreted = p.cli(&["run", "fixed.risp", "--"]);
    let compiled = native(&exe, &p.0, &[]);
    assert!(!interpreted.status.success() && !compiled.status.success());
    assert_eq!(interpreted.stderr, compiled.stderr);
    p.file(
        "list.risp",
        "(def main () ((argv (List String))) Unit (for-each s argv (print s)))",
    );
    let exe = p.native("list.risp");
    for words in [vec![], vec!["two words", "", "--flag"]] {
        let expected = words.iter().map(|w| format!("{w}\n")).collect::<String>();
        let mut args = vec!["run", "list.risp", "--"];
        args.extend(&words);
        assert_eq!(success(p.cli(&args)), expected);
        assert_eq!(success(native(&exe, &p.0, &words)), expected);
    }
}

#[test]
fn imports_resolve_from_each_file_and_keep_private_helpers_separate() {
    let p = Project::new();
    p.file(
        "pkg/base.risp",
        "(export relay)\n(def relay () ((s String)) Unit (print s))",
    );
    p.file(
        "pkg/a.risp",
        r#"(import "base.risp" relay)
        (export go)
        (def helper () () Unit (relay "A"))
        (def go () () Unit (invoke (fn-val helper)))"#,
    );
    p.file(
        "pkg/b.risp",
        r#"(import "./base.risp")
        (export go)
        (def helper () () Unit (relay "B"))
        (def go () () Unit (helper))"#,
    );
    p.file(
        "scripts/main.risp",
        r#"(import "../pkg/a.risp" (go as a))
        (import "../pkg/b.risp" (go as b))
        (def helper () () Unit (print "root"))
        (def main () () Unit (begin (drop (a)) (drop (b)) (helper)))"#,
    );
    assert_eq!(
        success(p.cli(&["check", "scripts/main.risp"])),
        "Ready (helper main)\n"
    );
    assert_eq!(
        success(p.cli(&["effects", "scripts/main.risp", "main"])),
        "(print)\n"
    );
    assert_eq!(success(p.cli(&["scripts/main.risp"])), "A\nB\nroot\n");
    let exe = p.native("scripts/main.risp");
    assert_eq!(success(native(&exe, &p.0, &[])), "A\nB\nroot\n");
    let residual = success(p.cli(&["residual", "scripts/main.risp"]));
    assert_eq!(residual.matches("_relay ()").count(), 1);
    assert!(p.cli(&["run", "scripts/main.risp", "relay"]).status.code() != Some(0));
}

#[test]
fn missing_ambiguous_and_cyclic_imports_report_the_source_file() {
    let p = Project::new();
    p.file(
        "one.risp",
        "(export public) (def public () () Unit (unit)) (def private () () Unit (unit))",
    );
    p.file("two.risp", "(def public () () Unit (unit))");
    for (imports, reason) in [
        ("(import \"absent.risp\")", "absent.risp"),
        ("(import \"one.risp\" private)", "does not export private"),
        (
            "(import \"one.risp\") (import \"two.risp\")",
            "ambiguous import public",
        ),
        ("(import \"main.risp\")", "import cycle"),
        (
            "(import \"one.risp\" (public as if))",
            "nonreserved binding",
        ),
    ] {
        p.file(
            "main.risp",
            &format!("{imports}\n(def main () () Unit (unit))"),
        );
        let res = p.cli(&["check", "main.risp"]);
        assert!(!res.status.success());
        let e = String::from_utf8(res.stderr).unwrap();
        assert!(e.contains(reason) && e.contains("main.risp"), "{e}");
    }
    p.file("one.risp", "(def dependent () () Unit (unimported-root))");
    p.file(
        "main.risp",
        r#"(import "one.risp") (def unimported-root () () Unit (unit))"#,
    );
    let res = p.cli(&["check", "main.risp"]);
    assert!(!res.status.success());
    let err = String::from_utf8(res.stderr).unwrap();
    assert!(
        err.contains("outside this module") && err.contains("one.risp"),
        "{err}"
    );
}

#[test]
fn csv_to_json_uses_the_same_files_and_recoverable_errors_in_both_engines() {
    let p = Project::new();
    p.file(
        "convert.risp",
        include_str!("../../examples/csv-to-json.risp"),
    );
    let exe = p.native("convert.risp");
    assert_eq!(
        success(p.cli(&["effects", "convert.risp", "main"])),
        "(eprint read-file write-file)\n"
    );
    p.file("in.csv", "α,\"quoted, field\"\r\n\"two\nlines\",\"\"\r\n");
    for compiled in [false, true] {
        let run = |input: &str| {
            if compiled {
                native(&exe, &p.0, &[input, "out.json"])
            } else {
                p.cli(&["convert.risp", input, "out.json"])
            }
        };
        let ok = run("in.csv");
        assert!(ok.stderr.is_empty());
        assert_eq!(success(ok), "");
        let expected = r#"[["α","quoted, field"],["two\nlines",""]]"#;
        assert_eq!(fs::read_to_string(p.0.join("out.json")).unwrap(), expected);
        p.file("bad.csv", "\"missing close quote");
        for (input, diagnostic) in [("bad.csv", "CSV at byte"), ("missing.csv", "")] {
            let bad = run(input);
            assert_eq!(bad.status.code(), Some(1));
            assert!(bad.stdout.is_empty());
            let message = String::from_utf8(bad.stderr).unwrap();
            assert!(
                !message.trim().is_empty() && message.contains(diagnostic),
                "{message}"
            );
            assert_eq!(fs::read_to_string(p.0.join("out.json")).unwrap(), expected);
        }
        fs::remove_file(p.0.join("out.json")).unwrap();
    }
}

#[test]
fn portable_json_collections_work_as_generic_arguments() {
    let p = Project::new();
    p.file("identity.risp", "(def identity ((T)) ((x T)) T x)");
    let ty = "(List Json)";
    let value = r#"(list (json "{\"x\":1}"))"#;
    let args = ["identity.risp", "identity", "--type", ty, value];
    let interpreted = success(p.cli(&[&["run"][..], &args].concat()));
    assert_eq!(interpreted, format!("{value}\n"));
    let source = success(p.cli(&[&["emit"][..], &args].concat()));
    let rs = p.file("generic.rs", &source);
    let bin = p.0.join("generic");
    success(
        Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .arg("--edition=2024")
            .arg(rs)
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap(),
    );
    assert_eq!(success(native(&bin, &p.0, &[])), interpreted);
}

#[test]
fn recursive_log_filter_handles_large_files_in_both_engines() {
    let p = Project::new();
    p.file(
        "filter.risp",
        include_str!("../../examples/log-filter.risp"),
    );
    let exe = p.native("filter.risp");
    let logs = p.file("input.log", &("ok\n".repeat(50_000) + "ERROR 🌍"));
    let mut interpreted = Command::new(env!("CARGO_BIN_EXE_risp"));
    interpreted.arg("filter.risp");
    for mut cmd in [interpreted, Command::new(exe)] {
        let out = cmd
            .current_dir(&p.0)
            .stdin(fs::File::open(&logs).unwrap())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(out.stdout, "ERROR 🌍\n".as_bytes());
        assert_eq!(out.stderr, b"1\n");
    }
}

#[test]
fn json_reads_and_csv_writes_preserve_exact_data() {
    let p = Project::new();
    p.file(
        "project.risp",
        r#"
(import "std/json" json-read-file)
(import "std/csv" csv-write-file)
(def main () ((src String) (dst String)) U32
  (begin (let r (Pair Bool (Pair Json String)) (json-read-file src))
         (if (field r 0)
             (begin (let obj Json (field (field r 1) 0))
                    (let name (Pair Bool Json) (json-get obj "name"))
                    (let n (Pair Bool Json) (json-get obj "count"))
                    (let text (Pair Bool String) (json-as-string (field name 1)))
                    (let decimal (Pair Bool String) (json-as-number (field n 1)))
                    (let rows (List (List String))
                        (list (List String) (list String (field text 1) (field decimal 1))))
                    (let wrote (Pair Bool (Pair Unit String)) (csv-write-file dst rows))
                    (if (field wrote 0) 0 2))
             (begin (eprint (field (field r 1) 1)) 1))))
"#,
    );
    let bin = p.native("project.risp");
    p.file(
        "input.json",
        r#"{"name":"雪,\"🌍\"","count":1.234567890123456789e+444}"#,
    );
    p.file("bad.json", "{\"incomplete\":");
    for compiled in [false, true] {
        let run = |src: &str| {
            if compiled {
                native(&bin, &p.0, &[src, "projected.csv"])
            } else {
                p.cli(&["project.risp", src, "projected.csv"])
            }
        };
        assert_eq!(success(run("input.json")), "");
        let expected = "\"雪,\"\"🌍\"\"\",1.234567890123456789e+444\r\n";
        assert_eq!(
            fs::read_to_string(p.0.join("projected.csv")).unwrap(),
            expected
        );
        let failed = run("bad.json");
        assert_eq!(failed.status.code(), Some(1));
        assert!(String::from_utf8(failed.stderr)
            .unwrap()
            .contains("JSON at byte"));
        assert_eq!(
            fs::read_to_string(p.0.join("projected.csv")).unwrap(),
            expected
        );
    }
}

#[test]
fn backup_script_preserves_relative_paths_and_binary_contents() {
    let p = Project::new();
    p.file(
        "backup.risp",
        include_str!("../../examples/backup-files.risp"),
    );
    p.file("logs/a/app.log", "first log");
    let binary = p.file("logs/b/app.log", "");
    fs::write(binary, [0, 255, 13, 10]).unwrap();
    p.file("logs/ignore.tmp", "");
    let exe = p.native("backup.risp");
    assert_eq!(
        success(p.cli(&["effects", "backup.risp", "main"])),
        "(copy-file make-dir glob)\n"
    );
    for (compiled, target) in [(false, "backup1"), (true, "backup2")] {
        let args = ["logs/**/*.log", target];
        let out = if compiled {
            native(&exe, &p.0, &args)
        } else {
            p.cli(&["backup.risp", args[0], args[1]])
        };
        assert!(
            out.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(success(out), "");
        let root = p.0.join(target).join("logs");
        assert_eq!(fs::read(root.join("a/app.log")).unwrap(), b"first log");
        assert_eq!(fs::read(root.join("b/app.log")).unwrap(), [0, 255, 13, 10]);
        assert!(!root.join("ignore.tmp").exists());
    }
}

#[test]
fn date_library_and_numeric_values_in_scripts() {
    let p = Project::new();
    p.file(
        "calendar.risp",
        r#"
      (import "std/date" date-is-weekend date-first-of-month date-start-of-week)
      (def main () ((text String)) U32
        (begin (let parsed (Pair Bool Date) (date-parse text))
               (let d Date (field parsed 1))
               (if (field parsed 0)
                   (begin (print (date-format (date-first-of-month d)))
                          (print (date-format (date-start-of-week d)))
                          (print (format-i64 (date-weekday d)))
                          (print (format-f64 (f64-div -12.5 +2.5)))
                          (if (date-is-weekend d) 6 0))
                   (begin (eprint "invalid date") 1))))"#,
    );
    let bin = p.native("calendar.risp");
    for compiled in [false, true] {
        let run = |date: &str| {
            if compiled {
                native(&bin, &p.0, &[date])
            } else {
                p.cli(&["calendar.risp", date])
            }
        };
        let weekend = run("2024-03-02");
        assert_eq!(weekend.status.code(), Some(6));
        assert_eq!(weekend.stdout, b"2024-03-01\n2024-02-26\n6\n-5\n");
        let epoch = run("0001-01-01");
        assert_eq!(epoch.status.code(), Some(0));
        assert_eq!(epoch.stdout, b"0001-01-01\n0001-01-01\n1\n-5\n");
        let invalid = run("1900-02-29");
        assert_eq!(invalid.status.code(), Some(1));
        assert_eq!(invalid.stderr, b"invalid date\n");
    }
}

#[test]
fn numeric_portable_values_round_trip_through_cli() {
    let p = Project::new();
    p.file("id.risp", "(def id ((T Copy)) ((x T)) T x)");
    for (ty, value) in [
        ("I64", "(i64 +9223372036854775807)"),
        ("I64", "(i64 -9223372036854775808)"),
        ("F64", "(f64 \"-0\")"),
        ("F64", "(f64 \"inf\")"),
        ("F64", "(f64 \"NaN\")"),
        ("Date", "(date \"0004-02-29\")"),
    ] {
        assert_eq!(
            success(p.cli(&["run", "id.risp", "id", "--type", ty, value])),
            format!("{value}\n")
        );
    }
    for (ty, input, output) in [
        (
            "I64",
            "(i64 9223372036854775807)",
            "(i64 +9223372036854775807)",
        ),
        ("F64", "(f64 -inf)", "(f64 \"-inf\")"),
    ] {
        assert_eq!(
            success(p.cli(&["run", "id.risp", "id", "--type", ty, input])),
            format!("{output}\n")
        );
    }
    for (ty, value) in [
        ("Date", "(date \"1900-02-29\")"),
        ("U32", "(word +2)"),
        ("I64", "(i64 +9223372036854775808)"),
        ("F64", "(f64 \"mist\")"),
    ] {
        assert!(!p
            .cli(&["run", "id.risp", "id", "--type", ty, value])
            .status
            .success());
    }
}

#[test]
fn streaming_example_emits_records_across_file_buffers() {
    let p = Project::new();
    p.file(
        "stream.risp",
        include_str!("../../examples/stream-json.risp"),
    );
    let exe = p.native("stream.risp");
    // A scalar spans several buffers and thousands of records share one line.
    let long = format!("\"{}\"", "雪".repeat(9000));
    let records: Vec<_> = std::iter::once(long.as_str())
        .chain(std::iter::repeat_n("42", 8192))
        .collect();
    p.file("array.json", &format!("[{}]", records.join(",")));
    let expected = format!("{}\n", records.join("\n"));
    assert_eq!(success(p.cli(&["stream.risp", "array.json"])), expected);
    assert_eq!(success(native(&exe, &p.0, &["array.json"])), expected);
}

#[test]
fn tasks_runs_only_the_current_projects_script_and_forwards_arguments() {
    let project = Project::new();
    let missing = project.cli(&["tasks", "build"]);
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("no tasks.risp"));
    project.file(
        "tasks.risp",
        r#"(def main () ((args (List String))) U32
             (begin (print (string-join args "|")) 7))"#,
    );
    let run = project.cli(&["tasks", "--dry-run", "two words", "x&y"]);
    assert_eq!(run.status.code(), Some(7));
    assert_eq!(run.stdout, b"--dry-run|two words|x&y\n");
    let nested = project.file("subproject/empty", "");
    let from_child = Command::new(env!("CARGO_BIN_EXE_risp"))
        .arg("tasks")
        .current_dir(nested.parent().unwrap())
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&from_child.stderr).contains("no tasks.risp"));
}

#[test]
fn effects_cross_import_aliases_and_distinct_families_remain_separate() {
    let p = Project::new();
    p.file(
        "producer.risp",
        r#"(export Log send)
        (effect Log (log (String) Unit))
        (def send () () Unit (perform Log.log "module"))"#,
    );
    p.file(
        "script.risp",
        r#"
        (import "producer.risp" (Log as Remote) send)
        (effect Log (log (String) Unit))
        (def main () () Unit
          (handle (begin (drop (send)) (perform Log.log "here"))
            (Remote.log (s k) (begin (print s) (resume k (unit))))
            (Log.log (s k) (begin (print (string-concat "local " s)) (resume k (unit))))))"#,
    );
    let expected = "module\nlocal here\n";
    assert_eq!(success(p.cli(&["script.risp"])), expected);
    assert_eq!(
        success(native(&p.native("script.risp"), &p.0, &[])),
        expected
    );
    p.file(
        "missing.risp",
        r#"
        (import "producer.risp" send)
        (def main () () Unit (handle (send) (Log.log (s k) (resume k (unit)))))"#,
    );
    assert!(!p.cli(&["check", "missing.risp"]).status.success());
}
