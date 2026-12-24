use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/contracts.rs"]
mod contracts;

struct Workspace(PathBuf);

impl Workspace {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "risp-restricted-cli-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn cli(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_risp"))
            .args(args)
            .current_dir(&self.0)
            .output()
            .unwrap()
    }

    fn build(&self) {
        let built = self.cli(&["build-restricted", "script.risp", "-o", "app"]);
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
    }

    fn run(&self, native: bool, args: &[&str]) -> Output {
        let mut command = if native {
            Command::new(self.0.join("app"))
        } else {
            let mut command = Command::new(env!("CARGO_BIN_EXE_risp"));
            command.args(["restricted", "script.risp"]);
            command
        };
        command.current_dir(&self.0).args(args).output().unwrap()
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn denial(output: &Output, code: i32, operation: &str) -> String {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    let stdout = String::from_utf8(output.stdout.clone()).unwrap();
    risp_kernel::formats::parse(&stdout).unwrap();
    assert!(
        stdout.contains(r#""code":"risp.permission.denied""#),
        "{stdout}"
    );
    assert!(stdout.contains(operation), "{stdout}");
    stdout
}

#[cfg(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
))]
#[test]
fn csv_quotes_and_a_one_line_destination_edit_in_both_engines() {
    let work = Workspace::new();
    let script = work.0.join("script.risp");
    let csv = include_str!("../../examples/csv-to-json.risp");
    fs::write(&script, csv).unwrap();
    fs::write(work.0.join("input.csv"), "\"A,B\",雪\n").unwrap();
    let report = work.0.join("report.json");
    let sibling = work.0.join("sibling.json");
    fs::write(&sibling, b"protected\0bytes").unwrap();
    let args = [
        "--json",
        "--stderr",
        "--read",
        "input.csv",
        "--write",
        "report.json",
        "--",
        "input.csv",
        "report.json",
    ];
    work.build();
    for native in [false, true] {
        fs::write(&report, "before").unwrap();
        let output = work.run(native, &args);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stdout.is_empty() && output.stderr.is_empty());
        assert_eq!(fs::read_to_string(&report).unwrap(), r#"[["A,B","雪"]]"#);
    }
    let edited = csv.replace(
        "json-write-file destination",
        r#"json-write-file "sibling.json""#,
    );
    assert_ne!(edited, csv);
    fs::write(&script, edited).unwrap();
    work.build();
    let mut records = Vec::new();
    for native in [false, true] {
        if native {
            fs::remove_file(&script).unwrap();
        }
        fs::write(&report, "unchanged").unwrap();
        let output = work.run(native, &args);
        let record = denial(&output, 1, "write-file");
        assert!(
            record.contains(r#""file":"std/json","line":8,"column":3"#),
            "{record}"
        );
        assert_eq!(fs::read(&sibling).unwrap(), b"protected\0bytes");
        assert_eq!(fs::read(&report).unwrap(), b"unchanged");
        records.push((record, output.stderr));
    }
    assert_eq!(records[0], records[1]);
}

#[cfg(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
))]
#[test]
fn proved_writer_obeys_host_replies_at_each_stage() {
    let work = Workspace::new();
    let source = include_str!("../../examples/factory-io.risp");
    let contract = contracts::emit("writer-factory");
    let entry = "(def main () ((path String) (text String)) Unit (invoke (writer path) text))";
    fs::write(
        work.0.join("script.risp"),
        format!("{source}\n{contract}\n{entry}"),
    )
    .unwrap();
    work.build();
    let path = "report.txt";
    let text = "line one\n雪";
    let file = work.0.join(path);
    for native in [false, true] {
        fs::write(&file, "before").unwrap();
        let log_denied = work.run(native, &["--json", "--write", path, "--", path, text]);
        denial(&log_denied, 1, "eprint");
        assert!(log_denied.stderr.is_empty());
        assert_eq!(fs::read(&file).unwrap(), b"before");

        let write_denied = work.run(native, &["--json", "--stderr", "--", path, text]);
        denial(&write_denied, 1, "write-file");
        assert_eq!(write_denied.stderr, b"opening\n");
        assert_eq!(fs::read(&file).unwrap(), b"before");

        let granted = work.run(native, &["--stderr", "--write", path, "--", path, text]);
        assert!(granted.status.success(), "{granted:?}");
        assert!(granted.stdout.is_empty());
        assert_eq!(granted.stderr, b"opening\n");
        assert_eq!(fs::read(&file).unwrap(), text.as_bytes());
    }
}

#[test]
fn recovered_errors_and_guest_stderr_obey_grants_with_baked_source_locations() {
    let work = Workspace::new();
    let file = work.0.join("script.risp");
    fs::write(
        &file,
        r#"(def writer () ((path String)) (Fn (String) Bool)
  (lambda ((text String)) Bool
    (begin (let checked (try-write-file path text)) (field checked 0))))
(def main () ((mode String)) (Result U32)
  (if (string-equal mode "recover")
    (ok (if (invoke (writer "forbidden") "private payload") 0 7))
    (if (string-equal mode "eprint")
      (begin (eprint "private payload") (ok 0))
      (err U32 "private payload"))))"#,
    )
    .unwrap();
    work.build();
    let mut observed = Vec::new();
    for native in [false, true] {
        if native {
            fs::remove_file(&file).unwrap();
        }
        let got = work.run(native, &["--json", "--", "recover"]);
        let recover = denial(&got, 7, "write-file");
        assert!(recover.contains(r#""line":3,"column":25"#), "{recover}");
        assert!(got.stderr.is_empty());
        let got = work.run(native, &["--json", "--", "eprint"]);
        let print = denial(&got, 1, "eprint");
        assert!(!print.contains("private payload"));
        assert!(got.stderr.is_empty());
        let got = work.run(native, &["--", "error"]);
        assert_eq!(got.status.code(), Some(1));
        assert!(got.stdout.is_empty());
        assert_eq!(got.stderr, b"script returned an error\n");
        observed.push((recover, print));
    }
    assert_eq!(observed[0], observed[1]);
    assert!(!work.0.join("forbidden").exists());
}

#[test]
fn restricted_loading_refuses_an_import_before_opening_it() {
    let work = Workspace::new();
    fs::write(
        work.0.join("script.risp"),
        "(import \"outside.risp\")\n(def main () () Unit (unit))",
    )
    .unwrap();
    for command in ["restricted", "build-restricted"] {
        let output = work.cli(&[command, "script.risp"]);
        assert_eq!(output.status.code(), Some(1));
        assert!(String::from_utf8(output.stderr)
            .unwrap()
            .contains("may import only embedded"));
    }
}

#[cfg(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
))]
#[test]
fn reconstructing_a_reviewed_plan_cannot_replenish_a_host_write_grant() {
    let work = Workspace::new();
    let (plan, _) = include_str!("../../examples/reviewed-write.risp")
        .split_once("(def main")
        .unwrap();
    let two_plans = r#"(def main () () (Result Unit)
  (begin
    (let-ok first (prepare-write "input" "report"))
    (let-ok applied (commit-write first))
    (let-ok fresh (prepare-write "input" "report"))
    (commit-write (pair (field fresh 0) (string-concat (field fresh 1) "!")))))"#;
    fs::write(work.0.join("script.risp"), format!("{plan}{two_plans}")).unwrap();
    fs::write(work.0.join("input"), "approved").unwrap();
    work.build();
    for native in [false, true] {
        let report = work.0.join("report");
        fs::write(&report, "before").unwrap();
        let conflict = work.run(
            native,
            &["--write", "report", "--write-once", "report", "--"],
        );
        assert_eq!(conflict.status.code(), Some(1));
        assert!(String::from_utf8(conflict.stderr)
            .unwrap()
            .contains("conflicting --write and --write-once"));
        assert_eq!(fs::read_to_string(&report).unwrap(), "before");
        let ran = work.run(
            native,
            &[
                "--json",
                "--read",
                "input",
                "--write-once",
                "report",
                "--write-once",
                "report",
                "--",
            ],
        );
        denial(&ran, 1, "write-file");
        assert_eq!(fs::read_to_string(&report).unwrap(), "approved");
        let reusable = work.run(native, &["--read", "input", "--write", "report", "--"]);
        assert!(reusable.status.success(), "{reusable:?}");
        assert_eq!(fs::read_to_string(&report).unwrap(), "approved!");
    }
}

#[cfg(any(
    target_os = "macos",
    all(
        target_os = "linux",
        any(target_arch = "x86", target_arch = "x86_64", target_arch = "aarch64")
    )
))]
#[test]
fn file_grants_still_apply_inside_custom_handlers() {
    for source in [
        r#"(effect Log (log (String) Unit))
(def main () ((path String)) Unit
  (handle (perform Log.log "saved")
    (Log.log (message k)
      (begin (write-file path message) (resume k (unit))))))"#,
        r#"(effect Save (later ((Fn (String) Unit)) Unit))
(def main () ((path String)) Unit
  (handle (perform Save.later (lambda ((text String)) Unit (write-file path text)))
    (Save.later (save k)
      (begin (resume k (unit)) (invoke save "saved")))))"#,
    ] {
        check_handler_grants(source);
    }
}

fn check_handler_grants(source: &str) {
    let work = Workspace::new();
    fs::write(work.0.join("script.risp"), source).unwrap();
    work.build();
    let file = work.0.join("result");
    let mut reports = vec![];
    for native in [false, true] {
        fs::write(&file, "untouched").unwrap();
        let denied = work.run(native, &["--json", "--", "result"]);
        reports.push(denial(&denied, 1, "write-file"));
        assert_eq!(fs::read_to_string(&file).unwrap(), "untouched");
        assert!(work
            .run(native, &["--write-once", "result", "--", "result"])
            .status
            .success());
        assert_eq!(fs::read_to_string(&file).unwrap(), "saved");
    }
    assert_eq!(reports[0], reports[1]);
}
