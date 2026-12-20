use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/contracts.rs"]
mod contracts;

struct Workspace(PathBuf);
impl Workspace {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "risp-tooling-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn package(&self, at: &str, name: &str, src: &str) -> PathBuf {
        let dir = self.0.join(at);
        fs::create_dir_all(&dir).unwrap();
        success(cli(&dir, &["pkg", "init", name]));
        fs::write(dir.join("src/lib.risp"), src).unwrap();
        dir
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn cli(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_risp"))
        .current_dir(cwd)
        .args(args)
        .output()
        .unwrap()
}
fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
fn rejects(output: Output, part: &str) {
    assert!(
        !output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    let msg = String::from_utf8_lossy(&output.stderr);
    assert!(msg.contains(part), "expected {part:?} in {msg}");
}
#[test]
fn prove_reports_independent_goals_and_the_contract_location() {
    let ws = Workspace::new();
    let program = "(def twice-plus-one () ((x U32)) U32 (add (add x x) 1))";
    let contract = contracts::emit("word-contract");
    fs::write(ws.0.join("program.risp"), program).unwrap();
    fs::write(ws.0.join("contract.lf"), contract).unwrap();
    let args = ["prove", "--json", "program.risp", "contract.lf"];
    assert_eq!(success(cli(&ws.0, &args)).trim(),
               r#"{"version":1,"ok":true,"theorems":["output-is-twice-input-plus-one"]}"#);
    fs::write(ws.0.join("program.risp"), program.replace("x x", "x 0")).unwrap();
    let denied = cli(&ws.0, &args);
    assert!(!denied.status.success());
    let report = String::from_utf8(denied.stdout).unwrap();
    assert!(report.contains("contract.lf") && report.contains("WordAffine"));
    assert!(denied.stderr.is_empty());
}

#[test]
fn writer_factory_contract_checks_the_destination_even_with_identical_effect_rows() {
    let ws = Workspace::new();
    let source = include_str!("../../examples/factory-io.risp");
    let contract = contracts::emit("writer-factory");
    let program = ws.0.join("factory.risp");
    fs::write(&program, source).unwrap();
    fs::write(ws.0.join("contract.lf"), contract).unwrap();

    let prove = ["prove", "--json", "factory.risp", "contract.lf"];
    let accepted = cli(&ws.0, &prove);
    assert!(
        accepted.stderr.is_empty(),
        "checking the contract logged to stderr"
    );
    assert_eq!(
        success(accepted).trim(),
        r#"{"version":1,"ok":true,"theorems":["writer-logs-then-writes"]}"#
    );

    let swapped = source.replace("(write-file path text)", "(write-file text path)");
    assert_ne!(swapped, source);
    fs::write(&program, swapped).unwrap();
    for (stage, expected) in [("0", "(eprint)"), ("1", "(write-file)")] {
        let row = cli(&ws.0, &["effects", "factory.risp", "writer", "--stage", stage]);
        assert_eq!(success(row).trim(), expected);
    }
    let rejected = cli(&ws.0, &prove);
    assert_eq!(rejected.status.code(), Some(1));
    assert!(rejected.stderr.is_empty());
    let report = String::from_utf8(rejected.stdout).unwrap();
    assert!(report.contains(r#""code":"risp.static""#), "{report}");
    assert!(report.contains("returned lambda"), "{report}");
    assert!(report.contains("contract.lf"), "{report}");
}

fn repl(dir: &Path, input: &str) -> Output {
    let mut proc = Command::new(env!("CARGO_BIN_EXE_risp"))
        .arg("repl")
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    proc.stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    proc.wait_with_output().unwrap()
}

#[test]
fn portable_transitive_package_runs_from_lock_and_compiles_standalone() {
    let work = Workspace::new();
    let leaf = work.package(
        "author/leaf",
        "leaf",
        "(export word)\n(def word () () String \"Hello\")",
    );
    let sender = work.package("author/sender", "sender",
        "(import \"sub/message.risp\" message)\n(export send)\n(def send () () Unit (print (message)))");
    fs::create_dir(sender.join("src/sub")).unwrap();
    fs::write(sender.join("src/sub/message.risp"),
        "(import \"pkg/leaf\" word)\n(export message)\n(def message () () String (string-concat (word) \", world!\"))").unwrap();
    success(cli(&sender, &["pkg", "add", "../leaf"]));
    success(cli(&sender, &["pkg", "pack", "first.rpk"]));
    let first = fs::read(sender.join("first.rpk")).unwrap();
    // Editing an upstream checkout does not silently alter a locked build.
    fs::write(
        leaf.join("src/lib.risp"),
        "(def word () () String \"Goodbye\")",
    )
    .unwrap();
    success(cli(&sender, &["pkg", "pack", "second.rpk"]));
    assert_eq!(first, fs::read(sender.join("second.rpk")).unwrap());
    success(cli(&sender, &["pkg", "sync"]));
    success(cli(&sender, &["pkg", "pack", "third.rpk"]));
    assert_ne!(first, fs::read(sender.join("third.rpk")).unwrap());

    let app = work.package("consumer/app", "demo", "");
    fs::write(app.parent().unwrap().join("sender.rpk"), first).unwrap();
    fs::rename(work.0.join("author"), work.0.join("moved-author")).unwrap();
    success(cli(&app.join("src"), &["pkg", "add", "../../sender.rpk"]));
    fs::remove_file(app.parent().unwrap().join("sender.rpk")).unwrap();
    assert_eq!(
        success(cli(&app.join("src"), &["pkg", "list"])),
        "leaf 0.1.0 (transitive)\nsender 0.1.0\n"
    );
    let _extra = work.package("consumer/extra", "extra", "");
    success(cli(&app, &["pkg", "add", "../extra"]));
    let entry = app.join("src/main.risp");
    fs::write(
        &entry,
        "(import \"pkg/sender\" (send as hello))\n(def main () () Unit (hello))",
    )
    .unwrap();
    // Project discovery starts at the script, not the invoking directory.
    assert_eq!(
        success(cli(&work.0, &[entry.to_str().unwrap()])),
        "Hello, world!\n"
    );
    assert_eq!(
        success(repl(&app, "(import \"pkg/sender\" send)\n(send)\n")),
        "Hello, world!\n"
    );
    let generated = success(cli(&app, &["emit-script", "src/main.risp"]));
    let rs = work.0.join("generated.rs");
    let exe = work.0.join(format!("demo{}", std::env::consts::EXE_SUFFIX));
    fs::write(&rs, generated).unwrap();
    success(
        Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .arg("--edition=2021")
            .arg(rs)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap(),
    );
    fs::write(&entry, "(import \"pkg/leaf\" word)").unwrap();
    rejects(
        cli(&app, &["check", "src/main.risp"]),
        "undeclared package leaf",
    );
    fs::write(
        &entry,
        "(import \"pkg/sender/sub/message.risp\" message)\n(def main () () Unit (print (message)))",
    )
    .unwrap();
    assert_eq!(success(cli(&app, &["src/main.risp"])), "Hello, world!\n");
    fs::rename(app.join("risp.lock"), app.join("saved.lock")).unwrap();
    assert_eq!(
        success(Command::new(exe).current_dir(&work.0).output().unwrap()),
        "Hello, world!\n"
    );
    rejects(cli(&app, &["check", "src/main.risp"]), "run risp pkg sync");
}

#[test]
fn cycles_conflicts_and_malformed_packages_leave_dependencies_intact() {
    let work = Workspace::new();
    let one = work.package("one", "shared", "(def x () () U32 1)");
    let _two = work.package("two", "shared", "(def x () () U32 2)");
    let a = work.package("a", "a", "");
    let b = work.package("b", "b", "");
    let root = work.package("root", "root", "");
    success(cli(&a, &["pkg", "add", "../one"]));
    success(cli(&b, &["pkg", "add", "../two"]));
    success(cli(&root, &["pkg", "add", "../a"]));
    let lock = fs::read(root.join("risp.lock")).unwrap();
    let manifest = fs::read(root.join("risp.pkg")).unwrap();
    rejects(cli(&root, &["pkg", "add", "../b"]), "conflicting");
    // Change a declared version at its original location.
    fs::write(one.join("risp.pkg"), "(package \"shared\" \"0.2.0\")").unwrap();
    rejects(cli(&root, &["pkg", "sync"]), "requires shared 0.1.0");
    fs::write(
        one.join("risp.pkg"),
        "(package \"shared\" \"0.1.0\")\n(dependency \"a\" \"0.1.0\" \"../a\")",
    )
    .unwrap();
    rejects(cli(&root, &["pkg", "sync"]), "cycle");
    for (bad, error) in [
        ("(risp-archive 9 \"bad\" \"1.0.0\" (requires))", "format 1"),
        ("(risp-archive 1 \"bad\" \"1.0.0\" (requires)) (library \"bad\" \"1.0.0\" (requires) (module \"../outside.risp\" \"\"))", "module path"),
        ("(risp-archive 1 \"bad\" \"1.0.0\" (requires (\"bad\" \"1.0.0\")))", "cycle"),
        ("(risp-archive 1 \"bad\" \"1.0.0\" (requires (\"missing\" \"1.0.0\")))", "missing dependency"),
        ("(risp-archive 1 \"bad\" \"1.0.0\" (requires)) (library \"bad\" \"1.0.0\" (requires) (module \"lib.risp\" \"\") (module \"lib.risp\" \"\"))", "duplicate module"),
    ] {
        fs::write(root.join("bad.rpk"), bad).unwrap();
        rejects(cli(&root, &["pkg", "add", "bad.rpk"]), error);
    }
    assert_eq!(fs::read(root.join("risp.lock")).unwrap(), lock);
    assert_eq!(fs::read(root.join("risp.pkg")).unwrap(), manifest);
    let broken = work.package("broken", "broken", "(import \"../outside.risp\")");
    fs::write(broken.join("outside.risp"), "(def x () () U32 1)").unwrap();
    let user = work.package("test", "test", "");
    success(cli(&user, &["pkg", "add", "../broken"]));
    fs::write(user.join("main.risp"), "(import \"pkg/broken\")").unwrap();
    rejects(
        cli(&user, &["check", "main.risp"]),
        "escapes package sources",
    );
}

#[test]
fn repl_evaluates_once_supports_multiline_and_recovers_after_errors() {
    let work = Workspace::new();
    let output = repl(
        &work.0,
        r#":type (pair 1 "a")
:effects (print "never printed")
(def twice () ((x U32)) U32 ; ignore ) "
    (add x x))
(twice 3)
(def twice () ((x U32)) Bool x)
(twice 4)
(let saved String (begin (print "once") (read-line)))
input line
saved
(print saved)
(let saved U32 (print "wrong type"))
saved
"line one
; (line two)"
(unknown)
)
(add 10 2)
:reset
(twice 3)
:help
:quit
(print "already quit")
"#,
    );
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.starts_with("(Pair U32 String)\n(print)\n(word 6)\n(word 8)\nonce\n(string \"input line\")\ninput line\n(string \"input line\")\n(string \"line one\\n; (line two)\")\n(word 12)\n"), "{stdout}");
    assert!(stdout.contains(":effects EXPR"));
    assert!(
        !stdout.contains("never printed")
            && !stdout.contains("already quit")
            && !stdout.contains("wrong type")
    );
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains("binding expects U32"), "{stderr}");
    assert!(
        stderr.contains("twice") || stderr.contains("unknown"),
        "{stderr}"
    );
    rejects(repl(&work.0, "(add 1\n"), "end of REPL input");
}

#[test]
fn old_relative_package_directory_and_interrupted_snapshot_remain_usable() {
    let work = Workspace::new();
    let local = work.0.join("pkg/legacy");
    fs::create_dir_all(&local).unwrap();
    fs::write(
        local.join("words.risp"),
        "(export __risp_repl)\n(def __risp_repl () () String \"still local\")",
    )
    .unwrap();
    let result = repl(
        &work.0,
        "(import \"pkg/legacy/words.risp\")\n(__risp_repl)\n1\n",
    );
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(success(result), "(string \"still local\")\n(word 1)\n");

    let app = work.package("app", "app", "");
    let a = work.package("a", "a", "");
    let _b = work.package("b", "b", "");
    let old = fs::read(app.join("risp.lock")).unwrap();
    success(cli(&app, &["pkg", "add", "../a"]));
    // Recreate a process stop after publishing the new manifest but before the
    // staged snapshot has been promoted to the main lock.
    fs::rename(app.join("risp.lock"), app.join(".risp-pkg-next-lock")).unwrap();
    fs::write(app.join("risp.lock"), old).unwrap();
    fs::rename(a, work.0.join("unavailable")).unwrap();
    assert_eq!(success(cli(&app, &["pkg", "list"])), "a 0.1.0\n");
    success(cli(&app, &["pkg", "add", "../b"]));
    assert_eq!(success(cli(&app, &["pkg", "list"])), "a 0.1.0\nb 0.1.0\n");
    assert!(!app.join(".risp-pkg-next-lock").exists());
}

#[test]
fn interrupted_same_version_registry_replacement_follows_published_manifest() {
    let work = Workspace::new();
    let author = work.package("author", "greeting", "");
    let app = work.package("app", "app", "");
    let _extra = work.package("extra", "extra", "");
    fs::write(
        app.join("main.risp"),
        "(import \"pkg/greeting\" greet) (def main () () Unit (print (greet)))",
    )
    .unwrap();
    let lock = app.join("risp.lock");
    let manifest = app.join("risp.pkg");
    let staged = app.join(".risp-pkg-next-lock");
    let install = |registry: &str, word: &str| {
        fs::write(
            author.join("src/lib.risp"),
            format!("(export greet) (def greet () () String \"{word}\")"),
        )
        .unwrap();
        success(cli(&author, &["pkg", "publish", "--registry", registry]));
        success(cli(
            &app,
            &["pkg", "add", "greeting@0.1.0", "--registry", registry],
        ));
    };
    install("../first", "old");
    let old_manifest = fs::read(&manifest).unwrap();
    let old_lock = fs::read_to_string(&lock).unwrap();
    // Projects installed by an older Risp have no manifest fingerprint.
    let (_, libraries) = old_lock.split_once('\n').unwrap();
    let legacy_lock =
        format!("(risp-lock 1 \"app\" \"0.1.0\" (requires (\"greeting\" \"0.1.0\")))\n{libraries}");
    install("../second", "new");
    let new_manifest = fs::read(&manifest).unwrap();
    let new_lock = fs::read(&lock).unwrap();
    fs::rename(work.0.join("first"), work.0.join("first-offline")).unwrap();
    fs::rename(work.0.join("second"), work.0.join("second-offline")).unwrap();

    for previous in [old_lock, legacy_lock] {
        fs::write(&lock, previous).unwrap();
        fs::write(&staged, &new_lock).unwrap();
        fs::write(&manifest, &old_manifest).unwrap();
        assert_eq!(success(cli(&app, &["main.risp"])), "old\n");
        fs::write(&manifest, &new_manifest).unwrap();
        assert_eq!(success(cli(&app, &["main.risp"])), "new\n");
        success(cli(&app, &["pkg", "add", "../extra"]));
        assert_eq!(success(cli(&app, &["main.risp"])), "new\n");
        assert!(!staged.exists());
    }
}

#[test]
fn diagnostics_locate_utf8_source_in_plain_files_imports_and_stdin() {
    let work = Workspace::new();
    let text =
        "#!/usr/bin/env risp\r\n(def inner () () U32\r\n\t(begin (drop \"é\") (add \"no\" 1)))\r\n";
    let offset = text.find("\"no\"").unwrap();
    fs::write(work.0.join("inner.risp"), text).unwrap();
    fs::write(
        work.0.join("outer.risp"),
        "(import \"inner.risp\" (inner as alias))\n(def main () () U32 (alias))",
    )
    .unwrap();
    for arg in ["inner.risp", "outer.risp"] {
        let out = cli(&work.0, &["check", arg]);
        assert!(!out.status.success());
        let msg = String::from_utf8(out.stderr).unwrap();
        assert!(
            msg.starts_with(&format!(
                "StaticError at byte {offset}: expected U32, got String\n"
            )),
            "{msg}"
        );
        assert!(
            msg.contains("inner.risp:3:25\n3 | \t(begin (drop \"é\") (add \"no\" 1)))"),
            "{msg}"
        );
        assert!(msg.ends_with("\t                       ^\n"), "{msg}");
    }
    fs::write(work.0.join("inner.risp"), b"; comment\r\n\xff").unwrap();
    let msg = cli(&work.0, &["check", "outer.risp"]);
    rejects(msg, "inner.risp:2:1");
    fs::write(work.0.join("inner.risp"), "; comment\n(export absent)").unwrap();
    rejects(cli(&work.0, &["check", "outer.risp"]), "inner.risp:2:9");
    let mut child = Command::new(env!("CARGO_BIN_EXE_risp"))
        .args(["check", "-"])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"; comment\n)")
        .unwrap();
    rejects(
        child.wait_with_output().unwrap(),
        "<stdin>:2:1\n2 | )\n  | ^",
    );
}

#[test]
fn project_script_tests_find_exports_and_propagate_every_failure() {
    let work = Workspace::new();
    let root = work.package("app", "example", "(def answer () () U32 42)");
    let nested = root.join("tests/nested");
    fs::create_dir_all(&nested).unwrap();
    fs::write(
        root.join("tests/core.risp"),
        r#"
(import "../src/lib.risp" answer)
(import "std/test" expect)
(export test-yes test-answer)
(def test-yes () () Bool #t)
(def test-private () () Bool #f)
(def test-answer () () (Result Unit)
  (expect (i64-equal (u32-to-i64 (answer)) +42) "unexpected answer"))"#,
    )
    .unwrap();
    fs::write(nested.join("more.risp"), "(def test-nested () () Bool #t)").unwrap();
    fs::write(nested.join("helpers.risp"), "(def helper () () Bool #f)").unwrap();
    let out = success(cli(&root, &["test"]));
    assert_eq!(out, "PASS tests/core.risp::test-answer\nPASS tests/core.risp::test-yes\nPASS tests/nested/more.risp::test-nested\n3 passed, 0 failed\n");
    assert!(success(cli(&nested, &["test"])).ends_with("3 passed, 0 failed\n"));
    assert!(
        success(cli(&root, &["test", "tests/core.risp", "tests/core.risp"]))
            .ends_with("2 passed, 0 failed\n")
    );
    rejects(
        cli(&root, &["test", "tests/nested/helpers.risp"]),
        "no tests found",
    );
    fs::write(root.join("tests/aa-bad.risp"), "(def invalid () () U32 #t)").unwrap();
    fs::write(
        nested.join("fail.risp"),
        r#"
(def test-negative () () Bool #f)
(def test-message () () (Result Unit) (err Unit "expected tomorrow"))
(def test-signature () ((x U32)) Bool #t)
(def test-host () () Bool (string-equal (read-file "absent") ""))"#,
    )
    .unwrap();
    let result = cli(&root, &["test"]);
    assert!(!result.status.success());
    assert!(String::from_utf8(result.stdout)
        .unwrap()
        .ends_with("3 passed, 5 failed\n"));
    let msg = String::from_utf8(result.stderr).unwrap();
    for needle in [
        "aa-bad.risp:1:",
        "returned #f",
        "expected tomorrow",
        "expected a zero-argument test",
        "HostError",
        "fail.risp:5:",
    ] {
        assert!(msg.contains(needle), "{needle:?} missing in {msg}");
    }
}
