use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

struct EditorProject(PathBuf);

impl EditorProject {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "risp-editor-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        fs::create_dir(dir.join("project")).unwrap();
        Self(dir)
    }

    fn run(&self, source: &str, input: &str) -> Output {
        self.run_mode("--editor-buffer", source, input)
    }

    fn run_mode(&self, mode: &str, source: &str, input: &str) -> Output {
        let cwd = self.0.join("project");
        let snapshot = self.0.join("snapshot");
        fs::write(&snapshot, source).unwrap();
        self.interact(
            Command::new(env!("CARGO_BIN_EXE_risp"))
                .args(["repl", mode])
                .env("RISP_EDITOR_TEST_SECRET", "secret-test-value")
                .arg(cwd.join("lesson.risp"))
                .arg(snapshot),
            input,
        )
    }

    fn terminal(&self, input: &str) -> Output {
        self.interact(Command::new(env!("CARGO_BIN_EXE_risp")).arg("repl"), input)
    }

    fn interact(&self, command: &mut Command, input: &str) -> Output {
        let mut child = command
            .current_dir(self.0.join("project"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        child.wait_with_output().unwrap()
    }
}

impl Drop for EditorProject {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn trusted_run_uses_unsaved_source_and_retains_definitions_and_input() {
    let project = EditorProject::new();
    let dir = project.0.join("project");
    fs::write(dir.join("lesson.risp"), "(print \"stale\")").unwrap();
    fs::write(dir.join("helper.risp"), "(def one () () U32 1)").unwrap();
    let output = project.run_mode(
        "--trusted-editor-buffer",
        "#!/usr/bin/env risp\n\
        (let answer (later))\n\
        (print (read-line))\n\
        (def later () () U32 (add (base) (one)))\n\
        (def base () () U32 40)\n\
        (import \"helper.risp\" one)\n\
        (export later)",
        "from stdin\n(add answer (one))\n:type (later)\n:quit\n",
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "from stdin\n(word 42)\nU32\n"
    );
    assert_eq!(
        fs::read_to_string(dir.join("lesson.risp")).unwrap(),
        "(print \"stale\")"
    );
}

#[test]
fn default_run_rejects_an_unsaved_write_before_it_can_change_a_file() {
    // Given a pre-existing file in a project and a write hidden in a callback.
    let project = EditorProject::new();
    let file = project.0.join("project/notes.txt");
    fs::write(&file, "original").unwrap();
    let source = r#"(def save () ((s String)) Unit (write-file "notes.txt" s))
                    (invoke (fn-val save) "changed")"#;
    // When the user presses Run.
    let output = project.run(source, "");
    // Then the effect fails and the original bytes remain.
    assert_eq!(fs::read(&file).unwrap(), b"original");
    assert!(!output.status.success());
    let err = String::from_utf8(output.stderr).unwrap();
    assert!(err.contains("permission denied: write-file"), "{err}");
}

#[test]
fn restricted_interactions_keep_the_same_policy_after_reset() {
    // Given restricted definitions and a private file.
    let project = EditorProject::new();
    let file = project.0.join("project/notes.txt");
    fs::write(&file, "private contents").unwrap();
    // When a user inspects an effect, attempts it, resets, and tries other host calls.
    let output = project.run(
        r#"(def get () () String (read-file "notes.txt"))"#,
        r#":effects (get)
(get)
:reset
(env-get "RISP_EDITOR_TEST_SECRET")
(run-process "risp-no-such-program-editor-test" (list String))
(write-file "notes.txt" "changed")
(print "still here")
:quit
"#,
    );
    // Then inspection and safe work still succeed, with no extra authority.
    assert!(output.status.success());
    assert_eq!(fs::read(&file).unwrap(), b"private contents");
    assert_eq!(output.stdout, b"(read-file)\nstill here\n");
    let err = String::from_utf8(output.stderr).unwrap();
    for op in ["read-file", "env-get", "run-process", "write-file"] {
        assert!(err.contains(&format!("permission denied: {op}")), "{err}");
    }
}

#[test]
fn restricted_run_can_use_console_bytes_and_handle_a_denied_file_operation() {
    // Given a program using both console and file byte operations.
    let project = EditorProject::new();
    let source = r#"
        (write-stdout-bytes (read-stdin-bytes 1))
        (write-stderr-bytes (bytes-from-utf8 "log"))
        (let attempt (try-write-file-bytes "output" (bytes-from-utf8 "blocked")))
        (print (if (field attempt 0) "saved" "denied"))"#;
    // When the first byte is program input and the rest is an interaction.
    let output = project.run(source, "!(print \"ok\")\n");
    // Then no file is created and the REPL keeps its input boundary.
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"!denied\nok\n");
    assert_eq!(output.stderr, b"log");
    assert!(!project.0.join("project/output").exists());
}

#[test]
fn restricted_run_checks_imports_before_loading_project_files() {
    // Given an existing on-disk module and an embedded standard module.
    let project = EditorProject::new();
    fs::write(
        project.0.join("project/local.risp"),
        "(def local () () U32 42)",
    )
    .unwrap();
    let blocked = "may import only embedded";
    // When the buffer itself imports the local file, reject it before evaluation.
    let denied = project.run("(import \"local.risp\")", "");
    assert!(!denied.status.success());
    assert!(String::from_utf8_lossy(&denied.stderr).contains(blocked));
    // When interactions add imports, the same rule applies even after resetting.
    let output = project.run(
        "(import \"std/test\" expect)",
        ":type (expect #t \"ok\")\n(import \"local.risp\")\n:reset\n(import \"pkg/not-here\")\n(add 20 22)\n",
    );
    // Then embedded imports work, and both blocked requests preserve the session.
    assert!(output.status.success());
    assert_eq!(output.stdout, b"(Result Unit)\n(word 42)\n");
    let err = String::from_utf8(output.stderr).unwrap();
    assert_eq!(err.matches(blocked).count(), 2, "{err}");
}

#[test]
fn trusted_file_writes_are_scoped_to_one_session() {
    // Given a trusted session, both the definitions pane and interactions can write.
    let project = EditorProject::new();
    let source = r#"(write-file "note" "initial")"#;
    let approved = project.run_mode(
        "--trusted-editor-buffer",
        source,
        "(print (read-file \"note\"))\n(write-file \"note\" \"updated\")\n",
    );
    assert!(approved.status.success());
    assert_eq!(approved.stdout, b"initial\n");
    // When the same document is next run normally, prior approval is forgotten.
    let next = project.run(source, "");
    // Then the last trusted change survives.
    assert!(!next.status.success());
    assert_eq!(
        fs::read(project.0.join("project/note")).unwrap(),
        b"updated"
    );
}

#[test]
fn bad_definitions_report_original_line_before_running_expressions() {
    let project = EditorProject::new();
    let output = project.run(
        "(print \"must not run\")\n\n(def bad () () U32\n  \"oops\")",
        "",
    );
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let err = String::from_utf8(output.stderr).unwrap();
    assert!(err.contains("lesson.risp:4:3"), "{err}");
}

#[test]
fn staged_module_is_prepared_before_interactions() {
    let project = EditorProject::new();
    let output = project.run(
        include_str!("../../examples/generated-inc.risp"),
        "(inc 41)\n",
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8(output.stdout).unwrap(), "(word 42)\n");
}

#[test]
fn contextual_editor_runs_share_the_checked_draft_with_interactions() {
    let project = EditorProject::new();
    for (mode, module) in [
        (
            "--editor-buffer",
            include_str!("../../compiler/examples/advance.risp"),
        ),
        (
            "--trusted-editor-buffer",
            include_str!("../../compiler/examples/open-code.risp"),
        ),
    ] {
        let source = format!("(let n (advance 36))\n{module}");
        let output = project.run_mode(mode, &source, ":type (advance n)\n(advance n)\n");
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"U32\n(word 42)\n");
    }
}

#[test]
fn private_packages_are_visible_only_to_the_generated_definitions() {
    let project = EditorProject::new();
    let output = project.run(
        "(contextual (phases 1) (base) (emit answer () U32 (box () U32 42)))",
        ":type (__cm-package-0)\n\
         (invoke (fn-val __cm-package-0))\n\
         (def leak () () U32 (__cm-package-0))\n\
         (def __cm-package-0 () () U32 0)\n\
         (let __cm-package-0 1)\n\
         (add (answer) __cm-package-0)\n",
    );
    let errors = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{errors}");
    assert_eq!(
        errors.matches("private to the generated module").count(),
        4,
        "{errors}"
    );
    assert_eq!(output.stdout, b"(word 43)\n");
}

#[test]
fn contextual_wrappers_do_not_gain_file_access_in_the_console() {
    let project = EditorProject::new();
    let output = project.run(
        r#"(contextual (phases 1) (base)
            (emit save () Unit (box () Unit (write-file "notes.txt" "changed"))))"#,
        ":effects (save)\n(save)\n",
    );
    assert!(output.status.success());
    assert_eq!(output.stdout, b"(write-file)\n");
    let errors = String::from_utf8(output.stderr).unwrap();
    assert!(errors.contains("permission denied: write-file"), "{errors}");
    assert!(!project.0.join("project/notes.txt").exists());
}

#[test]
fn terminal_installs_contextual_and_staged_modules_in_the_current_session() {
    let project = EditorProject::new();
    let output = project.terminal(
        r#"(let saved 20)
(def twice () ((x U32)) U32 (add x x))
(staged 1 (base)
  (emit bump (U32) U32 (code ((x U32)) U32 (add (twice x) 1))))
(contextual (phases 1) (base)
  (emit finish (U32) U32 (box ((y U32)) U32 (add (bump y) 1))))
:type (finish saved)
:effects (finish saved)
(finish saved)
(bump saved)
:reset
(contextual (emit answer (box () U32 42))) (answer)
"#,
    );
    assert!(output.status.success());
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"U32\n()\n(word 42)\n(word 41)\n(word 42)\n");
}

#[test]
fn failed_replacement_and_private_references_leave_the_old_session_usable() {
    let project = EditorProject::new();
    let output = project.terminal(
        r#"(contextual (emit inc (box ((x U32)) U32 (add x 1))))
(staged 1 (base) (emit inc (U32) U32 (code ((x U32)) U32 (add x 2)))) (lf (theorem wrong (Returns (core inc) 41 42) (by-run inc 41 32))) (print "must not run")
(inc 41)
(contextual (phases 1) (base) (emit leak () U32 (box () U32 (__cm-package-0 1))))
(contextual (emit inc (box ((x U32)) U32 #f)))
(inc 41)
"#,
    );
    assert!(output.status.success());
    assert_eq!(output.stdout, b"(word 42)\n(word 42)\n");
    let errors = String::from_utf8(output.stderr).unwrap();
    assert!(errors.contains("LF type mismatch"), "{errors}");
    assert!(
        errors.contains("private to the generated module"),
        "{errors}"
    );
    assert!(errors.matches("StaticError").count() >= 2, "{errors}");
}

#[test]
fn replaced_wrappers_release_their_obsolete_templates() {
    let project = EditorProject::new();
    let output = project.terminal(
        r#"(def node () () U32 41)
(staged 1 (base) (emit answer () U32 (code () U32 (node))))
(answer)
(staged 1 (base) (emit answer () U32 (lift U32 42)))
(def node () () Bool #t)
(answer)
(node)
"#,
    );
    assert!(output.status.success());
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"(word 41)\n(word 42)\n(boolean #t)\n");
}

#[test]
fn editor_preserves_import_aliases_for_generated_functions_and_interactions() {
    let project = EditorProject::new();
    let output = project.run(
        r#"(import "std/core" (singleton-symbol as one))
(contextual (phases 1) (base)
  (emit make (Symbol) Datum (box ((s Symbol)) Datum (one s))))"#,
        r#":type (one (symbol x))
:type (make (symbol x))
(staged 1 (base) (emit another () Datum (code () Datum (one (symbol y)))))
:type (another)
"#,
    );
    assert!(output.status.success());
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"Datum\nDatum\nDatum\n");
}

#[test]
fn explicit_exports_survive_residual_round_trip_into_the_editor() {
    let project = EditorProject::new();
    let module = "(contextual (emit answer (box () U32 42)))";
    let residual = risp_interpreter::prepare(module)
        .unwrap()
        .portable_residual();
    for source in [module, residual.as_str()] {
        let output = project.run(
            source,
            "(answer)\n(__cm-package-0)\n(def other () () U32 (answer))\n(other)\n",
        );
        assert!(output.status.success());
        assert_eq!(output.stdout, b"(word 42)\n(word 42)\n");
        let errors = String::from_utf8(output.stderr).unwrap();
        assert!(
            errors.contains("private to the generated module"),
            "{errors}"
        );
    }
}

#[test]
fn generated_calls_report_the_original_operand_instead_of_the_synthetic_probe() {
    let project = EditorProject::new();
    let module = "(contextual (emit answer (box () U32 42)))";
    let out = project.run(&format!("{module}\n\n(add (answer) #t)"), "");
    assert!(!out.status.success());
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(error.contains("lesson.risp:3:15"), "{error}");
    assert!(!error.contains("(begin (drop"), "{error}");

    let out = project.terminal(&format!("{module}\n(add (answer) #t)\n(answer)\n"));
    assert!(out.status.success());
    assert_eq!(out.stdout, b"(word 42)\n");
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(error.contains("<repl>:1:15"), "{error}");
    assert!(!error.contains("(begin (drop"), "{error}");
}
