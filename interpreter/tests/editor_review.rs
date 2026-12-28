//! Run the same isolated Check child used by the desktop host.
use risp_interpreter::{HostIo, ProcessHost};
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn check(source: &str) -> Output {
    let mut owner = ProcessHost::default();
    let snapshot = owner.temp_file().unwrap();
    let dir = Path::new(&snapshot).parent().unwrap();
    let document = dir.join("雪.risp");
    let sentinel = dir.join("notes.txt");
    fs::write(&document, "(def on-disk () () Unit (unit))").unwrap();
    fs::write(&sentinel, "original").unwrap();
    fs::write(&snapshot, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_risp"))
        .args(["repl", "--check-editor-buffer"])
        .arg(&document)
        .arg(&snapshot)
        .current_dir(dir)
        .output()
        .unwrap();
    assert_eq!(fs::read_to_string(&sentinel).unwrap(), "original");
    out
}

#[test]
fn contextual_inspection_uses_the_same_hygienic_names_as_the_checked_residual() {
    // The LF declaration forces a fresh prefix. Generating the envelope in
    // isolation would display different names in the trace and residual.
    let source = r#"(let n (inc 41))
        (lf (family Prop type) (rule __cm-package-0 Prop))
        (contextual (phases 2) (base)
          (emit inc (U32) U32 (box () (Code (U32) U32)
            (box ((x U32)) U32 (add x 1)))))
        (lf (theorem fact (Returns (core inc) 41 42) (by-run inc 41 32)))"#;
    let inspect = |text: &str| {
        risp_interpreter::repl::review::inspect_editor(
            Path::new("draft.risp"),
            text.to_owned(),
            "stages",
            0,
        )
    };
    let report = inspect(source).unwrap();
    let (trace, residual) = report.split_once("Residual definitions").unwrap();
    assert_eq!(trace.matches("Stage 1\n").count(), 1, "{report}");
    assert_eq!(trace.matches("Stage 2\n").count(), 1, "{report}");
    assert!(trace.contains("inc → __cm0-package-1"), "{report}");
    assert!(residual.contains("(def __cm0-package-1 "), "{report}");
    let error = inspect(&source.replace("41 42", "41 43"))
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("draft.risp:6:") && error.contains("LF type mismatch"),
        "{error}"
    );
}

#[test]
fn contextual_check_reports_effects_without_running_and_hides_helpers() {
    let module = r#"(contextual (phases 1) (base)
        (emit save () Unit (box () Unit (write-file "notes.txt" "changed"))))"#;
    let output = check(&format!("(save)\n{module}"));
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("Top-level only  (write-file)"), "{report}");
    assert!(
        report.contains("save () → Unit") && !report.contains("__cm-package"),
        "{report}"
    );

    let bad = check(&format!("{module}\n(let hidden (__cm-package-0))"));
    let error = String::from_utf8(bad.stderr).unwrap();
    assert!(!bad.status.success() && bad.stdout.is_empty());
    assert!(
        error.contains("雪.risp:3:14") && error.contains("private to the generated module"),
        "{error}"
    );
}

#[test]
fn check_reports_the_unsaved_factory_and_both_effect_rows_without_running_it() {
    // Given a saved definition and a different unsaved buffer with I/O.
    let source = r#"(def writer () ((path String)) (Fn (String) Unit)
      (begin (eprint "never log") (lambda ((s String)) Unit (write-file path s))))
    (invoke (writer "notes.txt") "changed")
    (let name String (read-line))
    (print name)"#;
    // When Check inspects the buffer, no input or host effects are needed.
    let out = check(source);
    let report = String::from_utf8(out.stdout).unwrap();
    // Then the immediate and latent rows are distinct and no evaluation occurred.
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.stderr.is_empty());
    assert!(
        report.contains("writer") && !report.contains("on-disk"),
        "{report}"
    );
    for expected in [
        "(Fn (String) Unit)",
        "(eprint)",
        "Stage 1  (write-file)",
        "(eprint write-file)",
        "(read-line)",
        "(print)",
    ] {
        assert!(report.contains(expected), "missing {expected} in {report}");
    }
}

#[test]
fn late_error_refers_to_draft_line_and_prevents_a_success_report() {
    let out = check("(write-file \"notes.txt\" \"changed\")\n(let x 2)\n(add x #t)");
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        error.contains("雪.risp:3:8") && !error.contains("<repl>"),
        "{error}"
    );
}

#[test]
fn check_points_into_the_original_multiline_binding() {
    let out = check("(print \"雪\")\n(let n U32\n   (add 1 #f))");
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(!out.status.success());
    assert!(
        error.contains("雪.risp:3:11") && error.contains("3 |    (add 1 #f))"),
        "{error}"
    );
}

#[test]
fn check_uses_the_session_binding_rules_and_no_local_imports() {
    for (source, reason) in [
        ("(let x U32 #t)", "binding expects U32"),
        ("(let f (lambda () U32 1))", "portable"),
        ("(import \"notes.txt\")", "import"),
    ] {
        let out = check(source);
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(err.contains(reason), "{err}");
    }
}

#[test]
fn given_a_top_level_callback_then_only_its_latent_row_mentions_writes() {
    let out = check(r#"(lambda ((s String)) Unit (write-file "notes.txt" s))"#);
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for row in [
        "Whole program  (write-file)",
        "Top-level only  ()",
        "Stage 1  (write-file)",
    ] {
        assert!(report.contains(row), "missing {row} in {report}");
    }
}

#[test]
fn given_a_private_function_then_the_overview_includes_it_even_if_never_called() {
    let out = check(
        r#"(export greeting)
        (def greeting () () Unit (print "Hello"))
        (def unused () () Unit (write-file "notes.txt" "changed"))"#,
    );
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        report.contains("Whole program  (print write-file)")
            && report.contains("Top-level only  ()"),
        "{report}"
    );
}

#[test]
fn given_a_type_error_then_the_import_list_is_still_available() {
    let out = check(
        r#"(import "std/test" (expect as ensure))
        (add #t 2)"#,
    );
    assert!(!out.status.success() && out.stdout.is_empty());
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(
        error.contains("std/test")
            && error.contains("expect as ensure")
            && error.contains("雪.risp:2"),
        "{error}"
    );
}

#[test]
fn editor_reports_open_and_handled_custom_effects_without_running_clauses() {
    let out = check(
        r#"
      (effect Log (log (String) Unit))
      (def say () () Unit (perform Log.log "changed"))
      (def save () () Unit
        (handle (say) (Log.log (s k)
          (begin (write-file "notes.txt" s) (resume k (unit))))))
      (save)"#,
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        report.contains("say () → Unit\n  Effects  (Log)"),
        "{report}"
    );
    assert!(
        report.contains("save () → Unit\n  Effects  (write-file)"),
        "{report}"
    );
    assert!(report.contains("Top-level only  (write-file)"), "{report}");
}
