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
        let cwd = self.0.join("project");
        let snapshot = self.0.join("snapshot");
        fs::write(&snapshot, source).unwrap();
        let mut child = Command::new(env!("CARGO_BIN_EXE_risp"))
            .args(["repl", "--editor-buffer"])
            .arg(cwd.join("lesson.risp"))
            .arg(snapshot)
            .current_dir(cwd)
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
fn run_uses_unsaved_source_and_retains_definitions_and_input() {
    let project = EditorProject::new();
    let dir = project.0.join("project");
    fs::write(dir.join("lesson.risp"), "(print \"stale\")").unwrap();
    fs::write(dir.join("helper.risp"), "(def one () () U32 1)").unwrap();
    let output = project.run(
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
