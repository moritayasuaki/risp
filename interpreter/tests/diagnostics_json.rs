use std::io::Write;
use std::process::{Command, Output, Stdio};

fn check(source: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_risp"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn check_json_returns_one_record_without_executing_user_code() {
    for flags in [["check", "--json", "-"], ["check", "-", "--json"]] {
        let ok = check(
            "(def main () () Unit (eprint \"should never run\"))",
            &flags,
        );
        assert!(ok.status.success());
        assert!(ok.stderr.is_empty());
        assert_eq!(ok.stdout, b"{\"version\":1,\"ok\":true}\n");
    }
}

#[test]
fn check_json_reports_stable_code_and_character_columns() {
    // Only one Unicode scalar precedes the error inside the string literal,
    // even though that scalar occupies three bytes.
    let src = "(def main () () Unit\n  (print (string-concat \"雪\" missing)))";
    let fail = check(src, &["check", "--json", "-"]);
    assert_eq!(fail.status.code(), Some(1));
    assert!(fail.stderr.is_empty());
    let output = String::from_utf8(fail.stdout).unwrap();
    assert_eq!(output.lines().count(), 1);
    let json = risp_kernel::formats::parse(&output).unwrap();
    let at = src.find("missing").unwrap();
    // The checker reports the unbound name at its own byte offset.
    assert!(output.contains(&format!("\"offset\":{at},")), "{output}");
    assert!(
        output.contains("\"file\":\"<stdin>\",\"line\":2,\"column\":29"),
        "{output}"
    );
    assert!(output.contains("\"code\":\"risp.front\""), "{output}");
    assert!(risp_kernel::formats::json_as_object(json).0);
}

#[test]
fn json_uses_the_original_import_location_after_linking() {
    let dir = std::env::temp_dir().join(format!("risp-diagnostic-import-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let module = dir.join("words.risp");
    let entry = dir.join("main.risp");
    std::fs::write(
        &entry,
        "(import \"words.risp\" word)\n(def main () () U32 (word))",
    )
    .unwrap();
    std::fs::write(&module, "(export word)\n(def word () () U32 missing)").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_risp"))
        .args(["check", "--json"])
        .arg(&entry)
        .output()
        .unwrap();
    let file = module.canonicalize().unwrap().display().to_string();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(output.status.code(), Some(1));
    let json = risp_kernel::formats::parse(&String::from_utf8(output.stdout).unwrap()).unwrap();
    let (_, fields) = risp_kernel::formats::json_as_object(json);
    assert_eq!(fields["file"], risp_kernel::formats::json_string(file));
    assert_eq!(
        fields["line"],
        risp_kernel::formats::json_number("2".into()).1 .0
    );
}

#[test]
fn staged_denial_uses_the_template_site_after_native_deployment() {
    let dir = std::env::temp_dir().join(format!("risp-diagnostic-stage-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let src = dir.join("staged.risp");
    let binary = dir.join(format!("staged{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&src, "(staged 1\n  (base)\n  (emit main (String) Unit\n    (code ((dest String)) Unit\n      (write-file dest \"ok\"))))").unwrap();
    let cli = env!("CARGO_BIN_EXE_risp");
    let build = Command::new(cli)
        .arg("build-restricted")
        .arg(&src)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let args = ["--json", "--", "protected"];
    let interpreted = Command::new(cli)
        .arg("restricted")
        .arg(&src)
        .args(args)
        .output()
        .unwrap();
    std::fs::remove_file(&src).unwrap();
    let native = Command::new(binary).args(args).output().unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(native.status.code(), Some(1));
    assert_eq!(interpreted.status.code(), Some(1));
    assert_eq!(native.stdout, interpreted.stdout);
    let output = std::str::from_utf8(&native.stdout).unwrap();
    assert!(
        output.contains("\"code\":\"risp.permission.denied\""),
        "{output}"
    );
    assert!(output.contains("\"offset\":83"), "{output}");
    assert!(output.contains("\"line\":5,\"column\":7"), "{output}");
}
