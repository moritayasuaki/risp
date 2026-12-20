use std::{path::Path, process::Command};

// Stage in the checkout with the binary under test. Only the resulting LF
// enters the independent proof workspace or the restricted script.
pub fn emit(name: &str) -> String {
    let risp = env!("CARGO_BIN_EXE_risp");
    let output = Command::new(risp)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(".."))
        .env("RISP", risp)
        .arg(format!("lf/contracts/{name}.risp"))
        .arg("--emit")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "could not stage {name}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
