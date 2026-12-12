//! Inline folding uses byte positions from the source and from its displayed text.
#![cfg(risp_desktop)]

use risp_interpreter::{HostIo, ProcessHost};
use std::{env, process::Command};

#[test]
fn visible_edits_and_selections_preserve_hidden_source() {
    let mut owner = ProcessHost::default();
    let executable = owner.temp_file().unwrap();
    let cxx = env::var_os("CXX").unwrap_or_else(|| "c++".into());
    let build = Command::new(cxx)
        .args([
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "tests/support/source_projection.cpp",
            "-o",
        ])
        .arg(&executable)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(Command::new(executable).status().unwrap().success());
}
