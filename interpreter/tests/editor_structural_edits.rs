//! The desktop's source splices are independent of FLTK and the window server.
#![cfg(risp_desktop)]

use risp_interpreter::{HostIo, ProcessHost};
use std::{env, process::Command};

#[test]
fn dragging_and_duplicating_forms_preserve_source_and_selection() {
    let mut owner = ProcessHost::default();
    let executable = owner.temp_file().unwrap();
    let cxx = env::var_os("CXX").unwrap_or_else(|| "c++".into());
    let build = Command::new(cxx)
        .args([
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "tests/support/structural_edits.cpp",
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
