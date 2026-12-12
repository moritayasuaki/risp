//! Exercise layout with deterministic widths and test the actual FLTK widgets
//! on an offscreen drawing surface. Both use source ranges from the kernel.
#![cfg(risp_desktop)]

#[path = "../src/editor/structure.rs"]
mod structure;

use risp_interpreter::{HostIo, ProcessHost};
use std::{
    env,
    ffi::{c_int, c_void, CString},
    fmt::Write,
    process::Command,
};

unsafe extern "C" fn record(ctx: *mut c_void, a: c_int, b: c_int, parent: c_int, kind: c_int) {
    let spans = unsafe { &mut *ctx.cast::<String>() };
    writeln!(spans, "{a} {b} {parent} {kind}").unwrap();
}

fn fixture(run: &mut Command, text: &str) {
    let source = CString::new(text).unwrap();
    let mut spans = String::new();
    let ctx = (&mut spans as *mut String).cast();
    assert_eq!(
        unsafe { structure::ed_structure(source.as_ptr(), ctx, Some(record)) },
        1
    );
    run.arg(text).arg(spans);
}

fn native_test(owner: &mut ProcessHost, file: &str, widgets: bool) -> Command {
    let executable = owner.temp_file().unwrap();
    let flags = |option| {
        if !widgets {
            return String::new();
        }
        let out = Command::new(env::var_os("FLTK_CONFIG").unwrap_or_else(|| "fltk-config".into()))
            .arg(option)
            .output()
            .unwrap();
        assert!(out.status.success(), "fltk-config {option} failed");
        String::from_utf8(out.stdout).unwrap()
    };
    let build = Command::new(env::var_os("CXX").unwrap_or_else(|| "c++".into()))
        .args(flags("--cxxflags").split_whitespace())
        .args(if widgets && cfg!(target_os = "macos") {
            &["-x", "objective-c++"][..]
        } else {
            &[]
        })
        .args(["-std=c++17", "-Wall", "-Wextra", file, "-o"])
        .arg(&executable)
        .args(if widgets && cfg!(target_os = "macos") {
            &["-x", "none"][..]
        } else {
            &[]
        })
        .args(flags("--ldstaticflags").split_whitespace())
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );

    Command::new(executable)
}

#[test]
fn all_notations_keep_hit_targets_attached_to_source_through_edits_and_folds() {
    let mut owner = ProcessHost::default();
    let mut run = native_test(&mut owner, "tests/support/editor_layout.cpp", false);
    let source = concat!(
        "#!/usr/bin/env risp\n",
        "(def inc () ((x U32)) U32 (add x 1))\n\n",
        "(pair (print \"雪 ()\") (inc 41))\n",
        "(quote (add 2 3))\n",
        "(begin ; hidden parentheses ()\n  (print \"hello\"))\n",
    );
    let edited = source.replace("雪 ()", "雪と雨 (東京)");
    let replaced = edited.replace("(inc 41)", "42");
    for text in [source, &edited, &replaced] {
        fixture(&mut run, text);
    }
    assert!(run.status().unwrap().success());
}

#[test]
fn fold_arrows_toggle_the_drawn_forms_without_changing_the_draft() {
    // Even offscreen, FLTK needs the platform font and display services.
    if cfg!(target_os = "linux")
        && env::var_os("DISPLAY").is_none()
        && env::var_os("WAYLAND_DISPLAY").is_none()
    {
        eprintln!("skipping native FLTK events without a display");
        return;
    }
    let mut owner = ProcessHost::default();
    let mut run = native_test(&mut owner, "tests/support/editor_arrows.cpp", true);
    fixture(&mut run, include_str!("../../examples/pieces.risp"));
    assert!(run.status().unwrap().success());
}
