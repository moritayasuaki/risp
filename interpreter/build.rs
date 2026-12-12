use std::{env, ffi::OsString, io, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rustc-check-cfg=cfg(risp_desktop)");
    println!("cargo:rerun-if-changed=editor/view.cpp");
    for file in [
        "structure_layout.hpp",
        "structural_edits.hpp",
        "structure_canvas.hpp",
        "notation_bar.hpp",
        "source_projection.hpp",
        "folded_source.hpp",
    ] {
        println!("cargo:rerun-if-changed=editor/{file}");
    }
    for var in ["FLTK_CONFIG", "CXX", "PATH"] {
        println!("cargo:rerun-if-env-changed={var}");
    }
    let required = env::var_os("CARGO_FEATURE_DESKTOP_EDITOR").is_some();
    let configured = env::var_os("FLTK_CONFIG");
    if configured.is_none() && env::var("HOST") != env::var("TARGET") {
        assert!(
            !required,
            "set FLTK_CONFIG and CXX for the target when cross-compiling the desktop editor"
        );
        return;
    }
    let config = configured.unwrap_or_else(|| OsString::from("fltk-config"));
    let version = match Command::new(&config).arg("--version").output() {
        Err(e) if !required && e.kind() == io::ErrorKind::NotFound => return,
        result => result.expect("the desktop editor requires FLTK 1.4+ and fltk-config"),
    };
    let version = String::from_utf8_lossy(&version.stdout);
    let mut numbers = version
        .trim()
        .split('.')
        .map(|s| s.parse::<u32>().unwrap_or(0));
    if (numbers.next().unwrap_or(0), numbers.next().unwrap_or(0)) < (1, 4) {
        assert!(!required, "the desktop editor requires FLTK 1.4 or later");
        return;
    }
    let flags = |option| {
        let output = Command::new(&config)
            .arg(option)
            .output()
            .expect("fltk-config");
        assert!(output.status.success(), "fltk-config {option} failed");
        String::from_utf8(output.stdout).expect("FLTK flags must be UTF-8")
    };
    let object = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("risp-view.o");
    let apple = env::var("CARGO_CFG_TARGET_VENDOR").as_deref() == Ok("apple");
    let status = Command::new(env::var_os("CXX").unwrap_or_else(|| "c++".into()))
        .args(flags("--cxxflags").split_whitespace())
        .args(if apple {
            &["-x", "objective-c++"][..]
        } else {
            &[]
        })
        .args(["-std=c++17", "-O2", "-c", "editor/view.cpp", "-o"])
        .arg(&object)
        .status()
        .expect("the desktop editor needs a C++17 compiler");
    assert!(
        status.success(),
        "could not compile the native editor widgets"
    );
    println!("cargo:rustc-link-arg-bin=risp={}", object.display());
    for flag in flags("--ldstaticflags").split_whitespace() {
        if apple && flag == "-pthread" {
            continue; // Darwin provides pthreads in libSystem.
        }
        println!("cargo:rustc-link-arg-bin=risp={flag}");
    }
    let cpp = if apple { "c++" } else { "stdc++" };
    println!("cargo:rustc-link-arg-bin=risp=-l{cpp}");
    println!("cargo:rustc-cfg=risp_desktop");
}
