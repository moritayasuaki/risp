//! Compile the linked script to an executable, including native services when used.
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn scratch(parent: &Path) -> io::Result<Scratch> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    for i in 0..1024 {
        let path = parent.join(format!(".risp-build-{}-{i}", std::process::id()));
        match builder.create(&path) {
            Ok(()) => return Ok(Scratch(path)),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::other("could not reserve a build directory"))
}
fn compile(cmd: &mut Command) -> io::Result<()> {
    let output = cmd.output()?;
    if output.status.success() {
        Ok(())
    } else {
        Err(io::Error::other(
            String::from_utf8_lossy(&output.stderr).into_owned(),
        ))
    }
}
pub fn executable(
    ready: &crate::Ready,
    source: &Path,
    destination: &Path,
) -> Result<(), Box<dyn std::error::Error>> {
    build(ready, source, destination, None)
}

pub fn restricted_executable(
    ready: &crate::Ready,
    source: &Path,
    destination: &Path,
    input: &crate::modules::LoadedSource,
) -> Result<(), Box<dyn std::error::Error>> {
    let sites = crate::diagnostic::native_sites(input)?;
    build(ready, source, destination, Some(&sites))
}

fn build(
    ready: &crate::Ready,
    source: &Path,
    destination: &Path,
    restricted_sites: Option<&[risp_compiler::SourceSite]>,
) -> Result<(), Box<dyn std::error::Error>> {
    if destination.exists() && source.canonicalize().ok() == destination.canonicalize().ok() {
        return Err("the executable and input file must have different paths".into());
    }
    let emitted = if let Some(sites) = restricted_sites {
        ready.public_call("main")?;
        risp_compiler::emit_restricted_script(&ready.core, sites)?
    } else {
        ready.emit_script()?
    };
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let scratch = scratch(parent)?;
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let main = scratch.0.join("program.rs");
    let binary = scratch.0.join("program");
    fs::write(&main, emitted)?;
    let mut cmd = Command::new(&rustc);
    cmd.args([
        "--edition=2024",
        "-C",
        "opt-level=2",
        "--crate-name",
        "risp_program",
    ])
    .arg(&main)
    .arg("-o")
    .arg(&binary);
    if restricted_sites.is_some() {
        let library = scratch.0.join("librisp_grants.rlib");
        for (name, content) in [
            ("grants.rs", include_str!("../../grants/src/lib.rs")),
            ("unix.rs", include_str!("../../grants/src/unix.rs")),
            (
                "invocation.rs",
                include_str!("../../grants/src/invocation.rs"),
            ),
        ] {
            fs::write(scratch.0.join(name), content)?;
        }
        compile(
            Command::new(&rustc)
                .args([
                    "--edition=2021",
                    "--crate-type=rlib",
                    "--crate-name",
                    "risp_grants",
                ])
                .arg(scratch.0.join("grants.rs"))
                .arg("-o")
                .arg(&library),
        )?;
        let mut dependency = std::ffi::OsString::from("risp_grants=");
        dependency.push(library);
        cmd.arg("--extern").arg(dependency);
    }
    if ready
        .core
        .uses_script_library(risp_kernel::ScriptLibrary::Services)
    {
        let lib = scratch.0.join("services.rs");
        let rlib = scratch.0.join("librisp_services.rlib");
        // Use the installed compiler for both crates so the installed Risp CLI is relocatable.
        // Keep the same sources as Cargo uses for the interpreter's trusted service boundary.
        fs::write(
            &lib,
            include_str!("../../services/src/lib.rs")
                .replace("../../kernel/src/formats.rs", "formats.rs"),
        )?;
        for (name, text) in [
            ("formats.rs", include_str!("../../kernel/src/formats.rs")),
            ("http.rs", include_str!("../../services/src/http.rs")),
            ("sqlite.rs", include_str!("../../services/src/sqlite.rs")),
        ] {
            fs::write(scratch.0.join(name), text)?;
        }
        compile(
            Command::new(&rustc)
                .args([
                    "--crate-type=rlib",
                    "--crate-name",
                    "risp_services",
                    "--edition=2021",
                    "-C",
                    "opt-level=2",
                ])
                .arg(lib)
                .arg("-o")
                .arg(&rlib),
        )?;
        let mut dependency = std::ffi::OsString::from("risp_services=");
        dependency.push(&rlib);
        cmd.args(["--cfg", "feature=\"native-services\"", "--extern"])
            .arg(dependency);
    }
    compile(&mut cmd)?;
    fs::rename(binary, destination)?;
    Ok(())
}
