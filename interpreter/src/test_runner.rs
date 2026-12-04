//! Project tests are ordinary public functions checked and run by the script interpreter.
use crate::{modules, packages, ProcessHost, Type, Value};
use std::collections::BTreeSet;
use std::error::Error;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const HELP: &str = "risp test [FILE|DIRECTORY ...]
Run public zero-argument test-* functions returning Bool or (Result Unit).
With no paths, discover .risp files under the project's tests directory.";

fn discover(path: &Path, files: &mut BTreeSet<PathBuf>) -> Result<()> {
    let metadata = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if metadata.is_file() && path.extension() == Some(OsStr::new("risp")) {
        files.insert(path.canonicalize()?);
        return Ok(());
    }
    if !metadata.is_dir() {
        return Err(format!(
            "expected a .risp file or test directory: {}",
            path.display()
        )
        .into());
    }
    let mut dirs = vec![path.to_owned()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let entry = entry?;
            // A symlinked subdirectory can lead back to the project or out of it.
            let kind = entry.file_type()?;
            let item = entry.path();
            if kind.is_dir() {
                dirs.push(item);
            } else if kind.is_file() && item.extension() == Some(OsStr::new("risp")) {
                files.insert(item.canonicalize()?);
            }
        }
    }
    Ok(())
}

pub fn run(args: &[String]) -> Result<u8> {
    if matches!(args, [arg] if arg == "--help" || arg == "-h") {
        println!("{HELP}");
        return Ok(0);
    }
    let cwd = std::env::current_dir()?.canonicalize()?;
    let mut files = BTreeSet::new();
    if args.is_empty() {
        let root = packages::project(&cwd).unwrap_or_else(|_| cwd.clone());
        let tests = root.join("tests");
        if !tests.exists() {
            return Err(
                format!("no tests found. Add a .risp file under {}", tests.display()).into(),
            );
        }
        discover(&tests, &mut files)?;
    }
    for arg in args {
        let path = Path::new(arg);
        let tests = path.join("tests");
        if path.join("risp.pkg").is_file() {
            discover(&tests, &mut files)?;
        } else {
            discover(path, &mut files)?;
        }
    }
    let mut passed = 0;
    let mut failed = 0;
    for file in files {
        let label = file.strip_prefix(&cwd).unwrap_or(&file).display();
        let loaded = modules::load_file(&file).and_then(|input| Ok((input.prepare()?, input)));
        let (ready, input) = match loaded {
            Ok(loaded) => loaded,
            Err(error) => {
                eprintln!("FAIL {label}\n{error}");
                failed += 1;
                continue;
            }
        };
        let mut tests = ready
            .signatures()
            .filter(|(name, _)| name.starts_with("test-"))
            .collect::<Vec<_>>();
        tests.sort_by_key(|(name, _)| *name);
        for (name, sig) in tests {
            let valid_result = sig.result == Type::Bool
                || matches!(&sig.result, Type::Outcome(inner) if **inner == Type::Unit);
            let outcome = if !sig.generics.is_empty() || !sig.params.is_empty() || !valid_result {
                Err("expected a zero-argument test returning Bool or (Result Unit)".to_owned())
            } else {
                match ready.invoke_with_host(name, &[], vec![], None, &mut ProcessHost::default()) {
                    Ok(Value::Bool(true) | Value::Success(_)) => Ok(()),
                    Ok(Value::Bool(false)) => Err("returned #f".to_owned()),
                    Ok(Value::Failure(message)) => Err(message),
                    Ok(_) => unreachable!("validated test result type"),
                    Err(error) => Err(input.locate(error).to_string()),
                }
            };
            match outcome {
                Ok(()) => {
                    println!("PASS {label}::{name}");
                    passed += 1;
                }
                Err(reason) => {
                    eprintln!("FAIL {label}::{name}\n{reason}");
                    failed += 1;
                }
            }
        }
    }
    if passed == 0 && failed == 0 {
        return Err("no tests found. Define a public test-* function in a .risp file.".into());
    }
    println!("{passed} passed, {failed} failed");
    Ok(u8::from(failed != 0))
}
