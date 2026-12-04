use risp_compiler::{comparison_image, emit_module};
use risp_kernel::{prepare, HostIo, Value};
use std::{env, fs, path::Path, process::Command};

include!("support/pull_host.rs");

const PROGRAM: &str = r#"
(def array () ((p String) (out String)) Bool
  (begin (let r (Pair Bool (Pair Unit String)) (try-json-array-each p (writer out))) (field r 0)))
(def lines () ((p String) (out String)) Unit (ndjson-each p (writer out)))
(def csv () ((p String) (out String)) Unit
  (csv-each p (lambda ((row (List String))) Unit (write-file out (string-join row "|")))))
(def stop () ((p String) (out String)) Unit
  (json-array-each p (lambda ((j Json)) Bool (begin (write-file out (json-stringify j)) #f))))
(def writer () ((out String)) (Fn (Json) Unit)
  (lambda ((j Json)) Unit (write-file out (json-stringify j))))
(def try-csv () ((p String) (out String)) Bool
  (begin (let r (Pair Bool (Pair Unit String))
    (try-csv-each p (lambda ((row (List String))) Unit (write-file out (string-join row "|"))))) (field r 0)))
(def try-lines () ((p String) (out String)) Bool
  (begin (let r (Pair Bool (Pair Unit String)) (try-ndjson-each p (writer out))) (field r 0)))
(def poly () ((p String) (f (Fn (Json) Bool))) Unit (json-array-each p f))
"#;

fn build(src: &str, dir: &Path, name: &str, library: bool) -> std::path::PathBuf {
    let file = dir.join(format!("{name}.rs"));
    let bin = dir.join(name);
    fs::write(&file, src).unwrap();
    let mut cmd = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    if library {
        cmd.arg("--crate-type=lib");
    }
    let r = cmd
        .arg("--edition=2021")
        .arg(file)
        .arg("-o")
        .arg(&bin)
        .output()
        .unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    bin
}

#[test]
fn gated_input_prefix_failures_and_captured_callbacks_match_native() {
    let module = prepare(PROGRAM).unwrap();
    assert_eq!(
        module.effect_scheme("poly").unwrap().to_string(),
        "(read-file (row 1))"
    );
    assert_eq!(
        module.effect_scheme("array").unwrap().to_string(),
        "(read-file write-file)"
    );
    assert_eq!(module.effect_scheme("writer").unwrap().to_string(), "()");
    assert_eq!(
        module.effect_scheme_at("writer", 1).unwrap().to_string(),
        "(write-file)"
    );
    let mut functions: Vec<_> = module.functions().iter().collect();
    functions.sort_by_key(|(_, f)| f.body.offset);
    let mut harness = String::new();
    for (function, input, path, status, written) in [
        (
            "array",
            "array",
            "saved",
            "true",
            vec![r#"{"k":[2,",]",{"s":"a\"b"}]}"#, "\"雪\""],
        ),
        (
            "lines",
            "lines",
            "saved",
            "unit",
            vec!["1", r#"{"x":true}"#],
        ),
        (
            "csv",
            "csv",
            "saved",
            "unit",
            vec!["a,b|c\"d\ne", "", "end|"],
        ),
        ("try-csv", "bad-csv", "saved", "false", vec!["ok"]),
        ("try-lines", "bad-lines", "saved", "false", vec!["42"]),
        ("try-lines", "bad-utf8", "saved", "false", vec!["42"]),
        ("array", "empty-array", "saved", "true", vec![]),
        ("array", "trailing-comma", "saved", "false", vec!["1"]),
        ("array", "unclosed", "saved", "false", vec!["1"]),
        ("array", "malformed", "saved", "false", vec!["1"]),
        ("array", "suffix", "saved", "false", vec!["1"]),
        ("stop", "suffix", "saved", "unit", vec!["1"]),
        ("array", "missing", "saved", "false", vec![]),
        (
            "array",
            "array",
            "fail",
            "callback-error",
            vec![r#"{"k":[2,",]",{"s":"a\"b"}]}"#],
        ),
    ] {
        let index = functions
            .iter()
            .position(|(name, _)| name.as_str() == function)
            .unwrap();
        let mut h = PullHost::default();
        let args = vec![Value::String(input.into()), Value::String(path.into())];
        let result = module.invoke_with_host(function, &[], args, None, &mut h);
        let native_result = if status == "callback-error" {
            let error = result.unwrap_err();
            assert_eq!(error.message, "write-file: write failed");
            format!(
                "assert_eq!(result.unwrap_err().to_string(), {:?});",
                format!("HostError at byte {}: {}", error.offset, error.message)
            )
        } else if status == "unit" {
            assert_eq!(result.unwrap(), Value::Unit);
            "result.unwrap();".into()
        } else {
            assert_eq!(result.unwrap(), Value::Bool(status == "true"));
            format!("assert_eq!(result.unwrap(), {status});")
        };
        let closes = usize::from(input != "missing");
        assert_eq!(h.closes.get(), closes);
        let actual: Vec<_> = h
            .writes
            .iter()
            .map(|(p, v)| {
                assert_eq!(p, path);
                v.as_str()
            })
            .collect();
        assert_eq!(actual, written);
        harness.push_str(&format!(r#"{{
            let mut h=PullHost::default();
            let result=super::g{index}({input:?}.into(), {path:?}.into(), &mut h);
            {native_result}
            assert_eq!(h.closes.get(), {closes});
            let expected: &[&str] = &{written:?};
            assert_eq!(h.writes.iter().map(|(p,s)| {{ assert_eq!(p,{path:?}); s.as_str() }}).collect::<Vec<_>>(), expected);
        }}
        "#));
    }
    let dir = env::temp_dir().join(format!("risp-streaming-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    build(&comparison_image(PROGRAM).unwrap(), &dir, "meta", true);
    let rust = format!("{}\nmod fixture {{ use super::HostIo; {}\npub fn run() {{ {} }} }}\nfn main() {{ fixture::run() }}",
        emit_module(&module).unwrap(), include_str!("support/pull_host.rs"), harness);
    let exe = build(&rust, &dir, "native", false);
    let result = Command::new(exe).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
