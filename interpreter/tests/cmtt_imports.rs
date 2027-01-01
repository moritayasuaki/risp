use risp_interpreter::{modules, Kind, Value};
use std::path::PathBuf;

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/cmtt")
        .join(name)
}

#[test]
fn linked_templates_and_residuals_share_aliases_and_visibility() {
    let path = fixture("runtime.risp");
    let input = modules::load_file(&path).unwrap();
    assert_eq!(input.analyze().unwrap(), ["answer"]);
    let ready = input.prepare().unwrap();
    assert_eq!(
        ready.emit_metadata().unwrap(),
        input.comparison_image().unwrap()
    );
    let saved = modules::load_stdin(ready.portable_residual())
        .unwrap()
        .prepare()
        .unwrap();
    for image in [ready, saved] {
        assert_eq!(image.public_names(), ["answer"]);
        assert_eq!(image.invoke("answer", &[], vec![]).unwrap(), Value::U32(42));
        assert_eq!(
            image.invoke("bump", &[], vec![]).unwrap_err().kind,
            Kind::InterfaceError
        );
    }
    let error = modules::load_restricted_file(&path).err().unwrap();
    assert!(error.message.contains("only embedded std/"), "{error}");
}

#[test]
fn ordinary_and_contextual_consumers_can_import_a_generated_library() {
    for consumer in [
        "(def answer () () U32 (get))",
        "(contextual (phases 1) (base) (emit answer () U32 (box () U32 (get))))",
    ] {
        let source = format!(
            "(import {:?} (answer as get))\n{consumer}",
            fixture("runtime.risp")
        );
        let input = modules::load_stdin(source).unwrap();
        assert_eq!(input.analyze().unwrap(), ["answer"]);
        let ready = input.prepare().unwrap();
        assert_eq!(ready.public_names(), ["answer"]);
        assert_eq!(ready.invoke("answer", &[], vec![]).unwrap(), Value::U32(42));
    }
    for hidden in ["bump", "__cm-package-0"] {
        let source = format!("(import {:?} {hidden})", fixture("runtime.risp"));
        let error = modules::load_stdin(source).err().unwrap();
        assert!(error.message.contains("does not export"), "{error}");
    }
}

#[test]
fn runtime_aliases_reserve_package_names_but_are_unavailable_to_generators() {
    let import = format!(
        "(import {:?} (plus-two as __cm-package-0))",
        fixture("math.risp")
    );
    let source = format!(
        "{import}\n(contextual (phases 1) (base)
        (emit answer () U32 (box () U32 (__cm-package-0 40))))"
    );
    let ready = modules::load_stdin(source).unwrap().prepare().unwrap();
    assert_eq!(ready.invoke("answer", &[], vec![]).unwrap(), Value::U32(42));
    assert!(!ready.residual().contains("(def __cm-package-0 "));
    let source =
        format!("{import}\n(staged 1 (base) (emit answer () U32 (lift U32 (__cm-package-0 40))))");
    assert!(modules::load_stdin(source)
        .and_then(|m| m.prepare())
        .is_err());
}

#[test]
fn linked_analysis_is_static_and_checks_discarded_code_at_original_offsets() {
    let import = format!("(import {:?} (plus-two as bump))", fixture("math.risp"));
    let source = format!(
        "{import}\n(staged 1 (base)
        (emit f () U32 (fold-u32 4294967295 (a (Code () U32) (lift U32 0)) a)))"
    );
    assert_eq!(
        modules::load_stdin(source).unwrap().analyze().unwrap(),
        ["f"]
    );

    let bad = format!(
        "{import}\n;; discarded branch\n(contextual (phases 1) (base (def label () () String \"雪\"))
        (emit answer () U32 (if #t (box () U32 (bump 40)) (box () U32 #f))))"
    );
    let expected = bad.find("#f").unwrap();
    let input = modules::load_stdin(bad).unwrap();
    for error in [input.analyze().unwrap_err(), input.prepare().unwrap_err()] {
        assert_eq!(error.kind, Kind::StaticError);
        assert_eq!(error.offset, expected, "{error}");
        let location = error.location.unwrap();
        assert_eq!(location.file, "<stdin>");
        assert_eq!(location.line, 4);
    }
}

#[test]
fn portable_ordinary_exports_include_views_and_effects_but_hide_private_families() {
    let source = "(export run Log get)
        (effect Log (record (String) Unit))
        (effect Secret (step (String) Unit))
        (view get (a) ((r (ref a U32))) (ref a U32) (project r))
        (def run () () U32 2)";
    let ready = modules::load_stdin(source.into())
        .unwrap()
        .prepare()
        .unwrap();
    assert_eq!(ready.public_names(), ["run"]);
    let portable = ready.portable_residual();
    assert!(portable.ends_with("(export Log get run)"), "{portable}");
    let reopened = modules::load_stdin(portable).unwrap().prepare().unwrap();
    assert_eq!(reopened.public_names(), ["run"]);
    assert!(reopened
        .portable_residual()
        .ends_with("(export Log get run)"));
}

#[test]
fn cli_describe_and_residual_preserve_the_same_interface_and_raw_is_explicit() {
    let run = |args: &[&str]| {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_risp"))
            .args(args)
            .arg(fixture("runtime.risp"))
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };

    let module = run(&["residual"]);
    let raw = run(&["residual", "--raw"]);
    assert_eq!(module, format!("{}(export answer)\n", raw));
    assert!(!raw.contains("(export "));
    let description = risp_kernel::formats::parse(&run(&["describe"])).unwrap();
    let (_, mut fields) = risp_kernel::formats::json_as_object(description);
    let (ok, text) = risp_kernel::formats::json_as_string(fields.remove("residual").unwrap());
    assert!(ok);
    assert_eq!(module, format!("{text}\n"));
    let saved = modules::load_stdin(text).unwrap().prepare().unwrap();
    assert_eq!(saved.public_names(), ["answer"]);
}
