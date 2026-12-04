//! Run the same higher-order traversals against both host ABIs and the independent type image.
use risp_compiler::{comparison_image, emit_script};
use risp_kernel::{prepare, HostIo, Value};
use std::{fs, io, path::Path, process::Command};

const FIXTURE: &str = r#"
(def make () ((tag String)) (Fn (String) String)
  (begin (eprint "make") (lambda ((s String)) String
     (begin (eprint (string-concat tag s)) (string-concat s "")))))
(def keep () ((s String)) Bool
  (begin (eprint (string-concat "filter " s)) (string-contains s "-")))
(def key () ((s String)) Bool
  (begin (eprint (string-concat "key " s)) (string-contains s "late")))
(def append () ((acc String) (s String)) String
  (begin (eprint (string-concat "fold " s)) (string-concat acc (string-concat "/" s))))
(def pipeline () ((items (List String))) String
  (list-fold (list-sort-by (list-filter (list-map items (make "map ")) (fn-val keep)) (fn-val key))
             (begin (eprint "seed") "start") (fn-val append)))
(def poly-map () ((xs (List String)) (f (Fn (String) String))) (List String) (list-map xs f))
(def poly-filter () ((xs (List String)) (f (Fn (String) Bool))) (List String) (list-filter xs f))
(def poly-fold () ((xs (List String)) (s String) (f (Fn (String String) String))) String (list-fold xs s f))
(def poly-sort () ((xs (List String)) (f (Fn (String) I64))) (List String) (list-sort-by xs f))
(def poly-factory () ((xs (List String)) (f (Fn (String) (Fn (String) Unit)))) (List (Fn (String) Unit))
  (list-map xs f))
(def visit-saved () ((fs (List (Fn (String) Unit))) (s String)) (List Unit)
  (list-map fs (lambda ((f (Fn (String) Unit))) Unit (invoke f s))))
(def talk () ((s String)) Unit (print s))
(def quiet () ((s String)) Unit (unit))
(def advance () ((acc (Fn (String) Unit)) (s String)) (Fn (String) Unit)
  (begin (drop (invoke acc s)) (fn-val talk)))
(def fold-calls () () (Fn (String) Unit)
  (list-fold (list String "one" "two") (fn-val quiet) (fn-val advance)))
(def may-fail () ((s String)) String
  (begin (eprint (string-concat s "")) (if (string-equal s "bad") (read-file "/no-such-risp-collection-test-file") s)))
(def main () ((mode String)) Unit
  (if (string-equal mode "empty") (print (pipeline (list String)))
  (if (string-equal mode "failure")
     (print (string-join (list-map (list String "first" "bad" "last") (fn-val may-fail)) ","))
  (if (string-equal mode "fold") (invoke (fold-calls) "end")
     (print (pipeline (list String "late-a" "omit" "early-b" "late-c" "early-d")))))))
"#;

#[derive(Default)]
struct Outputs {
    out: String,
    err: String,
}

impl HostIo for Outputs {
    fn print(&mut self, s: &str) -> io::Result<()> {
        self.out.push_str(s);
        self.out.push('\n');
        Ok(())
    }
    fn eprint(&mut self, s: &str) -> io::Result<()> {
        self.err.push_str(s);
        self.err.push('\n');
        Ok(())
    }
    fn read_file(&mut self, path: &str) -> io::Result<String> {
        fs::read_to_string(path)
    }
    fn read_line(&mut self) -> io::Result<String> {
        unreachable!()
    }
    fn write_file(&mut self, _: &str, _: &str) -> io::Result<()> {
        unreachable!()
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        unreachable!()
    }
}

fn compile(dir: &Path, rust: &str, name: &str, library: bool) -> std::path::PathBuf {
    let file = dir.join(format!("{name}.rs"));
    fs::write(&file, rust).unwrap();
    let binary = dir.join(name);
    let mut cmd = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    if library {
        cmd.arg("--crate-type=lib");
    }
    let output = cmd
        .args(["--edition=2021", "-Awarnings"])
        .arg(&file)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    binary
}

#[test]
fn ordered_callbacks_failures_and_staged_effects_match_native() {
    let module = prepare(FIXTURE).unwrap();
    for (n, effect) in [
        ("poly-map", "((row 1))"),
        ("poly-filter", "((row 1))"),
        ("poly-sort", "((row 1))"),
        ("poly-fold", "((row 2))"),
        ("poly-factory", "((row 1))"),
        ("visit-saved", "((row 0))"),
        ("pipeline", "(eprint)"),
        ("fold-calls", "(print)"),
    ] {
        assert_eq!(module.effect_scheme(n).unwrap().to_string(), effect, "{n}");
    }
    assert_eq!(
        module
            .effect_scheme_at("poly-factory", 1)
            .unwrap()
            .to_string(),
        "((row 1 1))"
    );
    let dir = std::env::temp_dir().join(format!("risp-list-ops-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    compile(&dir, &comparison_image(FIXTURE).unwrap(), "meta", true);
    let native = compile(&dir, &emit_script(&module).unwrap(), "script", false);
    for (arg, out, err, success) in [
        ("empty","start\n","make\nseed\n",true),
        ("full","start/early-b/early-d/late-a/late-c\n",
         "make\nmap late-a\nmap omit\nmap early-b\nmap late-c\nmap early-d\nfilter late-a\nfilter omit\nfilter early-b\nfilter late-c\nfilter early-d\nkey late-a\nkey early-b\nkey late-c\nkey early-d\nseed\nfold early-b\nfold early-d\nfold late-a\nfold late-c\n",true),
        ("fold","two\nend\n","",true),
        ("failure","","first\nbad\n",false),
    ] {
        let mut actual = Outputs::default();
        let result=module.invoke_with_host("main",&[],vec![Value::String(arg.into())],None,&mut actual);
        assert_eq!((actual.out.as_str(),actual.err.as_str(),result.is_ok()),(out,err,success),"{arg}");
        let reply=Command::new(&native).arg(arg).output().unwrap();
        assert_eq!(reply.status.success(),success);
        assert_eq!(reply.stdout,out.as_bytes());
        let expected = match result { Ok(_) => err.to_owned(), Err(error) => format!("{err}{error}\n") };
        assert_eq!(String::from_utf8(reply.stderr).unwrap(),expected,"{arg}");
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn sort_scalars_and_owned_generic_inputs() {
    let source = r#"
(def id ((T)) ((x T)) T x)
(def map-id ((T)) ((xs (List T))) (List T) (list-map xs (fn-val id T)))
(def all () () (List String)
 (begin (let xs (List String) (list String "雪" "" "a" "a"))
        (let sorted (List String) ((inst map-id String) (list-sort xs)))
        (list-push sorted (format-u32 (list-len xs)))))
(def fp () () (List F64)
   (list-sort (list F64 (f64-div -0.0 0.0) 0.0 (f64-div -1.0 0.0) -0.0 (f64-div 1.0 0.0))))
(def symbols () () (List Symbol) (list-sort (list Symbol (symbol z) (symbol a))))
(def date-sort () ((xs (List Date))) (List Date) (list-sort xs))
(def main () () Unit
  (begin (print (string-join (all) "|"))
         (print (string-join (list-map (fp) (lambda ((x F64)) String (format-f64 x))) "|"))))
"#;
    let m = prepare(source).unwrap();
    let mut h = Outputs::default();
    m.invoke_with_host("main", &[], vec![], None, &mut h)
        .unwrap();
    assert_eq!(h.out, "|a|a|雪|4\n-inf|-0|0|inf|NaN\n");
    let dir = std::env::temp_dir().join(format!("risp-sort-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    compile(&dir, &comparison_image(source).unwrap(), "meta", true);
    let exe = compile(&dir, &emit_script(&m).unwrap(), "sort", false);
    assert_eq!(Command::new(exe).output().unwrap().stdout, h.out.as_bytes());
    fs::remove_dir_all(dir).unwrap();
    for expr in [
        "(list-filter xs (lambda ((x U32)) U32 x))",
        "(list-sort-by xs (lambda ((x U32)) Json (json-null)))",
        "(list-fold xs #t (lambda ((a Bool) (x U32)) U32 x))",
        "(list-sort (list (List U32) xs))",
    ] {
        assert!(
            prepare(&format!(
                "(def bad () ((xs (List U32))) Unit (begin (drop {expr}) (unit)))"
            ))
            .is_err(),
            "{expr}"
        );
    }
}

#[test]
fn pure_callable_abi_and_date_sort() {
    let source = r#"
(def reduce () ((prefix String) (dates (List Date))) String
  (list-fold (list-map (list-sort dates) (lambda ((d Date)) String (date-format d))) ""
    (lambda ((out String) (s String)) String (string-concat out (string-concat prefix s)))))
(def run () () String
  (begin (let later (Pair Bool Date) (date-parse "2024-03-01"))
         (let earlier (Pair Bool Date) (date-parse "2024-02-29"))
         (reduce "|" (list Date (field later 1) (field earlier 1) (field later 1)))))
"#;
    let module = prepare(source).unwrap();
    let expected = "|2024-02-29|2024-03-01|2024-03-01";
    assert_eq!(module.effect_scheme("run").unwrap().to_string(), "()");
    assert_eq!(
        module.invoke("run", &[], vec![]).unwrap(),
        Value::String(expected.into())
    );
    let dir = std::env::temp_dir().join(format!("risp-list-pure-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let native = compile(
        &dir,
        &risp_compiler::emit_call(&module, "run", &[], &[]).unwrap(),
        "pure",
        false,
    );
    let output = Command::new(native).output().unwrap();
    assert!(output.status.success());
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        format!("(string \"{expected}\")\n")
    );
    fs::remove_dir_all(dir).unwrap();
}
