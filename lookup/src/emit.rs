use crate::model::{validate_call, Datum, Expr, Program, Ty, Value};

/// Generate a stand-alone Rust executable for one public call on a checked module.
pub fn emit_call(program: &Program, entry: usize, args: &[Value]) -> Result<String, String> {
    validate_call(program, entry, args)?;
    let function = &program.funcs[entry];
    let actuals = args.iter().map(host_literal).collect::<Vec<_>>();

    let mut source = String::from(PRELUDE);
    for (id, variant) in program.variants.iter().enumerate() {
        let mut ctors = Vec::new();
        let mut displays = Vec::new();
        for (tag, (name, payload)) in variant.ctors.iter().enumerate() {
            match payload {
                None => {
                    ctors.push(format!("C{}", tag));
                    displays.push(format!("V{}::C{} => write!(out, \"({{}})\", {:?}),", id, tag, name));
                }
                Some(ty) => {
                    ctors.push(format!("C{}({})", tag, native_type(ty)));
                    displays.push(format!(
                        "V{}::C{}(v) => write!(out, \"({{}} {{}})\", {:?}, {}),",
                        id, tag, name, display_value(ty, "v")
                    ));
                }
            }
        }
        source.push_str(&format!(
            "\n#[derive(Clone, Copy)]\nenum V{} {{ {} }}\n\
             impl fmt::Display for V{} {{\n    \
             fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        \
             match *self {{\n            {}\n        }}\n    }}\n}}\n",
            id, ctors.join(", "), id, displays.join("\n            ")
        ));
    }

    for (id, def) in program.funcs.iter().enumerate() {
        let types = def.params.iter().map(|(_, ty)| ty.clone()).collect::<Vec<_>>();
        let signature = types.iter().enumerate()
            .map(|(i, ty)| format!("x{}: {}", i, native_type(ty)))
            .collect::<Vec<_>>().join(", ");
        let body = lower(program, &def.body, &types)?;
        source.push_str(&format!("\nfn g{}({}) -> {} {{\n    {}\n}}\n",
                                 id, signature, native_type(&def.ret), body.code));
    }
    source.push_str(&format!(
        "\nfn main() {{\n    let answer = g{}({});\n    println!(\"{{}}\", {});\n}}\n",
        entry, actuals.join(", "), display_value(&function.ret, "answer")
    ));
    Ok(source)
}

const PRELUDE: &str = r##"#![forbid(unsafe_code)]
#![allow(dead_code, unused_variables, unused_parens)]
use std::fmt;

enum D {
    Nil,
    Bool(bool),
    Num(u32),
    Sym(&'static str),
    Cons(Box<D>, Box<D>),
}

fn bool_text(value: bool) -> &'static str {
    if value { "#t" } else { "#f" }
}

impl fmt::Display for D {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            D::Nil => out.write_str("(nil)"),
            D::Bool(b) => write!(out, "(bool {})", bool_text(*b)),
            D::Num(n) => write!(out, "(num {})", n),
            D::Sym(s) => write!(out, "(sym {})", s),
            D::Cons(left, right) => write!(out, "(cons {} {})", left, right),
        }
    }
}
"##;

fn native_type(ty: &Ty) -> String {
    match ty {
        Ty::Word => "u32".into(),
        Ty::Bool => "bool".into(),
        Ty::Symbol => "&'static str".into(),
        Ty::Datum => "D".into(),
        Ty::Variant(id) => format!("V{}", id),
    }
}

fn display_value(ty: &Ty, var: &str) -> String {
    match ty {
        Ty::Bool => format!("bool_text({})", var),
        _ => var.to_owned(),
    }
}

fn datum_literal(datum: &Datum) -> String {
    match datum {
        Datum::Nil => "D::Nil".into(),
        Datum::Bool(b) => format!("D::Bool({})", b),
        Datum::Num(n) => format!("D::Num({}u32)", n),
        Datum::Sym(s) => format!("D::Sym({:?})", s),
        Datum::Cons(l, r) => format!("D::Cons(Box::new({}), Box::new({}))",
                                    datum_literal(l), datum_literal(r)),
    }
}

fn host_literal(value: &Value) -> String {
    match value {
        Value::Word(n) => format!("{}u32", n),
        Value::Bool(b) => b.to_string(),
        Value::Symbol(s) => format!("{:?}", s),
        Value::Datum(d) => datum_literal(d),
        Value::Variant(id, tag, None) => format!("V{}::C{}", id, tag),
        Value::Variant(id, tag, Some(arg)) => format!("V{}::C{}({})", id, tag, host_literal(arg)),
    }
}

struct Fragment {
    code: String,
    ty: Ty,
}

fn lower(program: &Program, expr: &Expr, env: &[Ty]) -> Result<Fragment, String> {
    let (code, ty) = match expr {
        Expr::Word(n) => (format!("{}u32", n), Ty::Word),
        Expr::Bool(b) => (b.to_string(), Ty::Bool),
        Expr::Sym(s) => (format!("{:?}", s), Ty::Symbol),
        Expr::Var(id) => {
            let ty = env.get(*id).ok_or("CompilerError: unknown local in checked program")?;
            (format!("x{}", id), ty.clone())
        }
        Expr::Call(id, args) => {
            let function = program.funcs.get(*id).ok_or("CompilerError: unknown call target")?;
            let mut values = Vec::new();
            for arg in args {
                values.push(lower(program, arg, env)?.code);
            }
            (format!("g{}({})", id, values.join(", ")), function.ret.clone())
        }
        Expr::If(guard, yes, no) => {
            let test = lower(program, guard, env)?;
            let then_arm = lower(program, yes, env)?;
            let else_arm = lower(program, no, env)?;
            (format!("if ({}) {{ {} }} else {{ {} }}", test.code, then_arm.code, else_arm.code),
             then_arm.ty)
        }
        Expr::SymEq(lhs, rhs) => {
            let left = lower(program, lhs, env)?;
            let right = lower(program, rhs, env)?;
            (format!("(({}) == ({}))", left.code, right.code), Ty::Bool)
        }
        Expr::Make(id, tag, arg) => {
            let mut ctor = format!("V{}::C{}", id, tag);
            if let Some(payload) = arg {
                ctor.push_str(&format!("({})", lower(program, payload, env)?.code));
            }
            (ctor, Ty::Variant(*id))
        }
        Expr::Case(subject, arms) => {
            let subject = lower(program, subject, env)?;
            let id = match subject.ty {
                Ty::Variant(id) => id,
                _ => return Err("CompilerError: variant case on a non-variant".into()),
            };
            let variant = program.variants.get(id).ok_or("CompilerError: unknown variant")?;
            if arms.len() != variant.ctors.len() {
                return Err("CompilerError: variant case has wrong number of arms".into());
            }
            let mut patterns = Vec::new();
            for (tag, (_, payload)) in variant.ctors.iter().enumerate() {
                let ctor = format!("V{}::C{}", id, tag);
                match payload {
                    Some(ty) => patterns.push((format!("{}(x{})", ctor, env.len()), vec![ty.clone()], "")),
                    None => patterns.push((ctor, vec![], "")),
                }
            }
            return lower_match(program, subject.code, arms, env, patterns);
        }
        Expr::DatumCase(subject, arms) => {
            let subject = lower(program, subject, env)?;
            let next = env.len();
            let unpack = format!("let x{} = *left; let x{} = *right; ", next, next + 1);
            let patterns = vec![
                ("D::Nil".into(), vec![], ""),
                (format!("D::Bool(x{})", next), vec![Ty::Bool], ""),
                (format!("D::Num(x{})", next), vec![Ty::Word], ""),
                (format!("D::Sym(x{})", next), vec![Ty::Symbol], ""),
                ("D::Cons(left, right)".into(), vec![Ty::Datum, Ty::Datum], unpack.as_str()),
            ];
            return lower_match(program, subject.code, arms, env, patterns);
        }
    };
    Ok(Fragment { code, ty })
}

fn lower_match(
    program: &Program, subject: String, arms: &[Expr], env: &[Ty],
    patterns: Vec<(String, Vec<Ty>, &str)>,
) -> Result<Fragment, String> {
    if arms.len() != patterns.len() {
        return Err("CompilerError: unexpected arm count in checked match".into());
    }
    let mut clauses = Vec::new();
    let mut result = None;
    for (arm, (pattern, binders, prefix)) in arms.iter().zip(patterns) {
        let mut locals = env.to_vec();
        locals.extend(binders);
        let value = lower(program, arm, &locals)?;
        result = Some(value.ty);
        clauses.push(format!("{} => {{ {}{} }},", pattern, prefix, value.code));
    }
    let ty = result.ok_or("CompilerError: empty case in checked program")?;
    // Evaluating to a local transfers the owned scrutinee even for an ignored payload.
    let code = format!("{{ let subject = {}; match subject {{ {} }} }}", subject, clauses.join(" "));
    Ok(Fragment { code, ty })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{eval, front};
    use std::{env, fs, io, path::Path, process::Command, time::SystemTime};

    fn run_emitted(source: &str, dir: &Path) -> io::Result<String> {
        let src = dir.join("image.rs");
        let exe = dir.join(format!("lookup{}", env::consts::EXE_SUFFIX));
        fs::write(&src, source)?;
        let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let compiled = Command::new(rustc).arg("--edition=2021")
            .arg(&src).arg("-o").arg(&exe).output()?;
        assert!(compiled.status.success(), "{}", String::from_utf8_lossy(&compiled.stderr));
        let result = Command::new(&exe).output()?;
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        Ok(String::from_utf8(result.stdout).expect("encoded host result is UTF-8"))
    }

    #[test]
    fn generated_lookup_agrees_with_interpreter_for_each_constructor() {
        let program = front::prepare(&[
            include_str!("../examples/app.risp").to_string(),
            include_str!("../examples/catalog.risp").to_string(),
        ]).expect("the example modules must prepare");
        let entry = program.public[&("app".to_string(), "lookup".to_string())];
        let row = Datum::Cons(Box::new(Datum::Sym("pear".into())), Box::new(Datum::Num(u32::MAX)));
        let table = Datum::Cons(Box::new(row), Box::new(Datum::Nil));

        let now = SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = env::temp_dir().join(format!("risp-lookup-{}-{}", std::process::id(), now));
        fs::create_dir(&dir).expect("create output directory for this comparison");
        for (key, expected) in [("pear", "(found 4294967295)"), ("apple", "(missing)")] {
            let args = vec![Value::Symbol(key.into()), Value::Datum(table.clone())];
            let source = emit_call(&program, entry, &args).expect("emit checked public call");
            let interpreted = eval::invoke(&program, entry, args).expect("interpret checked public call");
            assert_eq!(crate::model::encode(&program, &interpreted), expected);
            let native = run_emitted(&source, &dir).expect("compile and run the native comparison");
            assert_eq!(native.trim_end(), expected);
        }
        fs::remove_dir_all(dir).expect("remove the comparison artifacts");
    }
}
