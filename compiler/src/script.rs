//! Standalone script entry. Portable entry wrappers embed their arguments;
//! this wrapper obtains them afresh from the process on every run.
use super::*;

enum Arguments {
    Strings,
    Fixed(usize),
}

fn interface(message: impl Into<String>) -> Error {
    Error {
        kind: Kind::InterfaceError,
        offset: 0,
        message: message.into(),
    }
}

fn arguments(m: &Ready) -> Result<Arguments> {
    let main = m
        .functions()
        .get("main")
        .ok_or_else(|| interface("script needs a function named main"))?;
    let sig = &main.signature;
    let payload = match &sig.result {
        Type::Outcome(item) => item.as_ref(),
        plain => plain,
    };
    if !sig.generics.is_empty() || !matches!(payload, Type::Unit | Type::U32) {
        return Err(interface(
            "script main must be monomorphic and return Unit, U32, (Result Unit), or (Result U32)",
        ));
    }
    if sig.params.len() == 1 && sig.params[0].ty == Type::List(Box::new(Type::String)) {
        Ok(Arguments::Strings)
    } else if sig.params.iter().all(|p| p.ty == Type::String) {
        Ok(Arguments::Fixed(sig.params.len()))
    } else {
        Err(interface(
            "script main takes a (List String) or individual String arguments",
        ))
    }
}

pub fn script_arguments(m: &Ready, raw: Vec<String>) -> Result<Vec<Value>> {
    match arguments(m)? {
        Arguments::Strings => Ok(vec![Value::List(
            raw.into_iter().map(Value::String).collect(),
        )]),
        Arguments::Fixed(count) => {
            if raw.len() != count {
                return Err(interface(format!(
                    "main expects {count} arguments, got {}",
                    raw.len()
                )));
            }
            Ok(raw.into_iter().map(Value::String).collect())
        }
    }
}

pub fn emit_script(m: &Ready) -> Result<String> {
    let shape = arguments(m)?;
    let mut emitter = Emitter::new(m);
    let mut source = emitter.module(m)?;
    source.push_str("\nfn run() -> std::io::Result<u8> {\n");
    source.push_str(r#"    let args = std::env::args_os().skip(1).map(|arg| arg.into_string().map_err(|_|
        std::io::Error::new(std::io::ErrorKind::InvalidInput, "InterfaceError: arguments must be UTF-8")))
        .collect::<std::io::Result<Vec<String>>>()?;
"#);
    if emitter.host_io {
        append_process_host(&mut source, m, "main");
    }
    let actuals = match shape {
        Arguments::Strings => vec!["args".to_string()],
        Arguments::Fixed(count) => {
            writeln!(source, r#"    if args.len() != {count} {{
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput,
            format!("InterfaceError at byte 0: main expects {count} arguments, got {{}}", args.len())));
    }}"#).unwrap();
            let mut actuals = Vec::new();
            if count > 0 {
                source.push_str("    let mut words = args.into_iter();\n");
                for i in 0..count {
                    writeln!(
                        source,
                        "    let word{i} = words.next().expect(\"checked arity\");"
                    )
                    .unwrap();
                    actuals.push(format!("word{i}"));
                }
            }
            actuals
        }
    };
    let actuals = actuals
        .into_iter()
        .zip(&m.functions()["main"].signature.params)
        .map(|(v, p)| {
            if p.mode == Mode::Shared {
                format!("&{v}")
            } else {
                v
            }
        })
        .collect();
    let call = emitter.call(&emitter.item("main", &[])?, actuals);
    let result = &m.functions()["main"].signature.result;
    if let Type::Outcome(item) = result {
        let status = if **item == Type::U32 { "n as u8" } else { "0" };
        writeln!(source, "    match {call} {{ Ok(n) => Ok({status}), Err(msg) => Err(std::io::Error::other(msg)) }}\n}}").unwrap();
    } else if *result == Type::U32 {
        writeln!(source, "    Ok(({call}) as u8)\n}}").unwrap();
    } else {
        writeln!(source, "    {call};\n    Ok(0)\n}}").unwrap();
    }
    source.push_str(include_str!("script-main.in"));
    Ok(source)
}
