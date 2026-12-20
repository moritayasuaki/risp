//! Standalone script entry. Portable entry wrappers embed their arguments;
//! this wrapper obtains them afresh from the process on every run.
use super::*;

enum Arguments {
    Strings,
    Fixed(usize),
}

fn interface(message: impl Into<String>) -> Error {
    Error::new(Kind::InterfaceError, 0, message)
}

fn arguments(m: &Ready) -> Result<Arguments> {
    let main = m
        .functions()
        .get("main")
        .ok_or_else(|| interface("script needs a function named main"))?;
    m.check_entry_effects("main")?;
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
    emit_entry(m, None)
}

/// A host operation in the linked module and its original source coordinates.
pub struct SourceSite {
    pub site: usize,
    pub file: String,
    pub offset: usize,
    pub line: usize,
    pub column: usize,
}

pub fn emit_restricted_script(m: &Ready, sites: &[SourceSite]) -> Result<String> {
    emit_entry(m, Some(sites))
}

fn append_reporter(source: &mut String, sites: &[SourceSite]) {
    source.push_str("\nmod risp_diagnostic {\n");
    source.push_str(include_str!("../../kernel/src/diagnostic_wire.rs"));
    source.push_str("\n}\nfn risp_denial(site: usize, reason: &str, json: bool) {\n let (offset, location) = match site {\n");
    for SourceSite {
        site,
        file,
        offset,
        line,
        column,
    } in sites
    {
        let file = rust_string(file);
        writeln!(
            source,
            "{site} => ({offset}, Some(({file}, {line}, {column}))),"
        )
        .unwrap();
    }
    source.push_str(
        "_ => (site, None),\n };\n risp_diagnostic::denial(offset, location, reason, json);\n}\n",
    );
}

fn emit_entry(m: &Ready, sites: Option<&[SourceSite]>) -> Result<String> {
    let shape = arguments(m)?;
    let mut emitter = Emitter::new(m);
    if sites.is_some() {
        emitter.host_io = true;
        emitter.restricted_sites = true;
    }
    let mut source = emitter.module(m)?;
    if let Some(sites) = sites {
        source.push_str(
            "\nextern crate risp_grants;\nuse risp_host as host_io;\nmod restricted_host {\n",
        );
        source.push_str(include_str!("../../kernel/src/restricted_host.rs"));
        source.push_str("\n}\n");
        append_reporter(&mut source, sites);
    }
    source.push_str("\nfn run() -> std::io::Result<u8> {\n");
    source.push_str(r#"    let args = std::env::args_os().skip(1).map(|arg| arg.into_string().map_err(|_|
        std::io::Error::new(std::io::ErrorKind::InvalidInput, "InterfaceError: arguments must be UTF-8")))
        .collect::<std::io::Result<Vec<String>>>()?;
"#);
    if sites.is_some() {
        source.push_str("    let options = risp_grants::Invocation::parse(args)?;\n    let args = options.args;\n");
    } else if emitter.host_io {
        append_process_host(&mut source, m, "main");
        emitter.start_control(&mut source);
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
    if sites.is_some() {
        source.push_str("    let mut restricted = restricted_host::RestrictedHost::with_once(&options.reads, &options.writes, &options.write_once, options.stderr)?;\n    let host = &mut restricted;\n");
        emitter.start_control(&mut source);
        source.push_str("    let result = (|| -> std::io::Result<Result<u8, String>> {\n");
        match result {
            Type::Outcome(inner) => {
                let status = if **inner == Type::U32 { "n as u8" } else { "0" };
                writeln!(source, "        Ok(({call}).map(|n| {status}))").unwrap();
            }
            Type::U32 => writeln!(source, "        Ok(Ok(({call}) as u8))").unwrap(),
            _ => writeln!(source, "        {call}; Ok(Ok(0))").unwrap(),
        }
        source.push_str(
            r#"    })();
    if let Some((site, reason)) = restricted.take_denial() {
        risp_denial(site, &reason, options.json);
        if result.is_err() { return Ok(1); }
    }
    match result? {
        Ok(status) => Ok(status),
        Err(message) if options.stderr => Err(std::io::Error::other(message)),
        Err(_) => Err(std::io::Error::other("script returned an error")),
    }
}
"#,
        );
    } else if let Type::Outcome(item) = result {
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
