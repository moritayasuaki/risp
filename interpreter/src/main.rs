use risp_interpreter::{host, modules, ProcessHost, Value};
use std::{
    env,
    error::Error,
    io::{self, Read, Write},
    path::Path,
};
const USAGE:&str="risp FILE [ARG...]\nrisp run FILE -- [ARG...]\nrisp emit-script FILE\nrisp build FILE [-o EXECUTABLE]\nrisp repl\nrisp test [FILE|DIRECTORY ...]\nrisp pkg init|search|add|sync|list|pack|publish [ARGS...]\nrisp check|analyze|describe|origins|residual|metadata|flow-graphs|certificate FILE\nrisp effects FILE NAME [--stage N]\nrisp run|trace FILE NAME [--type TYPE]... [--steps N] [--trap-int] [--trap-term] [HOST_VALUE]...\nrisp emit FILE [NAME [--type TYPE]... [HOST_VALUE]...]\nUse - as FILE to read source from stdin.";
fn json_string(value: &str) -> String {
    use std::fmt::Write;
    let mut out = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' | '\\' => {
                out.push('\\');
                out.push(ch);
            }
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c < ' ' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
fn origins_json(ready: &risp_interpreter::Ready) -> String {
    // Every emitted string is a §2 identifier or an implementation tag.
    let rows = ready
        .origins()
        .iter()
        .map(|o| {
            let calls = o
                .calls
                .iter()
                .map(|(target, start, end)| {
                    format!(r#"{{"target":"{target}","start":{start},"end":{end}}}"#)
                })
                .collect::<Vec<_>>()
                .join(",");
            format!(
                r#"{{"name":"{}","kind":"{}","start":{},"end":{},"calls":[{}]}}"#,
                o.name, o.kind, o.start, o.end, calls
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    format!("[{rows}]")
}
fn run() -> Result<u8, Box<dyn Error>> {
    let args = env::args_os()
        .skip(1)
        .map(|a| {
            a.into_string()
                .map_err(|_| "InterfaceError: arguments must be UTF-8")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut argv = args.into_iter().peekable();
    let first = argv.next().ok_or(USAGE)?;
    if matches!(first.as_str(), "--help" | "-h") {
        println!("{USAGE}");
        return Ok(0);
    }
    if first == "pkg" {
        let message = risp_interpreter::packages::command(&argv.collect::<Vec<_>>())?;
        if !message.is_empty() {
            println!("{message}");
        }
        return Ok(0);
    }
    if first == "repl" {
        if argv.next().is_some() {
            return Err("usage: risp repl".into());
        }
        risp_interpreter::repl::run()?;
        return Ok(0);
    }
    if first == "test" {
        return risp_interpreter::test_runner::run(&argv.collect::<Vec<_>>());
    }
    let command = matches!(
        first.as_str(),
        "check"
            | "analyze"
            | "describe"
            | "origins"
            | "residual"
            | "metadata"
            | "flow-graphs"
            | "certificate"
            | "effects"
            | "run"
            | "trace"
            | "emit"
            | "build"
            | "emit-script"
    );
    let (op, file) = if command {
        (first, argv.next().ok_or(USAGE)?)
    } else {
        ("script".to_owned(), first)
    };
    let input = if file == "-" {
        let mut bytes = Vec::new();
        io::stdin().read_to_end(&mut bytes)?;
        modules::load_stdin_bytes(bytes)?
    } else {
        modules::load_file(Path::new(&file))?
    };
    if op == "analyze" && argv.len() == 0 {
        println!("Analyzed ({})", input.analyze()?.join(" "));
        return Ok(0);
    }
    if op == "metadata" && argv.len() == 0 {
        print!(
            "{}",
            risp_compiler::comparison_image(input.source()).map_err(|e| input.locate(e))?
        );
        return Ok(0);
    }
    let ready = input.prepare()?;
    if op == "build" {
        let path = Path::new(&file);
        let output: std::path::PathBuf = match argv.next().as_deref() {
            None if file != "-" => {
                let mut name = path.file_stem().ok_or("missing script name")?.to_owned();
                name.push(std::env::consts::EXE_SUFFIX);
                name.into()
            }
            Some("-o") if argv.len() == 1 => argv.next().unwrap().into(),
            _ => return Err("usage: risp build FILE [-o EXECUTABLE]".into()),
        };
        risp_interpreter::build::executable(&ready, path, &output)?;
        return Ok(0);
    }
    if op == "script"
        || (op == "run" && (argv.peek().is_none() || argv.peek().map(String::as_str) == Some("--")))
    {
        if op == "run" {
            argv.next();
        }
        let args = ready.script_arguments(argv.collect())?;
        let mut process = ProcessHost::default();
        if !ready
            .host_effects("main")?
            .contains(&risp_interpreter::HostEffect::RunPipeline)
        {
            process.allow_stdin_read_ahead();
        }
        let result = ready.invoke_with_host("main", &[], args, None, &mut process)?;
        let status = match result {
            Value::Success(value) => *value,
            Value::Failure(message) => return Err(message.into()),
            plain => plain,
        };
        return match status {
            Value::Unit => Ok(0),
            Value::U32(status) => Ok(status as u8),
            _ => Err("InterfaceError: invalid script exit value".into()),
        };
    }
    match (op.as_str(), argv.next()) {
        ("check", None) => println!("Ready ({})", ready.public_names().join(" ")),
        ("effects", Some(name)) => {
            let stage = match argv.next().as_deref() {
                None => 0,
                Some("--stage") if argv.len() == 1 => {
                    let raw = argv.next().ok_or(USAGE)?;
                    if !raw.bytes().all(|c| c.is_ascii_digit()) {
                        return Err("InterfaceError: expected a nonnegative decimal stage".into());
                    }
                    raw.parse::<usize>()
                        .map_err(|_| "InterfaceError: invalid stage")?
                }
                _ => return Err(USAGE.into()),
            };
            println!("{}", ready.effect_scheme_at(&name, stage)?);
        }
        ("certificate", None) => print!("{}", ready.try_typing_certificate()?),
        ("flow-graphs", None) => println!("{}", ready.flow_graphs()),
        ("origins", None) => println!("{}", origins_json(&ready)),
        ("describe", None) => {
            let names = ready
                .public_names()
                .iter()
                .map(|s| json_string(s))
                .collect::<Vec<_>>()
                .join(",");
            println!(
                r#"{{"status":"Ready","public":[{}],"residual":{},"origins":{}}}"#,
                names,
                json_string(ready.residual()),
                origins_json(&ready)
            );
        }
        ("residual", None) => println!("{}", ready.residual()),
        ("emit", None) => print!("{}", ready.emit_module()?),
        ("emit-script", None) => print!("{}", ready.emit_script()?),
        ("run" | "trace" | "emit", Some(name)) => {
            let mut types = vec![];
            let mut args = vec![];
            let mut steps = None;
            let mut trap_int = false;
            let mut trap_term = false;
            while let Some(a) = argv.next() {
                match a.as_str() {
                    "--trap-int" if op != "emit" && !trap_int => trap_int = true,
                    "--trap-term" if op != "emit" && !trap_term => trap_term = true,
                    "--type" => types.push(host::parse_type(
                        &argv.next().ok_or("InterfaceError: missing type argument")?,
                    )?),
                    "--steps" if op != "emit" && steps.is_none() => {
                        let raw = argv.next().ok_or("InterfaceError: missing step budget")?;
                        if raw.is_empty() || !raw.bytes().all(|c| c.is_ascii_digit()) {
                            return Err(
                                "InterfaceError: step budget must be a nonnegative decimal integer"
                                    .into(),
                            );
                        }
                        steps =
                            Some(raw.parse().map_err(|_| {
                                "Limit(interface): step budget exceeds host counter"
                            })?)
                    }
                    _ => args.push(host::parse_value(&a)?),
                }
            }
            if op == "emit" {
                print!("{}", ready.emit_call(&name, &types, &args)?);
                return Ok(0);
            }
            if trap_int {
                risp_signals::enable_interrupts()
                    .map_err(|e| format!("HostError: installing interrupt handler: {e}"))?;
            }
            if trap_term {
                risp_signals::enable_termination()
                    .map_err(|e| format!("HostError: installing termination handler: {e}"))?;
            }
            let mut process = if trap_int || trap_term {
                ProcessHost::with_signal_probe(risp_signals::take_interrupt)
            } else {
                ProcessHost::default()
            };
            if !ready
                .host_effects(&name)?
                .contains(&risp_interpreter::HostEffect::RunPipeline)
            {
                process.allow_stdin_read_ahead();
            }
            let effectful = ready.may_perform_io(&name);
            if op == "trace" {
                let mut events: Box<dyn Write> = if effectful {
                    Box::new(io::stderr())
                } else {
                    Box::new(io::stdout())
                };
                let type_names = types
                    .iter()
                    .map(host::encode_type)
                    .collect::<Vec<_>>()
                    .join(" ");
                let values = args
                    .iter()
                    .map(host::encode)
                    .collect::<Result<Vec<_>, _>>()?
                    .join(" ");
                writeln!(events, "(request {name} ({type_names}) ({values}))")?;
                let mut trace = Vec::new();
                let result = ready.invoke_traced_with_host(
                    &name,
                    &types,
                    args,
                    steps.unwrap_or(usize::MAX),
                    &mut trace,
                    &mut process,
                );
                for e in trace {
                    let path =
                        |p: &[usize]| p.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
                    writeln!(
                        events,
                        "(event {} {} {} {} ({}) ({}) {} {} {})",
                        e.activation,
                        e.function,
                        e.offset,
                        e.root,
                        path(&e.fields),
                        path(&e.children),
                        e.operation,
                        e.referent_tag,
                        e.retired_tag.unwrap_or("none")
                    )?;
                }
                writeln!(events, "(return {})", host::encode(&result?)?)?;
            } else {
                let result = ready.invoke_with_host(&name, &types, args, steps, &mut process)?;
                if !ready.suppresses_unit_return(&name, &types) {
                    let mut line = host::encode(&result)?.into_bytes();
                    line.push(b'\n');
                    let mut out = io::stdout().lock();
                    out.write_all(&line)
                        .and_then(|()| out.flush())
                        .map_err(|error| format!("HostError: writing return value: {error}"))?;
                }
            }
        }
        _ => return Err(USAGE.into()),
    }
    Ok(0)
}
fn main() -> std::process::ExitCode {
    match run() {
        Ok(status) => std::process::ExitCode::from(status),
        Err(e) => {
            let mut line = e.to_string().into_bytes();
            line.push(b'\n');
            let mut err = io::stderr().lock();
            let _ = err.write_all(&line).and_then(|()| err.flush());
            std::process::ExitCode::FAILURE
        }
    }
}
