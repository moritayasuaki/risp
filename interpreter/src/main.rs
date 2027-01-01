mod editor;

// Only dedicated editor children enable the allocator's limit.
#[cfg(any(target_os = "macos", target_os = "linux"))]
#[global_allocator]
static ALLOCATOR: risp_interpreter::repl::isolation::Budget =
    risp_interpreter::repl::isolation::Budget;

// The editor supplies a private snapshot. Close it and seal this worker
// before decoding, parsing, staging or executing any of its contents.
fn restricted_source(snapshot: &str) -> Result<String, Box<dyn Error>> {
    const MAX: u64 = 8 * 1024 * 1024;
    let mut bytes = Vec::new();
    std::fs::File::open(snapshot)?
        .take(MAX + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() > MAX as usize {
        return Err("Restricted source exceeds 8 MiB".into());
    }
    // SAFETY: this is a fresh, single-threaded worker. The snapshot has
    // closed, so no Rust objects own descriptors beyond stdin/out/err.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    let isolation = unsafe { risp_interpreter::repl::isolation::enter() };
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    let isolation: io::Result<()> = Err(io::Error::other("unsupported operating system"));
    if let Err(error) = isolation {
        eprintln!("Restricted worker unavailable · {error}");
        std::process::exit(risp_interpreter::repl::limits::ISOLATION_EXIT);
    }
    Ok(String::from_utf8(bytes)?)
}

use risp_interpreter::{diagnostic::json_string, host, modules, ProcessHost, Value};
use std::{
    env,
    error::Error,
    io::{self, Read, Write},
    path::Path,
};
const USAGE:&str="risp FILE [ARG...]\nrisp run FILE -- [ARG...]\nrisp emit-script FILE\nrisp build FILE [-o EXECUTABLE]\nrisp edit [FILE]\nrisp repl\nrisp test [FILE|DIRECTORY ...]\nrisp tasks [ARG...]  (run ./tasks.risp in a trusted project)\nrisp pkg init|search|add|sync|list|pack|publish [ARGS...]\nrisp check [--json] FILE\nrisp restricted FILE [--read PATH] [--write PATH] [--write-once PATH] [--stderr] [--json] -- [ARG...]\nrisp build-restricted FILE [-o EXECUTABLE]\nrisp residual [--raw] FILE\nrisp analyze|describe|origins|metadata|flow-graphs|certificate|control-certificate FILE\nrisp prove [--json] PROGRAM CONTRACT.lf\nrisp effects FILE NAME [--stage N]\nrisp run|trace FILE NAME [--type TYPE]... [--steps N] [--trap-int] [--trap-term] [HOST_VALUE]...\nrisp emit FILE [NAME [--type TYPE]... [HOST_VALUE]...]\nUse - as FILE to read source from stdin.";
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
    // Finder starts the local app without CLI arguments. The same executable
    // still handles explicit REPL arguments for isolated editor children.
    #[cfg(target_os = "macos")]
    if argv.peek().is_none() && env::current_exe()?.file_name() == Some("risp-editor".as_ref()) {
        return editor::launch(None);
    }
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
    if first == "edit" {
        let file = argv.next();
        if argv.next().is_some() {
            return Err("usage: risp edit [FILE]".into());
        }
        return editor::launch(file.as_deref());
    }
    if first == "repl" {
        match argv.collect::<Vec<_>>().as_slice() {
            [] => risp_interpreter::repl::run()?,
            [flag, document, snapshot] if flag == "--editor-buffer" => {
                risp_interpreter::repl::run_editor(
                    Path::new(document),
                    restricted_source(snapshot)?,
                )?;
            }
            [flag, document, snapshot] if flag == "--trusted-editor-buffer" => {
                risp_interpreter::repl::run_trusted_editor(
                    Path::new(document),
                    Path::new(snapshot),
                )?;
            }
            [flag, document, snapshot] if flag == "--check-editor-buffer" => {
                let report = risp_interpreter::repl::review::check_editor(
                    Path::new(document),
                    restricted_source(snapshot)?,
                )?;
                print!("{report}");
            }
            [flag, document, snapshot, mode, cursor] if flag == "--inspect-editor-buffer" => {
                let report = risp_interpreter::repl::review::inspect_editor(
                    Path::new(document),
                    restricted_source(snapshot)?,
                    mode,
                    cursor.parse()?,
                )?;
                print!("{report}");
            }
            _ => return Err("usage: risp repl".into()),
        }
        return Ok(0);
    }
    if first == "test" {
        return risp_interpreter::test_runner::run(&argv.collect::<Vec<_>>());
    }
    if first == "prove" {
        let args = argv.collect::<Vec<_>>();
        let (program, contract, json) = match args.as_slice() {
            [prog, spec] => (prog, spec, false),
            [flag, prog, spec] if flag == "--json" => (prog, spec, true),
            _ => return Err("usage: risp prove [--json] PROGRAM CONTRACT.lf".into()),
        };
        return match modules::prove_file(Path::new(program), Path::new(contract)) {
            Ok(names) => {
                if json {
                    let names = names
                        .iter()
                        .map(|n| json_string(n))
                        .collect::<Vec<_>>()
                        .join(",");
                    println!(r#"{{"version":1,"ok":true,"theorems":[{names}]}}"#);
                } else {
                    println!("Proved ({})", names.join(" "));
                }
                Ok(0)
            }
            Err(e) if json => {
                println!("{}", risp_interpreter::diagnostic::json(&e));
                Ok(1)
            }
            Err(e) => Err(e.into()),
        };
    }
    if first == "check" && argv.clone().any(|a| a == "--json") {
        let args = argv.collect::<Vec<_>>();
        let file = match args.as_slice() {
            [flag, file] if flag == "--json" && file != "--json" => file,
            [file, flag] if flag == "--json" && file != "--json" => file,
            _ => return Err("usage: risp check --json FILE".into()),
        };
        let input = if file == "-" {
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes)?;
            modules::load_stdin_bytes(bytes)
        } else {
            modules::load_file(Path::new(file))
        };
        return match input.and_then(|input| input.prepare()) {
            Ok(_) => {
                println!(r#"{{"version":1,"ok":true}}"#);
                Ok(0)
            }
            Err(error) => {
                println!("{}", risp_interpreter::diagnostic::json(&error));
                Ok(1)
            }
        };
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
            | "control-certificate"
            | "effects"
            | "run"
            | "trace"
            | "emit"
            | "build"
            | "build-restricted"
            | "restricted"
            | "emit-script"
    );
    // Task definitions are ordinary project code. Only use this directory.
    let (op, file) = if first == "tasks" {
        if !Path::new("tasks.risp").is_file() {
            return Err("risp tasks: no tasks.risp in the current directory".into());
        }
        ("script".to_owned(), "tasks.risp".to_owned())
    } else if command {
        (first, argv.next().ok_or(USAGE)?)
    } else {
        ("script".to_owned(), first)
    };
    let raw = op == "residual" && file == "--raw";
    let file = if raw { argv.next().ok_or(USAGE)? } else { file };
    let input = if matches!(op.as_str(), "restricted" | "build-restricted") {
        modules::load_restricted_file(Path::new(&file))?
    } else if op == "script" && file == risp_kernel::SQLITE_REQUEST {
        modules::load_stdin(include_str!("../../stdlib/sqlite-request.risp").to_owned())?
    } else if file == "-" {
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
        print!("{}", input.comparison_image()?);
        return Ok(0);
    }
    let ready = input.prepare()?;
    if op == "build" || op == "build-restricted" {
        let path = Path::new(&file);
        let output: std::path::PathBuf = match argv.next().as_deref() {
            None if file != "-" => {
                let mut name = path.file_stem().ok_or("missing script name")?.to_owned();
                name.push(std::env::consts::EXE_SUFFIX);
                name.into()
            }
            Some("-o") if argv.len() == 1 => argv.next().unwrap().into(),
            _ => return Err(format!("usage: risp {op} FILE [-o EXECUTABLE]").into()),
        };
        if op == "build-restricted" {
            risp_interpreter::build::restricted_executable(&ready, path, &output, &input)?;
        } else {
            risp_interpreter::build::executable(&ready, path, &output)?;
        }
        return Ok(0);
    }
    if op == "restricted" {
        let invocation = risp_grants::Invocation::parse(argv)?;
        let args = ready.script_arguments(invocation.args)?;
        let mut host = risp_kernel::RestrictedHost::with_once(
            &invocation.reads,
            &invocation.writes,
            &invocation.write_once,
            invocation.stderr,
        )?;
        let result = ready.invoke_with_host("main", &[], args, None, &mut host);
        if let Some((site, reason)) = host.take_denial() {
            risp_interpreter::diagnostic::report_denial(&input, site, &reason, invocation.json);
            // A hard host failure has just been reported. Checked I/O can
            // recover, in which case the script still chooses its exit status.
            if result
                .as_ref()
                .is_err_and(|e| e.kind == risp_interpreter::Kind::HostError)
            {
                return Ok(1);
            }
        }
        let value = result.map_err(|e| input.locate(e))?;
        return match value {
            Value::Failure(message) if invocation.stderr => Err(message.into()),
            Value::Failure(_) => Err("script returned an error".into()),
            Value::Success(value) => script_exit(*value),
            plain => script_exit(plain),
        };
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
        return script_exit(status);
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
        ("control-certificate", None) => print!("{}", ready.control_certificate()),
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
                json_string(&ready.portable_residual()),
                origins_json(&ready)
            );
        }
        ("residual", None) if raw => println!("{}", ready.residual()),
        ("residual", None) => println!("{}", ready.portable_residual()),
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
fn script_exit(value: Value) -> Result<u8, Box<dyn Error>> {
    match value {
        Value::Unit => Ok(0),
        Value::U32(status) => Ok(status as u8),
        _ => Err("InterfaceError: invalid script exit value".into()),
    }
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
