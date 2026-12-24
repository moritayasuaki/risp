//! Static review of the unsaved document. This process has no interactions
//! loop and never invokes a top-level expression. Build the complete report
//! before publishing it so that a late error cannot leave a success message.
use super::{editor_source, form_parts, host, validate_binding, Access, Result, Value};
use std::{fmt::Write, path::Path};

/// Union concrete operations only. Each argument index belongs to its own
/// signature, so callback dependencies must stay scoped to the owning row.
#[derive(Default)]
struct Overview {
    effects: crate::EffectScheme,
    open: bool,
}

impl Overview {
    fn include(&mut self, ready: &crate::Ready) -> Result<()> {
        for (name, fun) in ready.core.functions() {
            for stage in 0..=fun.signature.result.callback_depth() {
                let row = ready
                    .core
                    .effect_scheme_at(name, stage)
                    .ok_or("missing effect row")?;
                self.effects.operations.extend(&row.operations);
                self.effects.custom.extend(row.custom.iter().cloned());
                self.open |= !row.parameters.is_empty() || !row.returned_parameters.is_empty();
            }
        }
        Ok(())
    }
}

pub fn check_editor(document: &Path, snapshot: String) -> Result<String> {
    let snapshot = crate::modules::mask_shebang(snapshot);
    let modules = crate::modules::editor_dependencies(&snapshot)
        .map_err(|e| crate::diagnostic::annotate(e, &document.to_string_lossy(), &snapshot))?;
    let (summary, details) =
        check_effects(document, snapshot).map_err(|e| format!("{e}\n\n{modules}"))?;
    Ok(format!(
        "Checked · No expressions run\n\n{summary}\n\n{modules}\n{details}"
    ))
}

fn check_effects(document: &Path, snapshot: String) -> Result<(String, String)> {
    let (mut session, ready, source, expressions) =
        editor_source(document, snapshot, Access::Console)?;
    // Include private definitions, imported helpers and lifted closures.
    let mut all = Overview::default();
    all.include(&ready)?;
    let mut top = crate::EffectScheme::default();
    let mut report = String::new();
    for (name, sig) in ready.signatures() {
        let params = sig
            .params
            .iter()
            .map(|p| {
                let mode = match p.mode {
                    risp_kernel::Mode::Owned => "",
                    risp_kernel::Mode::Mut => "mut ",
                    risp_kernel::Mode::Shared => "shared ",
                };
                format!("{mode}{} {}", p.name, host::encode_type(&p.ty))
            })
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            report,
            "\n{name} ({params}) → {}",
            host::encode_type(&sig.result)
        )?;
        writeln!(report, "  Effects  {}", ready.effect_scheme(name)?)?;
        for stage in 1..=sig.result.callback_depth() {
            writeln!(
                report,
                "  Stage {stage}  {}",
                ready.effect_scheme_at(name, stage)?
            )?;
        }
    }
    if !expressions.is_empty() {
        report.push_str("\nTop-level forms\n");
    }
    for t in expressions {
        let line = source[..t.start].bytes().filter(|b| *b == b'\n').count() + 1;
        let mut check = || -> Result<()> {
            let (expr, binding) = form_parts(&t, &source)?;
            let (probe, entry, ty) = session.probe(
                &source[expr.start..expr.end],
                Some((document, &source, expr.start)),
            )?;
            let spelling = host::encode_type(&ty);
            validate_binding(&ty, &binding)?;
            // The initial probe drops its operand. Check an expression that
            // returns a function again with the inferred result type so its
            // invocation rows remain available without calling the function.
            let depth = ty.callback_depth();
            let probe = if depth > 0 {
                let wrapped = session.wrap(&entry, &spelling, &source[expr.start..expr.end]);
                session.access.prepare(None, wrapped)?
            } else {
                probe
            };
            all.include(&probe)?;
            let row = probe.effect_scheme(&entry)?;
            top.operations.extend(&row.operations);
            top.custom.extend(row.custom.iter().cloned());
            if let Some((name, _)) = binding {
                writeln!(report, "  {line}  {name} · {spelling}  {row}")?;
                // probe reads only the parameter types. No value is evaluated.
                session.bindings.insert(name, (ty, Value::Unit));
            } else {
                writeln!(report, "  {line}  {spelling}  {row}")?;
            }
            for stage in 1..=depth {
                writeln!(
                    report,
                    "    Stage {stage}  {}",
                    probe.effect_scheme_at(&entry, stage)?
                )?;
            }
            Ok(())
        };
        check().map_err(|e| -> Box<dyn std::error::Error> {
            if e.downcast_ref::<crate::Error>()
                .is_some_and(|err| err.location.is_some())
            {
                e
            } else {
                format!("{}:{line}: {e}", document.display()).into()
            }
        })?;
    }
    let mut summary = format!("Whole program  {}", all.effects);
    if all.open {
        summary.push_str("\n+ callback rows, scoped per function");
    }
    write!(summary, "\nTop-level only  {top}")?;
    Ok((summary, report))
}

pub fn inspect_editor(
    document: &Path,
    source: String,
    mode: &str,
    cursor: usize,
) -> Result<String> {
    match mode {
        "modules" => Ok(crate::modules::editor_dependencies(
            &crate::modules::mask_shebang(source),
        )?),
        "stages" => {
            let (_, ready, source, _) = editor_source(document, source, Access::Console)?;
            let mut report = String::new();
            for t in risp_kernel::read(&source)? {
                if matches!(t.form(), Ok(("staged", _))) {
                    report.push_str(&crate::stage::inspect(&t)?);
                }
            }
            if report.is_empty() {
                report.push_str("No staged envelope in this draft.\n");
            }
            report.push_str("\nResidual definitions\n\n");
            let text = ready.residual();
            let mut end = (256 * 1024usize)
                .saturating_sub(report.len() + 100)
                .min(text.len());
            while !text.is_char_boundary(end) {
                end -= 1;
            }
            report.push_str(&text[..end]);
            if end < text.len() {
                report.push_str("\n… Residual truncated. Check a smaller module.");
            }
            Ok(report)
        }
        "definition" | "explain" => {
            let symbol = super::symbols::lookup(&source, cursor)?;
            let range = match (symbol.start, symbol.end) {
                (Some(a), Some(b)) if mode == "definition" => format!("JUMP {a} {b}"),
                _ => "-".to_string(),
            };
            Ok(format!("{range}\n{}", symbol.explanation))
        }
        _ => super::views::render(&source, mode, cursor),
    }
}
