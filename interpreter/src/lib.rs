//! Whole-module preparation and portable calls for Draft 0.9.
pub mod build;
pub mod diagnostic;
pub mod host;
mod lf;
pub mod modules;
pub mod packages;
pub mod repl;
mod stage;
pub mod test_runner;
mod tree;
use risp_kernel::{read, Tree};
pub use risp_kernel::{
    Datum, EffectScheme, Error, HostEffect, HostIo, Kind, ProcessHost, Result, TraceEvent, Type,
    Value,
};

/// A checked program, including its source-level visibility after generation.
#[derive(Debug)]
pub struct Ready {
    core: risp_kernel::Ready,
    public: Vec<String>,
    // A linked ordinary module can export views and effects as well as
    // functions. They are importable but are never callable entry points.
    module_exports: Option<Vec<String>>,
    residual: String,
    // REPL probes retain the original import scope instead of re-importing
    // the already flattened dependencies of a generated module.
    pub(crate) unlinked_residual: Option<String>,
    metadata_source: Option<String>,
    stage_report: Option<String>,
    origins: Vec<Origin>,
}

fn envelope(tree: &Tree) -> bool {
    matches!(tree.form(), Ok(("staged" | "contextual", _)))
}

fn split_module(input: &str) -> Result<(Vec<Tree>, Vec<Tree>)> {
    let (blocks, items): (Vec<Tree>, Vec<Tree>) = read(input)?
        .into_iter()
        .partition(|t| matches!(t.form(), Ok(("lf", _))));
    if items.len() > 1 {
        if let Some(t) = items.iter().find(|t| envelope(t)) {
            return Err(tree::error(
                t,
                Kind::FrontError,
                "staged envelope mixed with other items",
            ));
        }
    }
    Ok((blocks, items))
}

/// Check all written executable bodies without evaluating generators or replaying proofs.
pub fn analyze(input: &str) -> Result<Vec<String>> {
    let (blocks, items) = split_module(input)?;
    if items.first().is_some_and(envelope) {
        return stage::analyze(input, &items[0], &blocks);
    }
    Ok(risp_kernel::prepare_trees(&items)?.public_names().to_vec())
}

#[derive(Clone, Debug)]
pub struct Origin {
    pub name: String,
    pub kind: &'static str,
    pub start: usize,
    pub end: usize,
    pub calls: Vec<(String, usize, usize)>,
}
impl Origin {
    fn new(name: &str, kind: &'static str, t: &Tree) -> Self {
        Self {
            name: name.into(),
            kind,
            start: t.start,
            end: t.end,
            calls: vec![],
        }
    }
}
fn item_origins(items: &[Tree]) -> Result<Vec<Origin>> {
    items
        .iter()
        .map(|t| {
            let (_, parts) = t.form()?;
            let name = parts
                .first()
                .ok_or_else(|| tree::error(t, Kind::FrontError, "missing name"))?
                .atom()?;
            Ok(Origin::new(name, "base", t))
        })
        .collect()
}
/// Compile-only comparison uses written templates, including rejected
/// programs. CMTT normalizes the envelope without executing its generators.
pub fn comparison_image(input: &str) -> Result<String> {
    let (blocks, items) = split_module(input)?;
    if items.first().is_some_and(envelope) {
        risp_compiler::comparison_image(&stage::written(input, &items[0], &blocks)?)
    } else {
        risp_compiler::comparison_image(input)
    }
}

pub fn prepare(input: &str) -> Result<Ready> {
    let (blocks, items) = split_module(input)?;
    let ready = if items.first().is_some_and(envelope) {
        let image = stage::prepare(input, &items[0], &blocks)?;
        let core = risp_kernel::prepare_trees(&image.residual)?;
        if !image
            .public
            .iter()
            .all(|n| core.functions().contains_key(n))
        {
            return Err(Error::new(
                Kind::HostError,
                0,
                "invalid CMTT public interface",
            ));
        }
        Ready {
            core,
            public: image.public,
            residual: tree::source(&image.residual),
            module_exports: None,
            unlinked_residual: None,
            metadata_source: Some(image.metadata),
            stage_report: Some(image.report),
            origins: image.origins,
        }
    } else {
        // Mask proof blocks so ordinary source diagnostics retain byte offsets.
        let mut erased = input.as_bytes().to_vec();
        for b in &blocks {
            for x in &mut erased[b.start..b.end] {
                if *x != b'\n' {
                    *x = b' '
                }
            }
        }
        let residual = String::from_utf8(erased).expect("masked whole UTF-8 source spans");
        let core = risp_kernel::prepare_trees(&items)?;
        let public = core.public_names().to_vec();
        Ready {
            core,
            public,
            residual,
            module_exports: None,
            unlinked_residual: None,
            metadata_source: None,
            stage_report: None,
            origins: item_origins(&items)?,
        }
    };
    lf::check(&blocks, &ready.core, &ready.public)?;
    Ok(ready)
}

impl Ready {
    /// Recorded in the same evaluation as the executable and its origins.
    pub(crate) fn stage_report(&self) -> Option<&str> {
        self.stage_report.as_deref()
    }

    /// Check a separate, assumption-free LF contract against the prepared public functions.
    pub fn prove_contract(&self, source: &str) -> Result<Vec<String>> {
        lf::contract(source, &self.core, &self.public)
    }

    /// Resource-use projection of the resolved program for independent Lean checking.
    pub fn control_certificate(&self) -> String {
        self.core.control_certificate()
    }
    /// Checked residual function graphs for independent ownership verification.
    pub fn typing_certificate(&self) -> String {
        self.core.typing_certificate()
    }
    pub fn try_typing_certificate(&self) -> Result<String> {
        self.core.try_typing_certificate()
    }
    pub fn flow_graphs(&self) -> String {
        let graphs = self
            .core
            .functions()
            .values()
            .map(|f| f.flow_graph_json())
            .collect::<Vec<_>>();
        format!("[{}]", graphs.join(","))
    }
    pub fn public_names(&self) -> &[String] {
        &self.public
    }
    pub fn signatures(&self) -> impl Iterator<Item = (&str, &risp_kernel::Signature)> {
        self.public
            .iter()
            .map(|name| (name.as_str(), &self.core.functions()[name].signature))
    }
    pub fn origins(&self) -> &[Origin] {
        &self.origins
    }
    /// Raw kernel input for verification tools. It has no export filter.
    pub fn residual(&self) -> &str {
        &self.residual
    }
    /// A module which can be read back without making linked definitions
    /// or generated packages callable through the public interface.
    pub fn portable_residual(&self) -> String {
        let exports = match &self.module_exports {
            Some(names) => names,
            None if self.stage_report.is_some() => &self.public,
            None => return self.residual.clone(),
        };
        let mut text = self.residual.clone();
        text.push_str("\n(export");
        for name in exports {
            text.push(' ');
            text.push_str(name);
        }
        text.push(')');
        text
    }

    fn public_call(&self, name: &str) -> Result<()> {
        if self.public.iter().any(|s| s == name) {
            Ok(())
        } else {
            Err(Error::new(Kind::InterfaceError, 0, format!("unknown public function {name}")))
        }
    }
    /// Includes effects reachable through helper functions and dynamic call targets.
    pub fn may_perform_io(&self, name: &str) -> bool {
        self.core.may_perform_io(name)
    }
    pub fn suppresses_unit_return(&self, name: &str, types: &[Type]) -> bool {
        self.core.suppresses_unit_return(name, types)
    }
    /// The conservative set of host requests reachable from a public entry point.
    pub fn host_effects(&self, name: &str) -> Result<&std::collections::BTreeSet<HostEffect>> {
        self.public_call(name)?;
        Ok(self
            .core
            .host_effects(name)
            .expect("prepared public function"))
    }
    /// The inferred effect row with variables indexed by public argument position.
    pub fn effect_scheme(&self, name: &str) -> Result<&EffectScheme> {
        self.effect_scheme_at(name, 0)
    }
    /// Query one step of a returned callback chain, starting with the entry invocation.
    pub fn effect_scheme_at(&self, name: &str, stage: usize) -> Result<&EffectScheme> {
        self.public_call(name)?;
        self.core
            .effect_scheme_at(name, stage)
            .ok_or_else(|| Error::new(Kind::InterfaceError, 0, format!("stage {stage} exceeds the callback result depth of {name}")))
    }
    /// Invoke using streams, filesystem and interrupt delivery supplied by the embedder.
    pub fn invoke_with_host(
        &self,
        name: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: Option<usize>,
        host: &mut dyn HostIo,
    ) -> Result<Value> {
        self.public_call(name)?;
        self.core.invoke_with_host(name, types, args, steps, host)
    }
    pub fn invoke_traced_with_host(
        &self,
        name: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: usize,
        trace: &mut Vec<TraceEvent>,
        host: &mut dyn HostIo,
    ) -> Result<Value> {
        self.public_call(name)?;
        self.core
            .invoke_traced_with_host(name, types, args, steps, trace, host)
    }
    pub fn invoke(&self, name: &str, types: &[Type], args: Vec<Value>) -> Result<Value> {
        self.public_call(name)?;
        self.core.invoke(name, types, args)
    }
    pub fn invoke_bounded(
        &self,
        name: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: usize,
    ) -> Result<Value> {
        self.public_call(name)?;
        self.core.invoke_bounded(name, types, args, steps)
    }
    pub fn invoke_traced(
        &self,
        name: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: usize,
        trace: &mut Vec<TraceEvent>,
    ) -> Result<Value> {
        self.public_call(name)?;
        self.core.invoke_traced(name, types, args, steps, trace)
    }
    pub fn script_arguments(&self, args: Vec<String>) -> Result<Vec<Value>> {
        self.public_call("main")?;
        risp_compiler::script_arguments(&self.core, args)
    }

    pub fn emit_script(&self) -> Result<String> {
        self.public_call("main")?;
        risp_compiler::emit_script(&self.core)
    }

    pub fn emit_call(&self, name: &str, types: &[Type], args: &[Value]) -> Result<String> {
        self.public_call(name)?;
        risp_compiler::emit_call(&self.core, name, types, args)
    }
    pub fn emit_module(&self) -> Result<String> {
        risp_compiler::emit_module(&self.core)
    }
    pub fn emit_metadata(&self) -> Result<String> {
        // For ordinary modules the residual retains the source with LF blocks masked.
        let written = self.metadata_source.as_deref().unwrap_or(&self.residual);
        risp_compiler::comparison_image(written)
    }
}
