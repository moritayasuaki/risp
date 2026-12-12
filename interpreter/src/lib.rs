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
    residual: String,
    metadata_source: Option<String>,
    origins: Vec<Origin>,
}

fn split_module(input: &str) -> Result<(Vec<Tree>, Vec<Tree>)> {
    let (blocks, items): (Vec<Tree>, Vec<Tree>) = read(input)?
        .into_iter()
        .partition(|t| matches!(t.form(), Ok(("lf", _))));
    if items.len() > 1 {
        if let Some(t) = items.iter().find(|t| matches!(t.form(), Ok(("staged", _)))) {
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
    let (_, items) = split_module(input)?;
    if let [t] = items.as_slice() {
        if matches!(t.form(), Ok(("staged", _))) {
            return Ok(stage::check(t)?.public);
        }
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
pub fn prepare(input: &str) -> Result<Ready> {
    let (blocks, items) = split_module(input)?;
    let staged = matches!(
        items.first().and_then(|t| t.form().ok()),
        Some(("staged", _))
    );
    let (core, public, residual, metadata, origins) = if staged {
        let image = stage::check(&items[0])?.build()?;
        let residual = tree::source(&image.residual);
        (
            risp_kernel::prepare_trees(&image.residual)?,
            image.public,
            residual,
            Some(input.to_owned()),
            image.origins,
        )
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
        (core, public, residual, None, item_origins(&items)?)
    };
    lf::check(&blocks, &core, &public)?;
    Ok(Ready {
        core,
        public,
        residual,
        metadata_source: metadata,
        origins,
    })
}

impl Ready {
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
    pub fn residual(&self) -> &str {
        &self.residual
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
