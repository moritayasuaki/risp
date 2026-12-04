//! Lower collection transformations to ordered loops using the module's callback ABI.
use super::*;
use risp_kernel::ListOp;

fn key_order(ty: &Type, a: &str, b: &str) -> String {
    match ty {
        // The portable F64 has one NaN representation. Native floating
        // operations can retain a NaN sign or payload, so canonicalize first.
        Type::F64 => format!(
            "numbers::Float::new(*{a}).value().total_cmp(&numbers::Float::new(*{b}).value())"
        ),
        Type::Symbol => format!("{a}.0.cmp({b}.0)"),
        _ => format!("{a}.cmp({b})"),
    }
}

impl Emitter<'_> {
    pub(super) fn list_operation(&mut self, op: ListOp, args: &[Expr]) -> Result<String> {
        let input = self.expr(&args[0])?;
        if op == ListOp::Sort {
            let Type::List(key) = &args[0].ty else {
                return Err(invalid("missing sort key type"));
            };
            let cmp = key_order(key, "a", "b");
            return Ok(format!(
                "{{ let mut items = {input}; items.sort_by(|a,b| {cmp}); items }}"
            ));
        }
        let mut prefix = format!("let items = {input}; ");
        if op == ListOp::Fold {
            write!(prefix, "let mut acc = {}; ", self.expr(&args[1])?).unwrap();
        }
        let callback = args.last().expect("checked callback operand");
        write!(prefix, "let f = {}; ", self.expr(callback)?).unwrap();
        let (init, iteration, finish) = match op {
            ListOp::Fold => (
                "",
                format!(
                    "acc = {};",
                    self.call("f", vec!["acc".into(), "item".into()])
                ),
                "acc".to_owned(),
            ),
            ListOp::Map => (
                "let mut out = Vec::with_capacity(items.len()); ",
                format!("out.push({});", self.call("f", vec!["item".into()])),
                "out".into(),
            ),
            ListOp::Filter => (
                "let mut out = Vec::new(); ",
                format!(
                    "if {} {{ out.push(item); }}",
                    self.call("f", vec!["item.clone()".into()])
                ),
                "out".into(),
            ),
            ListOp::SortBy => {
                let Type::Fn(_, key) = &callback.ty else {
                    return Err(invalid("missing key function"));
                };
                let cmp = key_order(key, "a", "b");
                ("let mut out = Vec::with_capacity(items.len()); ",
                 format!("let key = {}; out.push((key, item));", self.call("f", vec!["item.clone()".into()])),
                 format!("out.sort_by(|(a,_),(b,_)| {cmp}); out.into_iter().map(|(_,item)| item).collect::<Vec<_>>()"))
            }
            ListOp::Sort => unreachable!(),
        };
        Ok(format!(
            "{{ {prefix}{init}for item in items {{ {iteration} }} {finish} }}"
        ))
    }
}
