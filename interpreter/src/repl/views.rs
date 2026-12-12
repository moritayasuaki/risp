//! Read-only projections of the ordinary reader's syntax trees. Every leaf uses
//! its original source span. No linking, preparation or invocation takes place.
use risp_kernel::{Node, Tree};
use std::fmt::{self, Write};

// Stop walking as soon as the review pane's budget is exhausted. Leave room
// for the truncation footer and any enclosing worker diagnostic.
const MAX_REPORT: usize = 255 * 1024;

struct Page<'a> {
    source: &'a str,
    text: String,
}

impl Write for Page<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if text.len() > MAX_REPORT - self.text.len() {
            return Err(fmt::Error);
        }
        self.text.push_str(text);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum View {
    Blocks,
    Indent,
    Math,
    Category,
}

/// The editor owns folding and selection. Text reports cover the whole draft.
pub fn render(
    source: &str,
    mode: &str,
    _cursor: usize,
) -> Result<String, Box<dyn std::error::Error>> {
    let (view, title) = match mode {
        "blocks" => (View::Blocks, "Blocks · nested forms"),
        "indent" => (View::Indent, "Indent · ▾ opens a list"),
        "math" => (View::Math, "Math · formulas"),
        "category" => (View::Category, "Category · composition and products"),
        _ => return Err("Unknown expression view".into()),
    };
    if source.len() > 1024 * 1024 {
        return Err("Expression views support up to 1 MiB of source.".into());
    }
    let source = crate::modules::mask_shebang(source.to_owned());
    let forms = risp_kernel::read(&source).map_err(|e| {
        let mut report = crate::diagnostic::annotate(e, "<draft>", &source).to_string();
        if report.len() > MAX_REPORT {
            let mut end = MAX_REPORT;
            while !report.is_char_boundary(end) {
                end -= 1;
            }
            report.truncate(end);
            report.push('…');
        }
        report
    })?;
    let mut page = Page {
        source: &source,
        text: format!("{title}\n\n"),
    };
    if forms.is_empty() {
        page.text.push_str("No forms in this draft.\n");
    } else if page.render(&forms, view).is_err() {
        page.text
            .push_str("\n… View truncated. Try a smaller module.\n");
    }
    Ok(page.text)
}

impl Page<'_> {
    fn render(&mut self, forms: &[Tree], view: View) -> fmt::Result {
        for form in forms {
            match view {
                View::Blocks | View::Indent => self.block(form, 0, matches!(view, View::Blocks))?,
                View::Math | View::Category => {
                    self.expression(form, matches!(view, View::Category))?;
                    self.write_str("\n\n")?;
                }
            }
        }
        Ok(())
    }

    fn leaf(&mut self, t: &Tree) -> fmt::Result {
        self.write_str(&self.source[t.start..t.end])
    }

    fn block(&mut self, node: &Tree, depth: usize, framed: bool) -> fmt::Result {
        let margin = if framed { "│  " } else { "  " }.repeat(depth);
        self.write_str(&margin)?;
        match &node.node {
            Node::List(items) if items.is_empty() => self.write_str("[]\n"),
            Node::List(items) => {
                self.write_str(if framed { "╭─" } else { "▾" })?;
                let children = if let Ok((head, args)) = node.form() {
                    write!(self, " {head}")?;
                    args
                } else {
                    items.as_slice()
                };
                self.write_char('\n')?;
                for child in children {
                    self.block(child, depth + 1, framed)?;
                }
                if framed {
                    writeln!(self, "{margin}╰─")?;
                }
                Ok(())
            }
            _ => {
                self.leaf(node)?;
                self.write_char('\n')
            }
        }
    }

    fn separated(&mut self, items: &[Tree], separator: &str, diagram: bool) -> fmt::Result {
        for (i, item) in items.iter().enumerate() {
            if i != 0 {
                self.write_str(separator)?;
            }
            self.expression(item, diagram)?;
        }
        Ok(())
    }

    fn variable(&mut self, t: &Tree, diagram: bool) -> fmt::Result {
        if let (false, Node::Atom(s)) = (diagram, &t.node) {
            if let [letter @ b'a'..=b'z'] = *s.as_bytes() {
                let alphabet = "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧";
                if let Some(glyph) = alphabet.chars().nth(usize::from(letter - b'a')) {
                    return self.write_char(glyph);
                }
            }
        }
        self.leaf(t)
    }

    fn parameters(&mut self, params: &Tree, diagram: bool) -> fmt::Result {
        let Ok(rows) = params.list() else {
            return self.leaf(params);
        };
        self.write_char('(')?;
        for (i, row) in rows.iter().enumerate() {
            if i != 0 {
                self.write_str(", ")?;
            }
            if let Ok([name, ty]) = row.list() {
                self.variable(name, diagram)?;
                self.write_str(" ∈ ")?;
                self.signature_type(ty)?;
            } else {
                self.leaf(row)?;
            }
        }
        self.write_char(')')
    }

    fn signature_type(&mut self, ty: &Tree) -> fmt::Result {
        let Ok(("Fn", [domain, result])) = ty.form() else {
            return self.leaf(ty);
        };
        let Ok(args) = domain.list() else {
            return self.leaf(ty);
        };
        self.write_char('(')?;
        if args.is_empty() {
            self.write_str("()")?;
        }
        for (i, arg) in args.iter().enumerate() {
            if i != 0 {
                self.write_str(", ")?;
            }
            self.signature_type(arg)?;
        }
        self.write_str(" → ")?;
        self.signature_type(result)?;
        self.write_char(')')
    }

    fn expression(&mut self, t: &Tree, diagram: bool) -> fmt::Result {
        let Node::List(items) = &t.node else {
            return self.variable(t, diagram);
        };
        match t.form() {
            Ok(("quote" | "symbol", _)) => self.leaf(t),
            Ok(("def", [name, generics, params, result, body])) => {
                self.leaf(name)?;
                if !matches!(&generics.node, Node::List(g) if g.is_empty()) {
                    self.leaf(generics)?;
                }
                self.parameters(params, diagram)?;
                self.write_str(" → ")?;
                self.signature_type(result)?;
                self.write_str(if diagram {
                    "\n  │\n  └─ "
                } else {
                    "\n  ≔ "
                })?;
                self.expression(body, diagram)
            }
            Ok(("lambda", [params, result, body])) => {
                self.write_str("λ")?;
                self.parameters(params, diagram)?;
                self.write_str(" → ")?;
                self.signature_type(result)?;
                self.write_str(" . ")?;
                self.expression(body, diagram)
            }
            Ok(("begin", statements)) => {
                self.write_char('⟦')?;
                self.separated(statements, " ▷ ", diagram)?;
                self.write_char('⟧')
            }
            Ok((op, args)) if diagram => self.arrow(op, args),
            Ok((op @ ("add" | "string-concat" | "symbol-equal" | "string-equal"), [a, b])) => {
                let symbol = match op {
                    "add" => " + ",
                    "string-concat" => " ⧺ ",
                    _ => " = ",
                };
                self.write_char('(')?;
                self.expression(a, false)?;
                self.write_str(symbol)?;
                self.expression(b, false)?;
                self.write_char(')')
            }
            Ok(("is-zero", [x])) => {
                self.write_char('(')?;
                self.expression(x, false)?;
                self.write_str(" = 0)")
            }
            Ok(("pair", pair @ [_, _])) => {
                self.write_char('⟨')?;
                self.separated(pair, ", ", false)?;
                self.write_char('⟩')
            }
            Ok((head, args)) => {
                write!(self, "{head}(")?;
                self.separated(args, ", ", false)?;
                self.write_char(')')
            }
            Err(_) => {
                self.write_char('[')?;
                self.separated(items, ", ", diagram)?;
                self.write_char(']')
            }
        }
    }

    fn arrow(&mut self, op: &str, args: &[Tree]) -> fmt::Result {
        match (op, args) {
            ("if", [condition, yes, no]) => {
                self.expression(condition, true)?;
                self.write_str(" ─→ {#t ↦ ")?;
                self.expression(yes, true)?;
                self.write_str(" | #f ↦ ")?;
                self.expression(no, true)?;
                return self.write_char('}');
            }
            (_, []) => self.write_char('∗')?,
            (_, [a]) => self.expression(a, true)?,
            _ => {
                self.write_char('⟨')?;
                self.separated(args, ", ", true)?;
                self.write_char('⟩')?;
            }
        }
        write!(self, " ─→ {op}")
    }
}
