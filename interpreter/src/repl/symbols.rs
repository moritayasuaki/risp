//! Read-only symbol navigation for an unsaved risp buffer.
use risp_kernel::{identifier, is_script_primitive, read, HostEffect, Node, Tree};

/// The definition's name span in UTF-8 bytes. Built-ins have no source span.
#[derive(Debug)]
pub struct Symbol {
    pub start: Option<usize>,
    pub end: Option<usize>,
    pub explanation: String,
}

struct Declaration<'a> {
    name: &'a Tree,
    kind: &'a str,
    form: &'a Tree,
}

impl Declaration<'_> {
    fn describe(self, source: &str, name: &str) -> Symbol {
        let line = 1 + source[..self.name.start]
            .bytes()
            .filter(|&b| b == b'\n')
            .count();
        // Show a signature rather than expanding a whole function in the editor.
        let signature = match self.form.form() {
            Ok(("view" | "def", [_, _, _, ret, ..]) | ("emit", [_, _, ret, ..])) => Some(ret.end),
            _ => None,
        };
        let text = &source[self.form.start..signature.unwrap_or(self.form.end)];
        let mut snippet: String = text.chars().take(240).collect();
        if snippet.len() < text.len() {
            snippet.push('…');
        } else if signature.is_some() {
            snippet.push_str(" …)");
        }
        Symbol {
            start: Some(self.name.start),
            end: Some(self.name.end),
            explanation: format!("{name} · {} · line {line}\n{snippet}", self.kind),
        }
    }
}

// Only follow declarations in the current buffer. In particular, following an
// import means selecting its local name, never opening a path from the draft.
fn global<'a>(form: &'a Tree, symbol: &str) -> Option<Declaration<'a>> {
    let (op, args) = form.form().ok()?;
    let (name, kind) = match (op, args) {
        ("def", [name, ..]) => (name, "function"),
        ("view", [name, ..]) => (name, "view"),
        ("emit", [name, ..]) => (name, "generated function"),
        ("effect", [family, operations @ ..]) => {
            if let Some((owner, operation)) = symbol.split_once('.') {
                if family.atom().ok()? != owner {
                    return None;
                }
                return operations.iter().find_map(|form| {
                    let name = form.list().ok()?.first()?;
                    (name.atom().ok()? == operation).then_some(Declaration {
                        name,
                        kind: "effect operation",
                        form,
                    })
                });
            }
            (family, "effect")
        }
        ("staged" | "contextual" | "base", forms) => {
            return forms.iter().find_map(|f| global(f, symbol))
        }
        ("import", [_, items @ ..]) => {
            let local = symbol.split_once('.').map_or(symbol, |(family, _)| family);
            let name = items.iter().find_map(|item| {
                let name = match item.list() {
                    Ok([_, keyword, alias]) if keyword.atom().ok() == Some("as") => alias,
                    _ => item,
                };
                (name.atom().ok()? == local).then_some(name)
            })?;
            return Some(Declaration {
                name,
                kind: "import",
                form,
            });
        }
        _ => return None,
    };
    (name.atom().ok()? == symbol).then_some(Declaration { name, kind, form })
}

fn binding<'a>(form: &'a Tree, symbol: &str) -> Option<Declaration<'a>> {
    let (kind @ ("let" | "let-mut" | "let-ok" | "borrow"), [name, ..]) = form.form().ok()? else {
        return None;
    };
    (name.atom().ok()? == symbol).then_some(Declaration { name, kind, form })
}

fn parameter<'a>(
    params: &'a Tree,
    symbol: &str,
    token: &Tree,
    in_body: bool,
) -> Option<Declaration<'a>> {
    params.list().ok()?.iter().find_map(|form| {
        let [.., name, _] = form.list().ok()? else {
            return None;
        };
        (name.atom().ok()? == symbol && (in_body || token.start == name.start)).then_some(
            Declaration {
                name,
                kind: "parameter",
                form,
            },
        )
    })
}

// Inspect only ancestors of the selected atom, innermost first. A sibling can
// introduce a name only in a statement sequence and only after its initializer.
fn local<'a>(form: &'a Tree, child: usize, symbol: &str, token: &Tree) -> Option<Declaration<'a>> {
    let (op, args) = form.form().ok()?;
    match (op, args) {
        ("begin", _) if child > 1 => args[..child - 1]
            .iter()
            .rev()
            .find_map(|s| binding(s, symbol)),
        ("let", [binder, _, _]) if binder.list().is_ok() && (child == 1 || child == 3) => {
            let name = binder.list().ok()?.first()?;
            (name.atom().ok()? == symbol).then_some(Declaration {
                name,
                kind: op,
                form,
            })
        }
        ("let" | "let-mut" | "let-ok" | "borrow", _) if child == 1 || child == 4 => {
            binding(form, symbol)
        }
        ("contextual", _) if child > 0 => args[..child].iter().rev().find_map(|form| {
            let ("letbox", [name, _]) = form.form().ok()? else {
                return None;
            };
            (name.atom().ok()? == symbol && (name.start == token.start || form.end <= token.start))
                .then_some(Declaration {
                    name,
                    kind: "letbox",
                    form,
                })
        }),
        ("ctx-lam", [_, params, _]) => params.list().ok()?.iter().find_map(|form| {
            let name = form.list().ok()?.first()?;
            (name.atom().ok()? == symbol && (child == 3 || token.start == name.start)).then_some(
                Declaration {
                    name,
                    kind: "contextual parameter",
                    form,
                },
            )
        }),
        ("glet", [name, ..]) if child == 1 || child == 4 => (name.atom().ok()? == symbol)
            .then_some(Declaration {
                name,
                kind: op,
                form,
            }),
        ("fold-u32", [_, acc, _]) => {
            let name = acc.list().ok()?.first()?;
            (name.atom().ok()? == symbol && (child == 3 || name.start == token.start)).then_some(
                Declaration {
                    name,
                    kind: op,
                    form: acc,
                },
            )
        }
        ("def" | "view", [_, vars, params, ..]) if child >= 2 => {
            parameter(params, symbol, token, child == 5).or_else(|| {
                vars.list().ok()?.iter().find_map(|form| {
                    let name = if op == "view" {
                        form
                    } else {
                        form.list().ok()?.first()?
                    };
                    (name.atom().ok()? == symbol).then_some(Declaration {
                        name,
                        kind: if op == "view" {
                            "lifetime"
                        } else {
                            "type parameter"
                        },
                        form,
                    })
                })
            })
        }
        ("lambda" | "cont" | "code" | "box", [params, ..]) => {
            parameter(params, symbol, token, child == 3)
        }
        ("effect", _) if child >= 2 => {
            // An operation's unqualified declaration can share a spelling
            // with an ordinary function or built-in.
            let form = &args[child - 1];
            let name = form.list().ok()?.first()?;
            (name.start == token.start).then_some(Declaration {
                name,
                kind: "effect operation",
                form,
            })
        }
        ("handle", _) if child >= 2 => {
            let form = &args[child - 1];
            let (_, [binders, _]) = form.form().ok()? else {
                return None;
            };
            let (k, params) = binders.list().ok()?.split_last()?;
            let (name, kind) = if k.atom().ok()? == symbol {
                (k, "handler continuation")
            } else {
                let name = params.iter().find(|arg| arg.atom().ok() == Some(symbol))?;
                (name, "handler parameter")
            };
            Some(Declaration { name, kind, form })
        }
        ("for-each", [name, ..]) if child == 1 || child == 3 => (name.atom().ok()? == symbol)
            .then_some(Declaration {
                name,
                kind: op,
                form,
            }),
        ("match-result" | "match-ref" | "match-datum", _) if child >= 2 => {
            let arm = &args[child - 1];
            let (kind, [names, _]) = arm.form().ok()? else {
                return None;
            };
            let names = if op == "match-result" {
                std::slice::from_ref(names)
            } else {
                names.list().ok()?
            };
            let name = names.iter().find(|n| n.atom().ok() == Some(symbol))?;
            Some(Declaration {
                name,
                kind,
                form: arm,
            })
        }
        _ => None,
    }
}

fn lexical<'a>(parents: &[(&'a Tree, usize)], name: &str, token: &Tree) -> Option<Declaration<'a>> {
    // At runtime, box and clo are also legal function names. Only a
    // typed interface or compact substitution changes the scope.
    let bindings = |t: &Tree| {
        t.list()
            .is_ok_and(|rows| rows.iter().all(|r| matches!(r.list(), Ok([_, _]))))
    };
    // A box starts a fresh environment. Only the producer of a closure
    // or splice sees the previous stage. Actuals stay in the caller's scope.
    let mut escapes = 0;
    for &(form, child) in parents.iter().rev() {
        match (form.form(), child) {
            (Ok(("splice", _)), 3) => escapes += 1,
            (Ok(("clo", [context, _, _, _])), 3) if bindings(context) => escapes += 1,
            (Ok(("clo", [_, actuals])), 1)
                if bindings(actuals) || matches!(actuals.form(), Ok(("wk", _))) =>
            {
                escapes += 1
            }
            (Ok(("box", [params, _, _])), _)
                if !bindings(params)
                    && !parents
                        .iter()
                        .any(|(p, _)| matches!(p.form(), Ok(("ctx-lam", _)))) =>
            {
                continue
            }
            (Ok(("code" | "box", [_, _, _])), _) => {
                if escapes == 0 {
                    return local(form, child, name, token);
                }
                escapes -= 1;
            }
            _ if escapes == 0 => {
                if let Some(site) = local(form, child, name, token) {
                    return Some(site);
                }
            }
            _ => {}
        }
    }
    None
}

fn help(name: &str) -> Option<String> {
    let detail = match name {
        "print" => "Write a line of text to stdout. Returns Unit.",
        "eprint" => "Write a line of text to stderr. Returns Unit.",
        "read-line" => "Read one line of text from stdin.",
        "next-line" => "Read from stdin and return a pair indicating whether a line was available and its text.",
        "write-file" => "Write text to a path, replacing the file contents.",
        "append-file" => "Append text to a file at the given path.",
        "read-file" => "Read text from a file at the given path.",
        "signal-pending" => "Check for a pending signal.",
        "def" => "Define a named function with type parameters, arguments, a return type and a body.",
        "view" => "Define a projection from a reference into part of its value.",
        "import" => "Bring exported names from another module into scope.",
        "export" => "Choose which definitions other modules can import.",
        "lambda" => "Create a function that can capture values in scope.",
        "fn-val" => "Take a named function as a value.",
        "inst" => "Instantiate a function with concrete type arguments.",
        "invoke" => "Call a function value with the remaining arguments.",
        "effect" => "Declare a family of operations with argument and reply types.",
        "perform" => "Ask the nearest matching handler for a reply and continue with that value.",
        "handle" => "Handle operations in the body. Clauses run in the outer scope and resume exactly once on normal completion.",
        "cont" => "Create a one-shot continuation.",
        "resume" => "Consume a continuation once. In a handler, resume yields the completed body answer. Ordinary CPS requires tail position.",
        "begin" => "Run statements in order and return the last expression.",
        "let" | "let-mut" | "let-ok" => "Bind a local name for subsequent statements.",
        "borrow" => "Bind a scoped handle to a place without moving its value.",
        "load" => "Read a value through a handle.",
        "for-each" => "Bind each list element in turn while running the loop body.",
        "if" => "Choose one of two expressions using a Bool condition.",
        "add" => "Add two U32 values.",
        "unit" | "Unit" => "The type Unit has one value, written (unit).",
        "Bool" => "A truth value, either #t or #f.",
        "U32" => "Unsigned 32-bit integer.",
        "I64" => "Signed 64-bit integer.",
        "F64" => "64-bit floating point number.",
        "String" => "UTF-8 text.",
        "Bytes" => "A sequence of bytes.",
        "Datum" => "Quoted data built from atoms and cons cells.",
        "Symbol" => "A literal symbol name.",
        "Json" => "A JSON value.",
        "Date" => "A calendar date.",
        "List" => "An ordered collection of elements of one type.",
        "Map" => "A collection of values indexed by String keys.",
        "Pair" => "Two values with independently specified types.",
        "Result" => "A success value or an error message.",
        "Fn" => "A function type with parameter types and a return type.",
        "Cont" => "(Cont A R) is a one-shot continuation accepting A and returning R.",
        "Copy" => "A type bound allowing values to be copied.",
        "staged" => "Check a module with a fixed number of code generation stages.",
        "contextual" => "Generate functions from contextual code with explicit bindings.",
        "phases" => "Set the number of build phases before runtime.",
        "letbox" => "Bind contextual code for use in later boxes.",
        "box" => "Package code over a typed context for the next phase.",
        "clo" => "Use a box from the previous phase with named substitutions in this phase.",
        "ctx-lam" => "Abstract a box over contexts and contextual parameters.",
        "ctx-app" => "Instantiate a context abstraction with contexts and boxes.",
        "emit" => "Generate an exported function with the declared argument and result types.",
        "Code" | "code" => "Package code and its typed interface for a later stage.",
        "lift" => "Turn a build-time scalar into code that returns the computed value.",
        "splice" => "Insert a call to code produced at the previous stage.",
        "glet" => "Bind a build-time value within the generator body.",
        "fold-u32" => "Repeat a build step a specified number of times with an accumulator.",
        _ if is_script_primitive(name) => "Built-in script operation.",
        _ => return HostEffect::from_name(name).map(|effect| format!("{name} · host operation · effect {}", effect.name())),
    };
    Some(format!("{name} · {detail}"))
}

/// Look up a symbol without linking, preparing or running the document. Accept
/// a caret immediately after an atom, as well as a cursor over a character.
pub fn lookup(source: &str, cursor: usize) -> Result<Symbol, Box<dyn std::error::Error>> {
    const MISSING: &str = "Place the cursor on a symbol in the source.";
    if !source.is_char_boundary(cursor) {
        return Err(MISSING.into());
    }
    let forms = read(&crate::modules::mask_shebang(source.to_owned()))?;
    let at_cursor = |t: &Tree| {
        t.start <= cursor
            && (cursor < t.end || (cursor == t.end && matches!(t.node, Node::Atom(_))))
    };
    let root = forms.iter().position(at_cursor).ok_or(MISSING)?;
    let mut token = &forms[root];
    let mut ancestors = Vec::new();
    while let Node::List(items) = &token.node {
        let child = items.iter().position(at_cursor).ok_or(MISSING)?;
        if child != 0 && matches!(token.form(), Ok(("quote" | "symbol", _))) {
            return Err("Quoted data has no definition.".into());
        }
        ancestors.push((token, child));
        token = &items[child];
    }
    let name = token
        .atom()
        .ok()
        .filter(|s| {
            identifier(s)
                || s.split_once('.')
                    .is_some_and(|(family, op)| identifier(family) && identifier(op))
        })
        .ok_or(MISSING)?;
    let mut lexical = lexical(&ancestors, name, token);
    if lexical.is_none() && !super::document_item(&forms[root]) {
        lexical = forms[..root].iter().rev().find_map(|f| binding(f, name));
    }
    // A named call resolves to a global even with a like-named parameter.
    // A parameter declaration can itself occupy the first slot of a list.
    let named_call = match ancestors.as_slice() {
        [.., (owner, 1), (_, 0)] if matches!(owner.form(), Ok(("Fn" | "Code", _))) => false,
        [.., (_, 0)] => true,
        [.., (f, 1)] => matches!(f.form(), Ok(("fn-val" | "inst" | "via", _))),
        _ => false,
    };
    let definition = || forms.iter().find_map(|f| global(f, name));
    let found = if named_call && lexical.as_ref().is_none_or(|d| d.name.start != token.start) {
        definition()
    } else {
        lexical.or_else(definition)
    };
    if let Some(site) = found {
        let code = if let Ok(("import", [path, items @ ..])) = site.form.form() {
            let original = items
                .iter()
                .find_map(|item| match item.list().ok()? {
                    [original, _, alias] if alias.start == site.name.start => original.atom().ok(),
                    _ => None,
                })
                .unwrap_or(name);
            crate::modules::editor_export(path, original)
        } else {
            None
        };
        let mut hit = site.describe(source, name);
        if let Some(code) = code {
            hit.explanation.push_str("\n\n");
            hit.explanation.push_str(&code);
        }
        return Ok(hit);
    }
    // An open import has no local name span. Select the path only when
    // the embedded module actually exports the requested declaration.
    for form in &forms {
        if let Ok(("import", [path])) = form.form() {
            if let Some(code) = crate::modules::editor_export(path, name) {
                let mut hit = Declaration {
                    name: path,
                    kind: "import",
                    form,
                }
                .describe(source, name);
                hit.explanation.push_str("\n\n");
                hit.explanation.push_str(&code);
                return Ok(hit);
            }
        }
    }
    Ok(Symbol {
        start: None,
        end: None,
        explanation: help(name)
            .unwrap_or_else(|| format!("No declaration for {name} in this buffer.")),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    // Source fixtures mark the intended definition with @ and the caret with |.
    fn resolves(draft: &str, detail: &str) {
        let expected = draft.replace('|', "").find('@').unwrap();
        let cursor = draft.replace('@', "").find('|').unwrap();
        let source = draft.replace(['|', '@'], "");
        let hit = lookup(&source, cursor).unwrap();
        assert_eq!(hit.start, Some(expected), "{draft} → {hit:?}");
        let name = &source[expected..hit.end.unwrap()];
        assert!(!name.is_empty() && hit.explanation.contains(name));
        assert!(hit.explanation.contains(detail), "{draft} → {hit:?}");
    }

    #[test]
    fn forward_calls_resolve_past_comments_strings_and_unicode() {
        resolves("#!/usr/bin/env risp\n; greet\n(print \"雪\")\n(gre|et)\n(def @greet () () Unit (unit))", "Unit");
        resolves("(fn-val |greet) (def @greet () () Unit (unit))", "Unit");
        resolves(
            "(def @f () () U32 1) (def g () ((f U32)) U32 (|f))",
            "function",
        );
    }

    #[test]
    fn bindings_start_after_the_initializer_and_end_with_their_scope() {
        resolves(
            "(def f () ((@x U32)) U32 (begin (let x (add |x 1)) x))",
            "parameter",
        );
        resolves(
            "(def f () ((x U32)) U32 (begin (let @x (add x 1)) x|))",
            "let",
        );
        resolves(
            "(def f () ((@x U32)) U32 (if #t (begin (let x 1) x) |x))",
            "U32",
        );
        resolves("(let @total 1) (add to|tal 2)", "let");
        resolves(
            "(begin (let-mut n U32 1) (borrow @r shared n) (load |r))",
            "shared",
        );
    }

    #[test]
    fn closures_and_matching_arms_have_their_own_binders() {
        resolves("(def f () ((@path String)) (Fn (String) Unit) (lambda ((s String)) Unit (write-file |path s)))", "String");
        resolves("(lambda ((@x U32)) U32 (add x| 1))", "parameter");
        resolves("(match-result r (ok n n) (err @n (eprint |n)))", "err");
        resolves("(match-ref d (nil 0) (bool (b) 1) (num (n) 1) (sym (s) 1) (cons (h @t) (size (reborrow |t))))", "cons");
        resolves("(for-each @row rows (print |row))", "for-each");
    }

    #[test]
    fn qualified_operations_jump_to_the_declared_signature_in_the_right_family() {
        resolves(
            "(print \"雪\")\n(perform Lo|g.write \"hello\")\n(effect Other (write (Bool) Unit))\n(effect Log (@write (String) Unit))",
            "Log.write · effect operation",
        );
        resolves(
            "(effect Log (@write (String) Unit)) (handle (unit) (Log.write| (m k) (resume k (unit))))",
            "(write (String) Unit)",
        );
        resolves(
            "(def write () () Unit (unit)) (effect Log (@wri|te (String) Unit))",
            "effect operation",
        );
        resolves("(effect @Lo|g (write (String) Unit))", "effect");
        resolves(
            "(import \"unread.risp\" (Log as @Trace)) (perform Trace.|write \"hello\")",
            "import",
        );
    }

    #[test]
    fn handler_binders_are_visible_only_inside_their_own_clause() {
        resolves(
            "(def f () ((@text String)) Unit (handle (perform Log.write |text) (Log.write (text k) (resume k (unit)))))",
            "parameter",
        );
        resolves(
            "(handle x (Log.write (text k) (resume k (unit))) (Log.warn (@text k) (begin (eprint |text) (resume k (unit)))))",
            "handler parameter",
        );
        resolves(
            "(handle x (Env.ask (@k) (resume |k (read-line))))",
            "handler continuation",
        );
        resolves(
            "(handle x (Log.write (text k) (begin (let @text \"other\") (print |text) (resume k (unit)))))",
            "let",
        );
    }

    #[test]
    fn imports_and_type_variables_refer_to_the_local_declaration() {
        resolves(
            "(import \"unread.risp\" (write as @save)) (|save \"x\")",
            "unread.risp",
        );
        resolves("(import \"std/core\" @inc) (|inc 1)", "std/core");
        resolves("(def id ((@A Copy)) ((x |A)) A x)", "Copy");
        resolves(
            "(def id ((@A Copy)) () (Fn (|A) A) (lambda ((x A)) A x))",
            "type parameter",
        );
        resolves(
            "(view snd (@a) ((p (ref-mut a (Pair U32 U32)))) (ref-mut |a U32) (project p 1))",
            "lifetime",
        );
    }

    #[test]
    fn splice_producers_resolve_in_the_previous_stage() {
        resolves(
            "(staged 1 (base) (emit inc (U32) U32 (code ((@x U32)) U32 (add |x 1))))",
            "U32",
        );
        resolves("(staged 1 (base) (emit inc (U32) U32 (glet @x U32 1 (code ((x U32)) U32 (add x (splice () U32 (lift U32 |x)))))))", "glet");
        resolves("(fold-u32 3 (@k U32 0) (add |k 1))", "fold-u32");
    }

    #[test]
    fn contextual_navigation_preserves_phase_and_binding_scope() {
        resolves(
            "(let inc 1) (contextual (phases 1) (base) (emit @inc (U32) U32 (box ((x U32)) U32 (add x 1)))) (lf (theorem ok (Returns (core |inc) 41 42) (by-run inc 41 32)))",
            "generated function",
        );
        resolves(
            "(contextual (phases 1) (base) (emit inc (U32) U32 (glet @x U32 1 (box ((x U32)) U32 (add x (clo () U32 (lift U32 |x) ()))))))",
            "glet",
        );
        resolves(
            "(contextual (phases 1) (base) (emit id (U32) U32 (box ((@x U32)) U32 (clo ((n U32)) U32 (box ((x U32)) U32 x) ((n |x))))))",
            "parameter",
        );
        resolves(
            "(contextual (letbox @n (box () U32 42)) (emit answer (box () U32 (clo |n ()))))",
            "letbox",
        );
        resolves(
            "(contextual (letbox id (ctx-lam G ((@p U32)) (box (G) U32 (clo |p (wk G))))) (emit answer (box () U32 42)))",
            "contextual parameter",
        );
        resolves(
            "(contextual (emit answer (box () U32 (let (@n U32) 42 |n))))",
            "let",
        );
        resolves(
            "(def f () ((@x U32)) U32 (box (add 0 1) 0 |x)) (def box () ((x U32) (y U32) (z U32)) U32 z)",
            "parameter",
        );
        resolves(
            "(def f () ((@x U32)) U32 (clo |x (add 0 1))) (def clo () ((x U32) (y U32)) U32 x)",
            "parameter",
        );
    }

    #[test]
    fn builtin_help_is_distinct_from_a_jump_and_data_has_no_definition() {
        for (source, term, detail) in [
            ("(print \"hello\")", "print", "stdout"),
            ("(write-file path text)", "write-file", "path"),
            ("(def run () () U32 0)", "U32", "32"),
            ("(resume k n)", "resume", "continuation"),
            ("(effect Log (log (String) Unit))", "effect", "operation"),
            ("(perform Log.log \"text\")", "perform", "handler"),
            (
                "(handle x (Log.log (msg k) (resume k (unit))))",
                "handle",
                "resume",
            ),
        ] {
            let hit = lookup(source, source.find(term).unwrap()).unwrap();
            assert_eq!((hit.start, hit.end), (None, None));
            assert!(hit.explanation.contains(detail), "{hit:?}");
        }
        for draft in [
            "; |foo",
            "(symbol |foo)",
            "(quote (|foo))",
            "(quote (perform Log.|write))",
            "(print \"|foo\")",
        ] {
            let source = format!("(def foo () () U32 1)\n{draft}");
            assert!(lookup(&source.replace('|', ""), source.find('|').unwrap()).is_err());
        }
    }

    #[test]
    fn given_an_embedded_import_then_show_the_export_behind_an_alias_or_open_import() {
        resolves(
            r#"(import "std/test" (expect as @ensure)) (en|sure #t "ok")"#,
            "(def expect",
        );
        resolves(r#"(import @"std/core") (sp|ine x)"#, "(def spine");
        let draft = r#"(import "private.risp" f) (f)"#;
        let hit = lookup(draft, draft.rfind('f').unwrap()).unwrap();
        assert!(hit.explanation.contains("private.risp") && !hit.explanation.contains("(def "));
    }

    #[test]
    fn malformed_input_and_invalid_cursor_do_not_panic() {
        for (draft, at) in [
            ("(def x (", 5),
            ("(let)", usize::MAX),
            ("\"雪\"", 2),
            ("", 0),
        ] {
            assert!(lookup(draft, at).is_err());
        }
    }
}
