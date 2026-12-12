//! Reflection over the executable module. In the lifted callback the capture
//! precedes its own argument, and belongs to a fresh binder in the target.
use super::{error, family, name, Form, Proof, V};
use risp_kernel::{
    Expr, ExprNode, Function, Kind, Mode, Ready, Result, Signature, Stmt, Tree, Type, Value,
};
use std::rc::Rc;

pub(super) fn string_inputs(sig: &Signature) -> bool {
    sig.generics.is_empty()
        && sig
            .params
            .iter()
            .all(|p| p.mode == Mode::Owned && p.ty == Type::String)
}

fn whole_owner(arg: &Expr, binder: usize) -> bool {
    matches!(&arg.node, ExprNode::Place(p, false) if p.root == binder && p.fields.is_empty())
}

/// Both the direct writer and the private lifted target must use the same
/// primitive and both whole, resolved input owners in their declared order.
fn writes_arguments(def: &Function) -> bool {
    if !string_inputs(&def.signature)
        || def.signature.params.len() != 2
        || def.signature.result != Type::Unit
    {
        return false;
    }
    let ExprNode::Primitive(op, args) = &def.body.node else {
        return false;
    };
    matches!(args.as_slice(), [path, text] if op == "write-file"
        && whole_owner(path, def.signature.params[0].id)
        && whole_owner(text, def.signature.params[1].id))
}

pub(super) fn result_after_log(body: &Expr) -> Option<&Expr> {
    let ExprNode::Block(stmts, result) = &body.node else {
        return None;
    };
    let [Stmt::Drop(log)] = stmts.as_slice() else {
        return None;
    };
    let ExprNode::Primitive(op, args) = &log.node else {
        return None;
    };
    (op == "eprint" && matches!(args.as_slice(), [arg] if matches!(arg.node, ExprNode::Literal(Value::String(_)))))
        .then_some(result)
}

fn writes_captured(ready: &Ready, result: &Expr, path: usize) -> bool {
    let ExprNode::Closure(target, saved) = &result.node else {
        return false;
    };
    let [captured] = saved.as_slice() else {
        return false;
    };
    whole_owner(captured, path) && ready.functions().get(target).is_some_and(writes_arguments)
}

impl Proof<'_> {
    pub(super) fn file_contract(&self, op: &str, f: &Tree, t: &Tree) -> Result<(V, V)> {
        let n = name(f)?;
        let def = self.ready.functions().get(n).ok_or_else(|| {
            error(
                Kind::StaticError,
                f,
                "file contract requires an executable definition",
            )
        })?;
        let public = self.public.iter().any(|p| p == n);
        let sig = &def.signature;
        match op {
            "file-writer" | "by-write-file" => {
                if !public
                    || !string_inputs(sig)
                    || sig.params.len() != 2
                    || sig.result != Type::Unit
                {
                    return Err(error(Kind::StaticError, f, "file-writer requires a public, monomorphic (String, String) to Unit function with immutable owned parameters"));
                }
                let id = Rc::new(Form::FileWriter(n.to_owned()));
                if op == "file-writer" {
                    return Ok((id, family("FileWriter", vec![])));
                }
                if !writes_arguments(def) {
                    return Err(error(Kind::StaticError, t, "by-write-file requires exactly (write-file PATH TEXT) using the first and second parameters in that order"));
                }
                Ok((
                    Rc::new(Form::WriteEvidence(n.to_owned())),
                    family("WritesText", vec![id]),
                ))
            }
            "writer-factory" | "by-writer-factory" => {
                if !public
                    || !string_inputs(sig)
                    || sig.params.len() != 1
                    || !matches!(&sig.result, Type::Fn(params, ret) if params.as_slice() == [Type::String] && **ret == Type::Unit)
                {
                    return Err(error(Kind::StaticError, f, "writer-factory requires a public, monomorphic function with one immutable owned String parameter returning (Fn (String) Unit)"));
                }
                let id = Rc::new(Form::WriterFactory(n.to_owned()));
                if op == "writer-factory" {
                    return Ok((id, family("WriterFactory", vec![])));
                }
                let result = result_after_log(&def.body).ok_or_else(|| error(Kind::StaticError, t,
                    "by-writer-factory: creation must issue exactly one eprint of a string literal before returning the callback"))?;
                if !writes_captured(self.ready, result, sig.params[0].id) {
                    return Err(error(Kind::StaticError, t, "by-writer-factory: the returned lambda must capture the factory path and issue exactly one write-file of its input text to that path"));
                }
                Ok((
                    Rc::new(Form::FactoryEvidence(n.to_owned())),
                    family("LogsThenWritesCaptured", vec![id]),
                ))
            }
            _ => unreachable!("file contract syntax"),
        }
    }
}

#[cfg(test)]
mod tests {
    const WRITER: &str = r#"(def writer () ((path String)) (Fn (String) Unit)
      (begin (eprint "opening") (lambda ((text String)) Unit (write-file path text))))"#;
    const LAW: &str = "(LogsThenWritesCaptured (writer-factory writer))";

    fn contract() -> String {
        format!(
            "(lf (theorem writer-law {LAW} (by-writer-factory writer))
                     (theorem reused-law {LAW} writer-law))"
        )
    }

    #[test]
    fn factory_law_follows_captures_across_lifting_and_renaming() {
        let spec = contract();
        let shipped = include_str!("../../../examples/factory-io.risp");
        for source in [
            shipped.to_owned(),
            WRITER.replace("opening", "準備中"),
            WRITER.replace("path", "dest").replace("text", "line"),
            WRITER.replace("(eprint \"opening\")", "(drop (eprint \"opening\"))"),
        ] {
            let ready = crate::prepare(&source).unwrap();
            assert_eq!(
                ready.prove_contract(&spec).unwrap(),
                ["writer-law", "reused-law"]
            );
            crate::prepare(&format!("{source}\n{spec}")).unwrap();
        }
    }

    #[test]
    fn each_stage_has_only_the_claimed_request_and_uses_the_right_values() {
        let spec = contract();
        for source in [
            WRITER.replace("eprint", "print"),
            WRITER.replace("(eprint \"opening\")", "(drop (unit))"),
            WRITER.replace("(eprint \"opening\")", "(eprint \"one\") (eprint \"two\")"),
            WRITER.replace(
                "(eprint \"opening\")",
                "(write-file \"other\" \"early\") (eprint \"opening\")",
            ),
            WRITER.replace("\"opening\"", "(read-line)"),
            WRITER.replace("write-file path text", "write-file text path"),
            WRITER.replace("write-file path text", "write-file \"other\" text"),
            WRITER.replace("write-file path text", "write-file path \"fixed\""),
            WRITER.replace(
                "(write-file path text)",
                "(begin (eprint \"late\") (write-file path text))",
            ),
            WRITER.replace("((text String)) Unit", "((mut text String)) Unit"),
            WRITER.replace(
                "((text String)) Unit (write-file path text)",
                "((path String)) Unit (write-file \"other\" path)",
            ),
            WRITER
                .replace("(begin (eprint", "(begin (let saved \"other\") (eprint")
                .replace("(write-file path text)", "(write-file saved text)"),
        ] {
            // Keep the mutations in the ordinary language so a failed source
            // check cannot masquerade as rejection of an invalid proof.
            let ready = crate::prepare(&source).unwrap_or_else(|e| panic!("{source}: {e}"));
            assert_eq!(
                ready.prove_contract(&spec).unwrap_err().kind,
                risp_kernel::Kind::StaticError,
                "{source}"
            );
        }
    }

    #[test]
    fn identity_signature_and_protected_family_cannot_be_forged() {
        let both = format!("{WRITER}\n{}", WRITER.replace("def writer ", "def twin "));
        let ready = crate::prepare(&both).unwrap();
        assert!(ready
            .prove_contract(
                &contract().replace("by-writer-factory writer", "by-writer-factory twin")
            )
            .is_err());
        assert!(crate::prepare(&format!("{WRITER} (lf (rule forged {LAW}))")).is_err());
        assert!(crate::prepare(&format!(
            "{WRITER} (lf (family LogsThenWritesCaptured type))"
        ))
        .is_err());
        let wrong_sig = "(def writer () ((path String)) Unit (eprint path))";
        assert!(crate::prepare(wrong_sig)
            .unwrap()
            .prove_contract(&contract())
            .is_err());

        let kernel = risp_kernel::prepare(WRITER).unwrap();
        assert!(super::super::contract(&contract(), &kernel, &[]).is_err());
    }
}
