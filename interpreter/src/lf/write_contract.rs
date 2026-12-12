//! Reflect one write over immutable string arguments. Indices are the public
//! call's arguments followed, for factories, by those of the returned callback.
use super::file_contract::{result_after_log, string_inputs};
use super::{error, family, name, Form, Proof, V};
use risp_kernel::{Error, Expr, ExprNode, Function, Id, Kind, Result, Stmt, Tree, Type, Value};
use std::{collections::HashMap, rc::Rc};

// The reader prevents LF binders from containing '#'. Each constructor has
// its own private namespace, including when a string literal contains '/'.
pub(super) fn literal(s: &str) -> V {
    Rc::new(Form::Rule(format!("#write-str/{s}")))
}

pub(super) fn arg(index: V) -> V {
    Rc::new(Form::App(Rc::new(Form::Rule("#write-arg".into())), index))
}

pub(super) fn cat(left: V, right: V) -> V {
    let applied = Rc::new(Form::App(Rc::new(Form::Rule("#write-cat".into())), left));
    Rc::new(Form::App(applied, right))
}

// A let may use the same earlier expression twice. Share its checked LF term
// and cache its unfolded size before forming another concatenation.
#[derive(Clone)]
struct Operand {
    term: V,
    nodes: usize,
}

impl Operand {
    fn argument(i: usize, t: &Tree) -> Result<Self> {
        let i = u32::try_from(i).map_err(|_| {
            error(
                Kind::Limit,
                t,
                "Limit(proof): write argument index exceeds U32",
            )
        })?;
        Ok(Self {
            term: arg(Rc::new(Form::Word(i))),
            nodes: 1,
        })
    }
}

type Slots = HashMap<Id, Operand>;
const MAX_WRITE_EXPR_NODES: usize = 4096;

impl Proof<'_> {
    fn write_operand(&mut self, expr: &Expr, slots: &Slots, d: usize) -> Result<Operand> {
        self.charge(d)?;
        match &expr.node {
            ExprNode::Literal(Value::String(s)) => {
                return Ok(Operand {
                    term: literal(s),
                    nodes: 1,
                })
            }
            ExprNode::Place(p, _) if p.fields.is_empty() => {
                if let Some(value) = slots.get(&p.root) {
                    return Ok(value.clone());
                }
            }
            ExprNode::Primitive(op, xs) if op == "string-concat" => {
                if let [l, r] = xs.as_slice() {
                    let left = self.write_operand(l, slots, d + 1)?;
                    let right = self.write_operand(r, slots, d + 1)?;
                    let nodes = 1 + left.nodes + right.nodes;
                    if nodes > MAX_WRITE_EXPR_NODES {
                        return Err(Error::new(
                            Kind::Limit,
                            expr.offset,
                            "Limit(proof): unfolded write expression exceeds 4096 nodes",
                        ));
                    }
                    return Ok(Operand {
                        term: cat(left.term, right.term),
                        nodes,
                    });
                }
            }
            _ => {}
        }
        Err(Error::new(
            Kind::StaticError,
            expr.offset,
            "by-write expects string parameters, immutable string bindings, literals and string-concat",
        ))
    }

    fn write_body(
        &mut self,
        def: &Function,
        mut slots: Slots,
        t: &Tree,
        d: usize,
    ) -> Result<(V, V)> {
        let mut body = &def.body;
        while let ExprNode::Block(stmts, result) = &body.node {
            self.charge(d)?;
            for stmt in stmts {
                let Stmt::Bind(id, false, Type::String, rhs) = stmt else {
                    return Err(error(
                        Kind::StaticError,
                        t,
                        "by-write permits only immutable String lets before the write",
                    ));
                };
                let value = self.write_operand(rhs, &slots, d + 1)?;
                slots.insert(*id, value);
            }
            body = result;
        }
        if let ExprNode::Primitive(op, args) = &body.node {
            if let ("write-file", [path, text]) = (op.as_str(), args.as_slice()) {
                return Ok((
                    self.write_operand(path, &slots, d + 1)?.term,
                    self.write_operand(text, &slots, d + 1)?.term,
                ));
            }
        }
        Err(error(
            Kind::StaticError,
            t,
            "by-write requires exactly one write-file in the writer body",
        ))
    }

    fn factory_write(
        &mut self,
        def: &Function,
        slots: &Slots,
        arity: usize,
        t: &Tree,
        d: usize,
    ) -> Result<(V, V)> {
        let result = result_after_log(&def.body).unwrap_or(&def.body);
        let (target, captures): (_, &[Expr]) = match &result.node {
            ExprNode::Closure(n, cs) => (n, cs),
            ExprNode::Function(n, ts) if ts.is_empty() => (n, &[]),
            _ => return Err(error(Kind::StaticError, t,
                "by-write expects a returned lambda, optionally preceded by one eprint of a string literal")),
        };
        let ready = self.ready;
        let lifted = ready
            .functions()
            .get(target)
            .filter(|f| {
                !ready.public_names().contains(target)
                    && string_inputs(&f.signature)
                    && f.signature.result == Type::Unit
                    && f.signature.params.len() == captures.len() + arity
            })
            .ok_or_else(|| {
                error(
                    Kind::StaticError,
                    t,
                    "by-write requires a private lifted lambda with immutable string parameters",
                )
            })?;
        // The lifted function's first slots are saved values. Do not equate a
        // lifted capture number with the corresponding outer argument number.
        let mut local = Slots::new();
        for (param, capture) in lifted.signature.params.iter().zip(captures) {
            self.charge(d)?;
            let origin = match &capture.node {
                ExprNode::Place(p, false) if p.fields.is_empty() => slots.get(&p.root),
                _ => None,
            }
            .ok_or_else(|| {
                error(
                    Kind::StaticError,
                    t,
                    "by-write requires captures from the factory's parameters",
                )
            })?;
            local.insert(param.id, origin.clone());
        }
        for (i, param) in lifted.signature.params[captures.len()..].iter().enumerate() {
            self.charge(d)?;
            local.insert(param.id, Operand::argument(slots.len() + i, t)?);
        }
        self.write_body(lifted, local, t, d)
    }

    pub(super) fn indexed_write(
        &mut self,
        op: &str,
        fun: &Tree,
        t: &Tree,
        d: usize,
    ) -> Result<(V, V)> {
        let n = name(fun)?;
        let def = self
            .ready
            .functions()
            .get(n)
            .filter(|f| self.public.iter().any(|p| p == n) && string_inputs(&f.signature));
        let Some(def) = def else {
            return Err(error(
                Kind::StaticError, fun,
                "write-target requires a public monomorphic function with immutable string parameters",
            ));
        };
        let callback_arity =
            match &def.signature.result {
                Type::Unit => None,
                Type::Fn(args, result)
                    if **result == Type::Unit && args.iter().all(|t| *t == Type::String) =>
                {
                    Some(args.len())
                }
                _ => return Err(error(
                    Kind::StaticError,
                    fun,
                    "write-target must return Unit or a string-argument callback returning Unit",
                )),
            };
        let id = Rc::new(Form::Rule(format!("#write-target/{n}")));
        if op == "write-target" {
            return Ok((id, family("WriteTarget", vec![])));
        }
        let mut slots = Slots::new();
        for (i, param) in def.signature.params.iter().enumerate() {
            self.charge(d)?;
            slots.insert(param.id, Operand::argument(i, t)?);
        }
        let (path, text) = match callback_arity {
            None => self.write_body(def, slots, t, d),
            Some(arity) => self.factory_write(def, &slots, arity, t, d),
        }
        .map_err(|mut e| {
            // The CLI reports proof errors against the independent LF input.
            e.offset = t.start;
            e
        })?;
        Ok((
            Rc::new(Form::Rule(format!("#by-write/{n}"))),
            family("WritesFile", vec![id, path, text]),
        ))
    }
}

#[cfg(test)]
mod tests {
    use risp_kernel::Kind;

    #[test]
    fn immutable_lets_expand_in_lexical_scope() {
        let src = r#"(def save () ((base String) (msg String)) Unit
            (begin (let out String (string-concat base ".log"))
                   (begin (let msg String (string-concat msg "!"))
                          (write-file out msg))))"#;
        let law = r#"(lf (theorem named (WritesFile (write-target save)
            (cat (arg 0) (str ".log")) (cat (arg 1) (str "!"))) (by-write save)))"#;
        crate::prepare(src).unwrap().prove_contract(law).unwrap();
        let wrapped = src.replace(
            "((base String) (msg String)) Unit",
            "((base String)) (Fn (String) Unit) (lambda ((msg String)) Unit",
        ) + ")";
        crate::prepare(&wrapped)
            .unwrap()
            .prove_contract(law)
            .unwrap();
        for changed in [
            src.replace("let out", "let-mut out"),
            src.replace(
                "let out String",
                "let discarded String (read-line)) (let out String",
            ),
            src.replace("let out String", "let flag Bool #t) (let out String"),
        ] {
            assert_eq!(
                crate::prepare(&changed)
                    .unwrap()
                    .prove_contract(law)
                    .unwrap_err()
                    .kind,
                Kind::StaticError
            );
        }
        // The older by-write-file law still requires its original direct shape.
        let simple = "(def save () ((p String) (x String)) Unit (begin (write-file p x)))";
        let old = include_str!("../../../lf/write-text.lf");
        assert!(crate::prepare(simple).unwrap().prove_contract(old).is_err());
    }

    #[test]
    fn sharing_cannot_hide_an_unbounded_operand() {
        let law = r#"(lf (theorem bounded (WritesFile (write-target save)
            (str "log") (str "ok")) (by-write save)))"#;
        let mut source = "(def save () ((x0 String)) Unit (begin ".to_owned();
        for i in 1..=12 {
            let prev = i - 1;
            source.push_str(&format!(
                "(let x{i} String (string-concat x{prev} x{prev}))"
            ));
            if i >= 11 {
                let ready =
                    crate::prepare(&format!("{source}(write-file \"log\" \"ok\")))")).unwrap();
                if i == 11 {
                    ready.prove_contract(law).unwrap(); // 4095 nodes
                } else {
                    assert_eq!(ready.prove_contract(law).unwrap_err().kind, Kind::Limit);
                }
            }
        }
    }

    #[test]
    fn direct_write_checks_declared_arguments_literals_and_concatenation() {
        let src = r#"(def save () ((text String) (unused String) (path String)) Unit
            (write-file (string-concat path ".log") (string-concat "雪: " text)))"#;
        let spec = r#"(lf
            (theorem suffix (Pi (arg WriteExpr) WriteExpr) (lam str (cat str (str ".log"))))
            (theorem zero Word 0)
            (theorem law (WritesFile (write-target save) (app suffix (arg 2)) (cat (str "雪: ") (arg zero)))
                (by-write save)))"#;
        let ready = crate::prepare(src).unwrap();
        ready.prove_contract(spec).unwrap();
        for mismatch in [
            spec.replace("(arg 2)", "(arg 1)"),
            spec.replace("(arg 2)", "(arg 200)"),
            spec.replace("(str \".log\")", "(str \".txt\")"),
            spec.replace(
                "(cat (str \"雪: \") (arg zero))",
                "(cat (arg zero) (str \"雪: \"))",
            ),
        ] {
            assert_eq!(
                ready.prove_contract(&mismatch).unwrap_err().kind,
                Kind::StaticError
            );
        }
        let with_log = src.replace("(write-file", "(begin (eprint \"extra\") (write-file") + ")";
        let extra = crate::prepare(&with_log).unwrap();
        assert_eq!(
            extra.prove_contract(spec).unwrap_err().kind,
            Kind::StaticError
        );
    }

    #[test]
    fn factory_maps_captures_to_the_public_arguments_and_offsets_callback_arguments() {
        let src = r#"(def save () ((prefix String) (unused String) (dir String)) (Fn (String String) Unit)
            (begin (eprint "opening")
                (lambda ((filename String) (msg String)) Unit
                    (write-file (string-concat dir filename) (string-concat prefix msg)))))"#;
        let claim = "(WritesFile (write-target save) (cat (arg 2) (arg 3)) (cat (arg 0) (arg 4)))";
        let spec =
            format!("(lf (theorem law {claim} (by-write save)) (theorem reused {claim} law))");
        let ready = crate::prepare(src).unwrap();
        ready.prove_contract(&spec).unwrap();
        assert!(ready
            .prove_contract(&spec.replace("(arg 2)", "(arg 1)"))
            .is_err());
        for bad in [
            src.replace("(eprint \"opening\")", "(print \"opening\")"),
            src.replace("eprint \"opening\"", "eprint (read-line)"),
            src.replace("prefix msg", "msg prefix"),
        ] {
            assert!(crate::prepare(&bad).unwrap().prove_contract(&spec).is_err());
        }
        let law = r#"(lf (theorem law (WritesFile (write-target later) (str "fixed") (arg 1)) (by-write later)))"#;
        crate::prepare(
            r#"(def later () ((ignored String)) (Fn (String) Unit)
            (lambda ((x String)) Unit (write-file "fixed" x)))"#,
        )
        .unwrap()
        .prove_contract(law)
        .unwrap();
        let named = r#"(def direct () ((x String)) Unit (write-file "fixed" x))
            (def later () ((ignored String)) (Fn (String) Unit) (fn-val direct))"#;
        assert!(crate::prepare(named).unwrap().prove_contract(law).is_err());
    }

    #[test]
    fn indexed_contracts_check_executable_identity_and_protect_constructors() {
        let base = r#"(def direct () () Unit (write-file "out" "data"))"#;
        let src = format!("{base}\n{}", base.replace("def direct", "def other"));
        let claim = r#"(WritesFile (write-target direct) (str "out") (str "data"))"#;
        let ready = crate::prepare(&src).unwrap();
        ready
            .prove_contract(&format!("(lf (theorem law {claim} (by-write direct)))"))
            .unwrap();
        let wrong = format!("(lf (theorem law {claim} (by-write other)))");
        assert_eq!(
            ready.prove_contract(&wrong).unwrap_err().kind,
            Kind::StaticError
        );
        for target in ["WriteExpr", "WriteTarget", claim] {
            assert!(crate::prepare(&format!("{src} (lf (rule fake {target}))")).is_err());
        }
        let bad_operand = base.replace("\"data\"", "(read-line)");
        assert!(crate::prepare(&bad_operand)
            .unwrap()
            .prove_contract(&format!("(lf (theorem law {claim} (by-write direct)))"))
            .is_err());
    }
}
