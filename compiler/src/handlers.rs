//! Each used operation gets a statically typed slot in a dynamic frame.
//! Its handler uses the same ABI and one-shot continuation as ordinary CPS.
use super::*;

impl Emitter<'_> {
    fn slot(&mut self, name: &str) -> usize {
        let id = self.operations.len();
        *self.operations.entry(name.to_owned()).or_insert(id)
    }

    pub(super) fn handler_frame(&self, module: &Ready, source: &mut String) -> Result<()> {
        source.push_str(
            "\n#[derive(Default)]\nstruct HandlerFrame {\n    outer: Option<std::rc::Rc<HandlerFrame>>,\n",
        );
        if module.uses_deferred_resumption() {
            source.push_str("    after: Option<Answers>,\n");
        }
        // An unused declaration must not introduce references to code that
        // this module does not otherwise need, such as the JSON runtime.
        for (name, id) in &self.operations {
            let (params, result) = module
                .effect_operations()
                .get(name)
                .ok_or_else(|| invalid("undeclared operation"))?;
            let answer = Box::new(result.clone());
            let mut inputs = params.clone();
            inputs.push(Type::Cont(answer.clone(), answer.clone()));
            let ty = self.ty(&Type::Fn(inputs, answer))?;
            writeln!(source, "    op{id}: Option<{ty}>,").unwrap();
        }
        source.push_str("}\n");
        Ok(())
    }

    pub(super) fn handle(&mut self, names: &str, xs: &[Expr]) -> Result<String> {
        let Some((body, handlers)) = xs.split_last() else {
            return Err(invalid("missing handled body"));
        };
        if names.split(',').count() != handlers.len() {
            return Err(invalid("wrong number of handlers"));
        }
        let mut fields = String::new();
        for (name, handler) in names.split(',').zip(handlers) {
            let id = self.slot(name);
            let callback = self.expr(handler)?;
            write!(fields, "op{id}: Some({callback}), ").unwrap();
        }
        let body = self.expr(body)?;
        Ok(format!(
            "{{ let frame = HandlerFrame {{ {fields}..Default::default() }}; host.handle(frame, |host| Ok({body}))? }}"
        ))
    }

    pub(super) fn perform(&mut self, name: &str, args: &[Expr]) -> Result<String> {
        // Evaluate arguments in source order while the full stack is active.
        // Only the actual dispatch temporarily masks the matching scope.
        let mut bindings = String::new();
        let mut actuals = String::new();
        for arg in args {
            let value = self.expr(arg)?;
            let tmp = self.temp();
            write!(bindings, "let {tmp} = {value}; ").unwrap();
            write!(actuals, "{tmp}, ").unwrap();
        }
        let id = self.slot(name);
        let label = rust_string(name);
        Ok(format!(
            "{{ {bindings}host.perform({label}, |frame| frame.op{id}.clone(), |handler, k, host| handler({actuals}k, host))? }}"
        ))
    }
}
