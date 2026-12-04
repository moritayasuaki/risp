//! A suspended traversal keeps its accumulator while the ordinary call machine
//! invokes one callback. Nested operations use the same host and step budget.
use super::*;

enum Accumulator {
    Map(Vec<Value>),
    Filter(Vec<Value>),
    Fold(Value),
    SortBy(Vec<(Value, Value)>),
}

pub(super) struct ListWalk {
    remaining: std::vec::IntoIter<Value>,
    callback: Value,
    acc: Accumulator,
}

impl Machine<'_, '_, '_> {
    pub(super) fn start_list(&mut self, operation: ListOp, height: Height) -> Result<()> {
        if operation == ListOp::Sort {
            let Value::List(mut items) = self.value()? else {
                return Err(fault("invalid list-sort input"));
            };
            items.sort_by(list_ops::compare);
            self.put(Value::List(items));
            return Ok(());
        }
        let callback = self.value()?;
        let acc = match operation {
            ListOp::Map => Accumulator::Map(Vec::new()),
            ListOp::Filter => Accumulator::Filter(Vec::new()),
            ListOp::Fold => Accumulator::Fold(self.value()?),
            ListOp::SortBy => Accumulator::SortBy(Vec::new()),
            ListOp::Sort => unreachable!(),
        };
        let Value::List(items) = self.value()? else {
            return Err(fault("invalid collection operand"));
        };
        let walk = Box::new(ListWalk {
            remaining: items.into_iter(),
            callback,
            acc,
        });
        self.next_item(walk, height);
        Ok(())
    }

    fn next_item(&mut self, mut walk: Box<ListWalk>, height: Height) {
        let Some(item) = walk.remaining.next() else {
            let result = match walk.acc {
                Accumulator::Fold(v) => v,
                Accumulator::Map(out) | Accumulator::Filter(out) => Value::List(out),
                Accumulator::SortBy(mut keyed) => {
                    keyed.sort_by(|(a, _), (b, _)| list_ops::compare(a, b));
                    Value::List(keyed.into_iter().map(|(_, item)| item).collect())
                }
            };
            self.put(result);
            return;
        };
        self.put(walk.callback.clone());
        let (arity, saved) = match &mut walk.acc {
            Accumulator::Fold(acc) => {
                self.put(mem::replace(acc, Value::Unit));
                (2, None)
            }
            Accumulator::Filter(_) | Accumulator::SortBy(_) => (1, Some(item.clone())),
            Accumulator::Map(_) => (1, None),
        };
        self.put(item);
        self.tasks.push(Task::AfterList(walk, saved, height));
        self.tasks.push(Task::Invoke(arity, height));
    }

    pub(super) fn after_list(
        &mut self,
        mut walk: Box<ListWalk>,
        saved: Option<Value>,
        height: Height,
    ) -> Result<()> {
        match (&mut walk.acc, self.value()?, saved) {
            (Accumulator::Map(out), v, None) => out.push(v),
            (Accumulator::Filter(out), Value::Bool(keep), Some(item)) => {
                if keep {
                    out.push(item);
                }
            }
            (Accumulator::Fold(acc), next, None) => *acc = next,
            (Accumulator::SortBy(keys), key, Some(item)) => keys.push((key, item)),
            _ => return Err(fault("invalid collection callback result")),
        }
        self.next_item(walk, height);
        Ok(())
    }
}
