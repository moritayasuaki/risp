//! A shallow source list can produce a very deep runtime cons chain. Operations
//! on owned datum trees use explicit worklists, including early-error cleanup.
use crate::Datum;
use std::fmt::Write;
use std::mem;

impl Datum {
    /// Render a binary constructor language in left-to-right order. The callback
    /// prints only atoms. Host transport and the native emitter share this walk.
    pub fn render(
        &self,
        open: &str,
        separator: &str,
        close: &str,
        mut atom: impl FnMut(&Datum, &mut String),
    ) -> String {
        enum Part<'a> {
            Node(&'a Datum),
            Text(&'a str),
        }
        let mut result = String::new();
        let mut work = vec![Part::Node(self)];
        while let Some(part) = work.pop() {
            match part {
                Part::Text(text) => result.push_str(text),
                Part::Node(Datum::Cons(h, t)) => {
                    result.push_str(open);
                    work.extend([
                        Part::Text(close),
                        Part::Node(t),
                        Part::Text(separator),
                        Part::Node(h),
                    ]);
                }
                Part::Node(d) => atom(d, &mut result),
            }
        }
        result
    }
    pub(crate) fn take_children(&mut self) -> Option<(Datum, Datum)> {
        match self {
            Datum::Cons(h, t) => Some((
                mem::replace(&mut **h, Datum::Nil),
                mem::replace(&mut **t, Datum::Nil),
            )),
            _ => None,
        }
    }
    fn detach_branches(&mut self, work: &mut Vec<Datum>) {
        if let Datum::Cons(h, t) = self {
            for child in [h, t] {
                if matches!(**child, Datum::Cons(..)) {
                    work.push(mem::replace(&mut **child, Datum::Nil));
                }
            }
        }
    }
}
impl Drop for Datum {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.detach_branches(&mut work);
        while let Some(mut branch) = work.pop() {
            branch.detach_branches(&mut work);
        }
    }
}
impl Clone for Datum {
    fn clone(&self) -> Self {
        enum Task<'a> {
            Visit(&'a Datum),
            Cons,
        }
        let mut tasks = vec![Task::Visit(self)];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            let value = match task {
                Task::Visit(Datum::Cons(h, t)) => {
                    tasks.extend([Task::Cons, Task::Visit(t), Task::Visit(h)]);
                    continue;
                }
                Task::Cons => {
                    let t = values.pop().unwrap();
                    let h = values.pop().unwrap();
                    Datum::Cons(Box::new(h), Box::new(t))
                }
                Task::Visit(Datum::Nil) => Datum::Nil,
                Task::Visit(Datum::Num(n)) => Datum::Num(*n),
                Task::Visit(Datum::Bool(b)) => Datum::Bool(*b),
                Task::Visit(Datum::Sym(s)) => Datum::Sym(s.clone()),
            };
            values.push(value);
        }
        values.pop().unwrap()
    }
}
impl PartialEq for Datum {
    fn eq(&self, other: &Self) -> bool {
        let mut work = vec![(self, other)];
        while let Some(pair) = work.pop() {
            match pair {
                (Datum::Nil, Datum::Nil) => (),
                (Datum::Bool(a), Datum::Bool(b)) if a == b => (),
                (Datum::Num(a), Datum::Num(b)) if a == b => (),
                (Datum::Sym(a), Datum::Sym(b)) if a == b => (),
                (Datum::Cons(a, b), Datum::Cons(c, d)) => work.extend([(&**b, &**d), (&**a, &**c)]),
                _ => return false,
            }
        }
        true
    }
}
impl Eq for Datum {}
impl std::fmt::Debug for Datum {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.render("Cons(", ", ", ")", |d, s| match d {
            Self::Nil => s.push_str("Nil"),
            Self::Bool(b) => write!(s, "Bool({b})").unwrap(),
            Self::Num(n) => write!(s, "Num({n})").unwrap(),
            Self::Sym(a) => write!(s, "Sym({a:?})").unwrap(),
            Self::Cons(..) => unreachable!(),
        }))
    }
}
