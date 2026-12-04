//! Forward definite initialization and backward loan liveness on a structured,
//! event graph. Forks join their arms; loops compute an invariant at the header.
use crate::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) enum Event {
    Bind(Place, Type),
    Value(Place, Type, bool),
    Issue(Id, Place, Type, bool),
    Assign(Place, Type, bool),
    Use(Id, bool),
    Dispatch(Vec<Id>),
}
#[derive(Clone, Debug)]
pub(super) enum Flow {
    At(usize, Event),
    Fork(Vec<Vec<Flow>>),
    // After each checked binding, failure skips all remaining block segments.
    Checked(Vec<Vec<Flow>>),
    Loop(Vec<Flow>),
}
pub(super) type Loans = BTreeMap<Id, (Place, bool)>;
fn leaves(p: &Place, t: &Type, items: &mut Vec<Place>) {
    if let Type::Pair(a, b) = t {
        for (i, k) in [a, b].iter().enumerate() {
            let mut q = p.clone();
            q.fields.push(i);
            leaves(&q, k, items)
        }
    } else {
        items.push(p.clone())
    }
}
fn initialized(seq: &[Flow], state: &mut BTreeSet<Place>) -> Result<()> {
    for node in seq {
        match node {
            Flow::Loop(body) => loop {
                let mut after = state.clone();
                initialized(body, &mut after)?;
                let before = state.len();
                state.retain(|p| after.contains(p));
                if state.len() == before {
                    break;
                }
            },
            Flow::Checked(segments) => {
                let mut guaranteed = state.clone();
                for segment in segments {
                    initialized(segment, state)?;
                    guaranteed.retain(|p| state.contains(p));
                }
                *state = guaranteed;
            }
            Flow::Fork(arms) => {
                let mut joined: Option<BTreeSet<Place>> = None;
                for arm in arms {
                    let mut set = state.clone();
                    initialized(arm, &mut set)?;
                    match &mut joined {
                        Some(prev) => prev.retain(|k| set.contains(k)),
                        None => joined = Some(set),
                    }
                }
                if let Some(joined) = joined {
                    *state = joined
                }
            }
            Flow::At(at, event) => {
                let (p, t, need, remove, restore) = match event {
                    Event::Bind(p, t) => (p, t, false, false, true),
                    Event::Issue(_, p, t, _) => (p, t, true, false, false),
                    Event::Value(p, t, copy) => (p, t, true, !copy, false),
                    Event::Assign(p, t, replace) => (p, t, *replace, false, true),
                    _ => continue,
                };
                let mut xs = vec![];
                leaves(p, t, &mut xs);
                if need && xs.iter().any(|x| !state.contains(x)) {
                    return Err(err(
                        Kind::StaticError,
                        *at,
                        "access to a possibly moved place",
                    ));
                }
                if remove {
                    for x in &xs {
                        state.remove(x);
                    }
                }
                if restore {
                    state.extend(xs)
                }
            }
        }
    }
    Ok(())
}
fn live(seq: &[Flow], active: &mut BTreeSet<Id>, loans: &Loans) -> Result<()> {
    for n in seq.iter().rev() {
        match n {
            Flow::Loop(body) => loop {
                let mut before = active.clone();
                live(body, &mut before, loans)?;
                let count = active.len();
                active.extend(before);
                if active.len() == count {
                    break;
                }
            },
            Flow::Checked(segments) => {
                let after = active.clone();
                for segment in segments.iter().rev() {
                    live(segment, active, loans)?;
                    active.extend(&after);
                }
            }
            Flow::Fork(arms) => {
                let mut joined = BTreeSet::new();
                for arm in arms {
                    let mut branch = active.clone();
                    live(arm, &mut branch, loans)?;
                    joined.extend(branch)
                }
                *active = joined
            }
            Flow::At(at, event) => {
                let (p, exclusive, authorized) = match event {
                    Event::Dispatch(pins) => {
                        active.extend(pins);
                        continue;
                    }
                    Event::Bind(..) => continue,
                    Event::Issue(id, p, _, unique) => {
                        active.remove(id);
                        (p, *unique, None)
                    }
                    Event::Value(p, _, copy) => (p, !copy, None),
                    Event::Assign(p, ..) => (p, true, None),
                    Event::Use(g, write) => {
                        active.insert(*g);
                        (&loans[g].0, *write, Some(g))
                    }
                };
                for g in active.iter().filter(|g| Some(*g) != authorized) {
                    let (q, unique) = &loans[g];
                    if p.root == q.root
                        && (p.fields.starts_with(&q.fields) || q.fields.starts_with(&p.fields))
                        && (exclusive || *unique)
                    {
                        return Err(err(
                            Kind::StaticError,
                            *at,
                            "access conflicts with live loan",
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}
pub(super) fn check(seq: &[Flow], loans: &Loans) -> Result<()> {
    initialized(seq, &mut BTreeSet::new())?;
    live(seq, &mut BTreeSet::new(), loans)
}

/// A data-only projection of the resolved graph used by the Rust checker. Each
/// branch ends at the same continuation. Node 0 is the terminal observation.
struct AuditGraph<'a> {
    nodes: Vec<String>,
    leaves: BTreeSet<Place>,
    indices: BTreeMap<Id, usize>,
    table: &'a Loans,
}

fn path(p: &Place) -> String {
    format!("[{}, {:?}]", p.root, p.fields)
}

impl AuditGraph<'_> {
    fn node(&mut self, memory: &str, loan: &str, successors: &[usize]) -> usize {
        let index = self.nodes.len();
        self.nodes.push(format!(
            r#"{{"memory":{memory},"loan":{loan},"succ":{successors:?}}}"#
        ));
        index
    }

    fn sequence(&mut self, flow: &[Flow], mut tail: usize) -> usize {
        for point in flow.iter().rev() {
            match point {
                Flow::Loop(body) => {
                    let header = self.node(r#"["idle"]"#, r#"["pass"]"#, &[]);
                    let body = self.sequence(body, header);
                    self.nodes[header] =
                        format!(r#"{{"memory":["idle"],"loan":["pass"],"succ":[{body},{tail}]}}"#);
                    tail = header;
                }
                Flow::Checked(segments) => {
                    let exit = tail;
                    for segment in segments.iter().rev() {
                        let on_success = self.sequence(segment, tail);
                        tail = self.node(r#"["idle"]"#, r#"["pass"]"#, &[on_success, exit]);
                    }
                }
                Flow::Fork(arms) => {
                    let heads: Vec<_> = arms.iter().map(|arm| self.sequence(arm, tail)).collect();
                    tail = self.node(r#"["idle"]"#, r#"["pass"]"#, &heads);
                }
                Flow::At(_, event) => {
                    let idle = r#"["idle"]"#.to_string();
                    let pass = r#"["pass"]"#.to_string();
                    let (m, g) = match event {
                        Event::Bind(p, t) => {
                            let mut parts = Vec::new();
                            leaves(p, t, &mut parts);
                            self.leaves.extend(parts);
                            (format!(r#"["assign",{}]"#, p.root), pass)
                        }
                        Event::Value(p, _, copy) => (
                            format!(r#"["{}",{}]"#, if *copy { "read" } else { "move" }, path(p)),
                            format!(r#"["owner",{},{}]"#, path(p), !copy),
                        ),
                        Event::Issue(id, p, _, _) => (
                            format!(r#"["read",{}]"#, path(p)),
                            format!(r#"["issue",{},{}]"#, self.indices[id], path(p)),
                        ),
                        Event::Assign(p, _, replace) => (
                            if *replace {
                                format!(r#"["replace",{}]"#, path(p))
                            } else {
                                format!(r#"["assign",{}]"#, p.root)
                            },
                            format!(r#"["owner",{},true]"#, path(p)),
                        ),
                        Event::Use(id, write) => {
                            (idle, format!(r#"["use",{},{}]"#, self.indices[id], write))
                        }
                        Event::Dispatch(pins) => {
                            let ids: Vec<_> = pins.iter().map(|id| self.indices[id]).collect();
                            (idle, format!(r#"["dispatch",{ids:?}]"#))
                        }
                    };
                    tail = self.node(&m, &g, &[tail]);
                }
            }
        }
        tail
    }
}

impl Function {
    /// Serialize the exact static analysis inputs as inert JSON for the Lean
    /// checker. A generic parameter contributes one abstract ground-leaf origin.
    /// For a via loan we export its entire conservative footprint.
    pub fn flow_graph_json(&self) -> String {
        let indices = self
            .loans
            .keys()
            .enumerate()
            .map(|(i, id)| (*id, i))
            .collect();
        let mut graph = AuditGraph {
            nodes: Vec::new(),
            leaves: BTreeSet::new(),
            indices,
            table: &self.loans,
        };
        let exit = graph.node(r#"["idle"]"#, r#"["pass"]"#, &[]);
        let mut entry = graph.sequence(&self.flow, exit);
        for formal in self
            .signature
            .params
            .iter()
            .rev()
            .filter(|p| p.mode == Mode::Shared)
        {
            let g = format!(
                r#"["issue",{},{}]"#,
                graph.indices[&formal.id],
                path(&graph.table[&formal.id].0)
            );
            entry = graph.node(r#"["idle"]"#, &g, &[entry]);
        }
        let leaves = graph.leaves.iter().map(path).collect::<Vec<_>>().join(",");
        let loans = graph
            .table
            .values()
            .map(|(p, u)| format!("[{},{}]", path(p), u))
            .collect::<Vec<_>>()
            .join(",");
        let nodes = graph.nodes.join(",");
        format!(r#"{{"entry":{entry},"leaves":[{leaves}],"loans":[{loans}],"nodes":[{nodes}]}}"#)
    }
}
