use risp_kernel::{Error, Kind, Node, Tree};

pub(crate) fn error(t: &Tree, kind: Kind, message: impl Into<String>) -> Error {
    Error::new(kind, t.start, message)
}

pub(crate) fn show(t: &Tree) -> String {
    match &t.node {
        Node::Atom(s) => s.clone(),
        Node::String(s) => risp_kernel::string_literal(s),
        Node::List(xs) => format!("({})", xs.iter().map(show).collect::<Vec<_>>().join(" ")),
    }
}

pub(crate) fn source(trees: &[Tree]) -> String {
    trees.iter().map(show).collect::<Vec<_>>().join("\n")
}
