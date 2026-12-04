use risp_kernel::{Error, Kind, Node, Tree};

pub(crate) fn error(t: &Tree, kind: Kind, message: impl Into<String>) -> Error {
    Error {
        kind,
        offset: t.start,
        message: message.into(),
    }
}

pub(crate) fn atom(text: impl Into<String>) -> Tree {
    Tree {
        start: 0,
        end: 0,
        node: Node::Atom(text.into()),
    }
}

pub(crate) fn list(items: Vec<Tree>) -> Tree {
    Tree {
        start: 0,
        end: 0,
        node: Node::List(items),
    }
}

pub(crate) fn form(head: &str, items: impl IntoIterator<Item = Tree>) -> Tree {
    list(std::iter::once(atom(head)).chain(items).collect())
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
