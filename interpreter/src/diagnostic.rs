//! Stable diagnostics shared by command-line tools, editors, and restricted programs.
use crate::{modules::LoadedSource, Error, Kind};
use risp_kernel::{diagnostic_wire as wire, Node, SourceLocation, Tree};
use std::collections::BTreeMap;
pub use wire::json_string;

pub(crate) fn annotate(mut error: Error, label: &str, source: &str) -> Error {
    let mut at = error.offset.min(source.len());
    while !source.is_char_boundary(at) {
        at -= 1;
    }
    let before = &source[..at];
    let start = before.rfind('\n').map_or(0, |pos| pos + 1);
    let line = before.bytes().filter(|b| *b == b'\n').count() + 1;
    let prefix = &source[start..at];
    let column = prefix.chars().count() + 1;
    let original = source[start..]
        .split('\n')
        .next()
        .unwrap_or("")
        .trim_end_matches('\r');
    let gutter = line.to_string().len();
    let mut indent = String::new();
    let mut excerpt = String::new();
    for (i, ch) in original.char_indices() {
        if ch == '\t' {
            excerpt.push(ch);
            if i < prefix.len() {
                indent.push(ch);
            }
        } else if ch.is_control() {
            let spelling = ch.escape_default().to_string();
            if i < prefix.len() {
                indent.push_str(&" ".repeat(spelling.len()));
            }
            excerpt.push_str(&spelling);
        } else {
            excerpt.push(ch);
            if i < prefix.len() {
                indent.push(' ');
            }
        }
    }
    error.location = Some(Box::new(SourceLocation {
        file: label.to_owned(),
        line,
        column,
        excerpt: format!("{line} | {excerpt}\n{:gutter$} | {indent}^", ""),
    }));
    error
}

pub fn json(error: &Error) -> String {
    let code = match error.kind {
        Kind::ReadError => "risp.read",
        Kind::FrontError => "risp.front",
        Kind::StaticError => "risp.static",
        Kind::InterfaceError => "risp.interface",
        Kind::HostError => "risp.host",
        Kind::Limit => "risp.limit",
        Kind::RuntimeFault => "risp.runtime",
    };
    let site = error
        .location
        .as_ref()
        .map(|s| (s.file.as_str(), s.line, s.column));
    wire::json(
        code,
        &format!("{:?}", error.kind),
        &error.message,
        error.offset,
        site,
    )
}

/// Report only events obtained from the host's denial recorder. A Risp error string
/// and a genuine rejected host call are distinct, even if their text happens to match.
pub fn report_denial(input: &LoadedSource, site: usize, reason: &str, json: bool) {
    let error = input.locate(Error::new(Kind::HostError, site, reason));
    let origin = error
        .location
        .as_ref()
        .map(|s| (s.file.as_str(), s.line, s.column));
    wire::denial(error.offset, origin, reason, json);
}

/// Retain only locations of host expressions in a distributable executable.
/// Neither copies of the source files nor access to the original checkout are needed.
pub(crate) fn native_sites(input: &LoadedSource) -> crate::Result<Vec<risp_compiler::SourceSite>> {
    fn visit(tree: &Tree, sites: &mut Vec<usize>) {
        if let Node::List(nodes) = &tree.node {
            if let Ok((head, _)) = tree.form() {
                if risp_kernel::HostEffect::from_name(head).is_some()
                    || risp_kernel::RecordFormat::operation(head).is_some()
                {
                    sites.push(tree.start);
                }
            }
            for child in nodes {
                visit(child, sites);
            }
        }
    }
    let mut sites = Vec::new();
    for tree in risp_kernel::read(input.source())? {
        visit(&tree, &mut sites);
    }
    let mut locations = Vec::with_capacity(sites.len());
    let mut line_starts = BTreeMap::new();
    for site in sites {
        let (file, text, offset) = input.origin_at(site);
        let starts = line_starts.entry(file).or_insert_with(|| {
            std::iter::once(0)
                .chain(text.match_indices('\n').map(|(pos, _)| pos + 1))
                .collect::<Vec<_>>()
        });
        let line = starts.partition_point(|start| *start <= offset);
        let column = text[starts[line - 1]..offset].chars().count() + 1;
        locations.push(risp_compiler::SourceSite {
            site,
            offset,
            file: file.into(),
            line,
            column,
        });
    }
    Ok(locations)
}
