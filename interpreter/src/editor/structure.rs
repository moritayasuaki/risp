//! Map the kernel reader's syntax to byte ranges in the editable buffer.
//! This reads syntax without evaluating the draft or loading its imports.
use risp_kernel::{Node, Tree};
use std::ffi::{c_char, c_int, c_void, CStr};

const MAX_BYTES: usize = 1024 * 1024;
const MAX_NODES: usize = 10_000;
const MAX_DEPTH: usize = 96;

type Add = unsafe extern "C" fn(*mut c_void, c_int, c_int, c_int, c_int);

// Discriminants form the interface to the native renderer.
#[repr(i32)]
enum Kind {
    Atom = 0,
    List = 1,
    String = 2,
    Comment = 3,
}

struct Span {
    start: usize,
    end: usize,
    parent: c_int,
    kind: Kind,
}

fn delimiter(byte: u8) -> bool {
    matches!(
        byte,
        b' ' | b'\n' | b'\r' | b'\t' | b'(' | b')' | b'"' | b';'
    )
}

// Bound allocation *before* the reader builds its tree, including drafts
// consisting of thousands of tiny forms. Only the reader validates syntax.
// Keep the comments that the reader would otherwise discard.
fn scan(source: &str) -> Option<Vec<(usize, usize)>> {
    if source.len() > MAX_BYTES {
        return None;
    }
    let mut comments = Vec::new();
    let mut nodes = 0;
    let mut depth = 0usize;
    let mut bytes = source.bytes().enumerate().peekable();
    while let Some((start, ch)) = bytes.next() {
        match ch {
            b' ' | b'\n' | b'\r' | b'\t' => continue,
            b')' => {
                depth = depth.checked_sub(1)?;
                continue;
            }
            b'(' => {
                depth += 1;
                if depth > MAX_DEPTH {
                    return None;
                }
            }
            b'"' => loop {
                match bytes.next()?.1 {
                    b'\\' => {
                        bytes.next()?;
                    }
                    b'"' => break,
                    _ => {}
                }
            },
            _ if ch == b';' || (start == 0 && source.starts_with("#!")) => {
                let end = bytes
                    .find(|&(_, b)| b == b'\n')
                    .map_or(source.len(), |p| p.0);
                let end = end - usize::from(source.as_bytes()[end - 1] == b'\r');
                comments.push((start, end));
            }
            _ => while bytes.next_if(|&(_, b)| !delimiter(b)).is_some() {},
        }
        nodes += 1;
        if nodes > MAX_NODES {
            return None;
        }
    }
    (depth == 0).then_some(comments)
}

struct Projection {
    offset: usize,
    comments: std::iter::Peekable<std::vec::IntoIter<(usize, usize)>>,
    spans: Vec<Span>,
}

impl Projection {
    fn comments_before(&mut self, limit: usize, parent: c_int) {
        while let Some((start, end)) = self.comments.next_if(|&(start, _)| start < limit) {
            self.spans.push(Span {
                start,
                end,
                parent,
                kind: Kind::Comment,
            });
        }
    }

    fn visit(&mut self, forms: &[Tree], limit: usize, parent: c_int) {
        for tree in forms {
            let start = self.offset + tree.start;
            let end = self.offset + tree.end;
            self.comments_before(start, parent);
            let index = self.spans.len() as c_int;
            let kind = match tree.node {
                Node::Atom(_) => Kind::Atom,
                Node::List(_) => Kind::List,
                Node::String(_) => Kind::String,
            };
            self.spans.push(Span {
                start,
                end,
                parent,
                kind,
            });
            if let Node::List(children) = &tree.node {
                self.visit(children, end, index);
            }
        }
        self.comments_before(limit, parent);
    }
}

fn project(source: &str) -> Option<Vec<Span>> {
    let comments = scan(source)?;
    // Skip a shebang exactly as the module loader does. Keep its original
    // spelling as a comment and restore the byte offset on every reader span.
    let offset = if source.starts_with("#!") {
        source.find('\n').unwrap_or(source.len())
    } else {
        0
    };
    let forms = risp_kernel::read(&source[offset..]).ok()?;
    let mut projection = Projection {
        offset,
        comments: comments.into_iter().peekable(),
        spans: Vec::new(),
    };
    projection.visit(&forms, source.len(), -1);
    (projection.spans.len() <= MAX_NODES).then_some(projection.spans)
}

/// Emit preorder records with half-open byte ranges. No callbacks are made
/// if the draft is malformed or exceeds the visual editor's budgets.
///
/// # Safety
/// The source must be a readable NUL-terminated string. The callback must
/// accept the supplied context for the duration of this call and never unwind.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ed_structure(
    source: *const c_char,
    context: *mut c_void,
    add: Option<Add>,
) -> c_int {
    let Some(add) = add else { return 0 };
    if source.is_null() {
        return 0;
    }
    let Ok(Some(spans)) = std::panic::catch_unwind(|| {
        let source = unsafe { CStr::from_ptr(source) };
        project(source.to_str().ok()?)
    }) else {
        return 0;
    };
    for span in spans {
        unsafe {
            add(
                context,
                span.start as c_int,
                span.end as c_int,
                span.parent,
                span.kind as c_int,
            )
        };
    }
    1
}
