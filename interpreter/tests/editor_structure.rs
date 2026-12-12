//! BDD scenarios for the exact byte ranges consumed by the native editor.
#[path = "../src/editor/structure.rs"]
mod structure;

use std::ffi::{c_int, c_void, CStr, CString};

type Record = (usize, usize, c_int, c_int);

unsafe extern "C" fn receive(ctx: *mut c_void, a: c_int, b: c_int, parent: c_int, kind: c_int) {
    let rows = unsafe { &mut *ctx.cast::<Vec<Record>>() };
    rows.push((a as usize, b as usize, parent, kind));
}

fn collect(source: &CStr) -> Option<Vec<Record>> {
    let mut rows = Vec::<Record>::new();
    let ctx = (&mut rows as *mut Vec<Record>).cast();
    let ok = unsafe { structure::ed_structure(source.as_ptr(), ctx, Some(receive)) };
    match ok {
        1 => Some(rows),
        0 => {
            assert!(rows.is_empty(), "cannot display a stale partial tree");
            None
        }
        _ => panic!("unexpected view status"),
    }
}

fn spans(source: &str) -> Option<Vec<Record>> {
    collect(&CString::new(source).unwrap())
}

#[test]
fn given_strings_comments_and_empty_lists_when_projecting_then_preserve_their_exact_spans() {
    let source = concat!(
        "#!/usr/bin/env risp\r\n; preface )\n",
        "(f; no space\r\n () (g \"雪 (x) ; \\\"y\\\"\") ; tail\n)",
        "; outside\n(; only comment\n) #t",
    );
    let rows = spans(source).unwrap();
    let labels: Vec<_> = rows
        .iter()
        .map(|&(a, b, p, k)| (&source[a..b], p, k))
        .collect();
    assert_eq!(
        labels,
        vec![
            ("#!/usr/bin/env risp", -1, 3),
            ("; preface )", -1, 3),
            (
                "(f; no space\r\n () (g \"雪 (x) ; \\\"y\\\"\") ; tail\n)",
                -1,
                1
            ),
            ("f", 2, 0),
            ("; no space", 2, 3),
            ("()", 2, 1),
            ("(g \"雪 (x) ; \\\"y\\\"\")", 2, 1),
            ("g", 6, 0),
            ("\"雪 (x) ; \\\"y\\\"\"", 6, 2),
            ("; tail", 2, 3),
            ("; outside", -1, 3),
            ("(; only comment\n)", -1, 1),
            ("; only comment", 11, 3),
            ("#t", -1, 0),
        ]
    );
}

#[test]
fn given_duplicate_subtrees_when_replacing_the_second_then_only_that_range_changes() {
    let mut draft = "(pair (print \"雪\")  ; note\n  (print \"雪\"))\n".to_owned();
    let rows = spans(&draft).unwrap();
    let (start, end, parent, kind) = rows[6];
    assert_eq!((parent, kind), (0, 1));
    assert_eq!(&draft[start..end], "(print \"雪\")");
    draft.replace_range(start..end, "(g 3)");
    assert_eq!(draft, "(pair (print \"雪\")  ; note\n  (g 3))\n");
    let (start, end, _, _) = spans(&draft).unwrap()[8];
    assert_eq!(&draft[start..end], "3");
}

#[test]
fn given_partial_input_when_reading_then_emit_nothing_until_the_tree_is_complete() {
    for draft in [
        "(ok) (",
        "(ok) )",
        "(ok) \"unfinished",
        "(ok) \"bad\\q\"",
        "(ok) ?",
    ] {
        assert!(spans(draft).is_none());
    }
    assert!(collect(c"\xff").is_none());
    assert!(spans("  \n\t").unwrap().is_empty());
    assert_eq!(spans("#!risp").unwrap(), [(0, 6, -1, 3)]);
    assert_eq!(spans(";").unwrap(), [(0, 1, -1, 3)]);
}

#[test]
fn given_large_drafts_when_switching_notation_then_enforce_limits_before_publishing() {
    let nested = |n| format!("{}x{}", "(".repeat(n), ")".repeat(n));
    assert_eq!(spans(&nested(96)).unwrap().len(), 97);
    assert!(spans(&nested(97)).is_none());
    assert!(spans(&"(".repeat(1 << 20)).is_none());
    assert_eq!(spans(&"()".repeat(10_000)).unwrap().len(), 10_000);
    assert!(spans(&"x ".repeat(10_001)).is_none());
    assert!(spans(&";\n".repeat(10_001)).is_none());
    assert!(spans(&" ".repeat((1 << 20) + 1)).is_none());
    let quoted = format!("; {}\n\"{}\"", ")".repeat(400), "(".repeat(400));
    assert_eq!(spans(&quoted).unwrap().len(), 2);
}
