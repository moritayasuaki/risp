//! Link both Linux workers' policies to the instructions checked by Lean.
#[path = "../src/repl/linux.rs"]
#[allow(dead_code, unused_imports)]
mod linux;

#[cfg(target_os = "linux")]
use risp_interpreter::repl;

use std::fmt::Write;
use std::mem::{offset_of, size_of};

fn images() -> String {
    // Both supported Linux ABIs are little endian. Serialize the fields in
    // sock_filter order without reading the host representation as raw memory.
    let mut text = String::from(
        "-- One little-endian 64-bit word per classic BPF instruction.\n\
         -- Checked against filter() by interpreter/tests/editor_filter.rs.\n\
         namespace Risp.EditorFilter\n",
    );
    for (arch, name) in [(0xc000003e, "x86Image"), (0xc00000b7, "armImage")] {
        writeln!(text, "\ndef {name} : List Nat := [").unwrap();
        for i in linux::filter(arch) {
            let [lo, hi] = i.code.to_le_bytes();
            let [a, b, c, d] = i.k.to_le_bytes();
            let word = u64::from_le_bytes([lo, hi, i.jt, i.jf, a, b, c, d]);
            writeln!(text, "  0x{word:016x},").unwrap();
        }
        text.push_str("]\n");
    }
    text.push_str("\nend Risp.EditorFilter\n");
    text
}

#[test]
fn both_linux_filters_emit_the_exact_images_checked_in_lean() {
    assert_eq!(size_of::<linux::Insn>(), 8);
    assert_eq!(offset_of!(linux::Insn, code), 0);
    assert_eq!(offset_of!(linux::Insn, jt), 2);
    assert_eq!(offset_of!(linux::Insn, jf), 3);
    assert_eq!(offset_of!(linux::Insn, k), 4);
    assert_eq!(images(), include_str!("../lean/EditorFilterImage.lean"));
}
