//! Exercise the editor's read-only projections without a display.
use risp_interpreter::repl::views::render;

const MODES: [&str; 7] = [
    "dom", "blocks", "ellipsis", "indent", "math", "category", "hands",
];

#[test]
fn given_a_shebang_and_a_quoted_list_when_switching_views_then_literals_stay_data() {
    let source = "#!/usr/bin/env risp\n; (ignored)\n(print \"雪 (x) ; \\\"y\\\"\")";
    let mut views = std::collections::BTreeSet::new();
    for mode in MODES {
        let output = render(source, mode, source.find('雪').unwrap()).unwrap();
        assert!(output.contains(r#""雪 (x) ; \"y\"""#), "{mode}\n{output}");
        assert!(
            !output.contains("ignored") && !output.contains("#!"),
            "{output}"
        );
        assert!(
            views.insert(output.split_once('\n').unwrap().1.to_owned()),
            "{mode}"
        );
    }
}

#[test]
fn given_nested_calls_then_structural_views_keep_lists_distinct_from_atoms() {
    let source = "(pair x (x))";
    let dom = render(source, "dom", 0).unwrap();
    assert!(
        dom.contains("├─ atom  x") && dom.contains("└─ list"),
        "{dom}"
    );
    let blocks = render(source, "blocks", 0).unwrap();
    assert!(
        blocks.contains("╭─ pair") && blocks.contains("│  ╭─ x"),
        "{blocks}"
    );
    let indent = render(source, "indent", 0).unwrap();
    assert!(indent.contains("▾ pair\n  x\n  ▾ x"), "{indent}");
    assert!(!indent.contains(['(', ')']));
    let hand = render(source, "hands", 0).unwrap();
    assert!(
        hand.contains("[♠ pair] [♦ x] [♣ #2]") && hand.contains("#2  [♠ x]"),
        "{hand}"
    );
}

#[test]
fn moving_the_caret_changes_which_branch_is_expanded() {
    let source = "(def cold () () Unit (print \"雪\"))\n(def warm () () Unit (print \"sun\"))";
    let show = |where_| render(source, "ellipsis", where_).unwrap();
    let cold = show(source.find('雪').unwrap());
    assert!(
        cold.contains('雪') && cold.contains("(def warm …)") && !cold.contains("sun"),
        "{cold}"
    );
    let warm = show(source.find("sun").unwrap());
    assert!(
        warm.contains("sun") && warm.contains("(def cold …)") && !warm.contains('雪'),
        "{warm}"
    );
}

#[test]
fn formulas_and_flow_diagrams_show_composition_but_do_not_execute_quoted_calls() {
    let source = "(def inc () ((x U32)) U32 (add x 1))\n(is-zero (inc 4))\n(quote (add 8 9))";
    let math = render(source, "math", 0).unwrap();
    assert!(math.contains("inc(𝑥 ∈ U32) → U32"), "{math}");
    assert!(
        math.contains("𝑥 + 1") && math.contains("inc(4) = 0"),
        "{math}"
    );
    let diagram = render(source, "category", 0).unwrap();
    assert!(diagram.contains("inc(x ∈ U32) → U32"), "{diagram}");
    assert!(diagram.contains("4 ─→ inc ─→ is-zero"), "{diagram}");
    assert!(diagram.contains("⟨x, 1⟩ ─→ add"), "{diagram}");
    for text in [math, diagram] {
        assert!(text.contains("(add 8 9)"), "{text}");
    }
}

#[test]
fn when_reviewing_a_factory_then_the_returned_function_has_its_own_signature() {
    let writer = include_str!("../../examples/factory-io.risp");
    for mode in ["math", "category"] {
        let view = render(writer, mode, 0).unwrap();
        assert!(
            view.contains("writer(path ∈ String) → (String → Unit)"),
            "{view}"
        );
        assert!(view.contains("λ(text ∈ String) → Unit"), "{view}");
        assert!(
            view.contains("factory ∈ (String → (String → Unit))"),
            "{view}"
        );
    }
}

#[test]
fn given_incomplete_or_large_input_then_report_the_problem_or_truncate_safely() {
    assert!(render("(", "dom", 0)
        .unwrap_err()
        .to_string()
        .contains("unclosed"));
    assert!(render("()", "unknown", 0).is_err());
    let source = "(print \"雪\")\n".repeat(20_000);
    let output = render(&source, "dom", 0).unwrap();
    assert!(output.len() < 256 * 1024 && output.contains("truncated"));
    let malformed = format!("(print \"{}", "雪".repeat(120_000));
    let error = render(&malformed, "math", 0).unwrap_err().to_string();
    assert!(error.len() < 256 * 1024 && error.contains("unclosed"));
    let deep = format!("{}x{}", "(f ".repeat(256), ")".repeat(256));
    for mode in MODES {
        assert!(!render(&deep, mode, usize::MAX).unwrap().is_empty());
    }
}
