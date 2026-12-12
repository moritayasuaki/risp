#include "../../editor/structural_edits.hpp"
#include <cassert>
#include <cstdlib>
#include <iostream>

using risp_edit::Placement;

static void check(std::string source, std::string form, std::string target, Placement where,
                  std::string expected) {
    const int a = static_cast<int>(source.find(form));
    const int b = static_cast<int>(source.find(target));
    assert(a >= 0 && b >= 0);
    auto c = target.empty() ? risp_edit::duplicate(source, a, a + form.size())
                            : risp_edit::move(source, a, a + form.size(), b, b + target.size(), where);
    if (!c) {
        std::cerr << "No edit for " << source << " -> " << expected << '\n';
        std::abort();
    }
    const auto original = source;
    const auto old = source.substr(c->start, c->end - c->start);
    source.replace(c->start, c->end - c->start, c->text);
    if (source != expected) {
        std::cerr << "Got " << source << " expected " << expected << '\n';
        std::abort();
    }
    assert(source.substr(c->select_start, c->select_end - c->select_start) == form);
    if (target.empty())
        assert(c->select_start > a);
    assert(source.replace(c->start, c->text.size(), old) == original);
}

int main() {
    using P = Placement;
    auto edit = risp_edit::replace("(pair(a)b)", 5, 8, "x", 5, 6);
    assert(edit.text == " x " && edit.select_start == 6 && edit.select_end == 7);
    assert(risp_edit::replace("(pair(a)b)", 5, 8, "", 5, 5).text == " ");
    assert(risp_edit::replace("(pair(a)b)", 5, 8, "(x)", 5, 8).text == "(x)");
    assert(risp_edit::replace("(pair(a)b)", 8, 8, " x", 9, 10).text == " x ");
    // A single splice handles both directions and doesn't glue neighboring tokens.
    check("(pair x y)", "x", "y", P::After, "(pair y x)");
    check("(pair x y)", "y", "x", P::Before, "(pair y x)");
    check("(f x(g)y)", "(g)", "f", P::Before, "((g) f x y)");
    check("(f x(g)y)", "y", "(g)", P::Before, "(f x y (g))");
    check("(f x y)", "x", "(f x y)", P::Inside, "(f y x)");
    check("(f (g x) y)", "x", "(g x)", P::After, "(f (g) x y)");
    check("(f x () y)", "x", "()", P::Inside, "(f (x) y)");
    check("(f (g x) y)", "y", "(g x)", P::Inside, "(f (g x y))");

    // Comments, line endings and UTF-8 literals belong to the source.
    check("(begin\r\n  (f)\r\n  (g))", "(g)", "(f)", P::Before, "(begin\r\n  (g)\r\n  (f))");
    check("(begin\n  (f) ; first\n  (g)\n  (h))", "(h)", "(f)", P::After,
          "(begin\n  (f) ; first\n  (h)\n  (g))");
    check("(f)\n(begin\n  (g)\n)\n", "(f)", "(begin\n  (g)\n)", P::Inside, "(begin\n  (g)\n  (f)\n)\n");
    check("(f)\n(begin\n  (g))\n", "(f)", "(begin\n  (g))", P::Inside, "(begin\n  (g)\n  (f))\n");
    check("(f)\n(g) ; comment", "(f)", "(g)", P::After, "(g) ; comment\n(f)");
    check("(f)\n(g)", "(g)", "(f)", P::Before, "(g)\n(f)");
    check("(pair \"雪; ()\" (x))", "\"雪; ()\"", "", P::After, "(pair \"雪; ()\" \"雪; ()\" (x))");
    check("#!/usr/bin/env risp\n(print \"雪\")\n", "(print \"雪\")", "", P::After,
          "#!/usr/bin/env risp\n(print \"雪\")\n(print \"雪\")\n");
    check("(begin ; stay\n  (print \"雪\"))", "(print \"雪\")", "(begin ; stay\n  (print \"雪\"))",
          P::After, "(begin ; stay\n  )\n(print \"雪\")");

    // Refuse cycles, spurious reformatting from a click, and stale byte ranges.
    std::string s = "(f (g x)  y)";
    assert(!risp_edit::move(s, 3, 8, 4, 5, P::Before));
    assert(!risp_edit::move(s, 3, 8, 3, 8, P::Inside));
    assert(!risp_edit::move(s, 3, 8, 10, 11, P::Before));
    assert(!risp_edit::move(s, 10, 11, 3, 8, P::After));
    assert(!risp_edit::move(s, 10, 11, 0, 12, P::Inside));
    assert(!risp_edit::move(s, 10, 11, 4, 5, P::Inside));
    assert(!risp_edit::move(s, -1, 8, 4, 5, P::After));
    assert(!risp_edit::move(s, 3, 8, 4, 11, P::Before));
    assert(!risp_edit::move("(f x ;x\n y)", 3, 4, 9, 10, P::Before));
    assert(!risp_edit::duplicate(s, 0, 0));
    assert(!risp_edit::duplicate(s, 4, 99));
    assert(!risp_edit::duplicate("\"雪\"", 0, 2));
}
