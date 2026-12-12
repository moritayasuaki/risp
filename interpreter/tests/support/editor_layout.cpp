#include <algorithm>
#include <cassert>
#include <cctype>
#include <cmath>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

enum Action { Source, Blocks, Indent, Math, Category };
using Fl_Font = int;
enum { FL_COURIER, FL_COURIER_BOLD, FL_COURIER_ITALIC, FL_TIMES, FL_TIMES_ITALIC };
static int points;
static void fl_font(Fl_Font, int size) {
    points = size;
}
static double fl_width(const char *s) {
    int characters = 0;
    for (; *s; ++s)
        if ((*s & 0xc0) != 0x80)
            ++characters;
    return characters * points * 0.55;
}

#include "editor_fixtures.hpp"

#include "../../editor/structural_edits.hpp"
#include "../../editor/structure_layout.hpp"

static int find_part(const Structure &s, std::string_view text) {
    for (int i = 0; i < int(s.nodes.size()); ++i)
        if (s.raw(i) == text)
            return i;
    assert(false && "missing source range");
    return -1;
}

// Every drawn child has a reachable target in its parent's rectangle. Even at
// narrow widths, siblings cannot intersect or capture each other's clicks.
static void check_geometry(const Structure &s) {
    assert(s.hit(0, 0) == -1 && s.hit(s.width, s.height) == -1);
    const Rect canvas{0, 0, s.width, s.height};
    for (int i = 0; i < int(s.nodes.size()); ++i) {
        const Part &p = s.nodes[i];
        assert(s.enclosing(p.start, p.end) == i);
        assert(s.enclosing(p.start, p.start) == i);
        assert(s.opening_at(p.start) == (p.group() ? i : -1));
        if (p.list()) {
            assert(s.list_at_paren(p.start) == i);
            assert(s.list_at_paren(p.end - 1) == i);
        } else {
            for (int j = p.start; j < p.end; ++j)
                if (s.source[j] == '(' || s.source[j] == ')')
                    assert(s.list_at_paren(j) == -1);
        }
        if (p.hidden)
            continue;
        const Rect &parent = p.parent < 0 ? canvas : s.nodes[p.parent];
        assert(p.w > 0 && p.h > 0 && parent.contains(p.x, p.y));
        assert(parent.contains(p.x + p.w - 1, p.y + p.h - 1));
        if (p.group()) {
            auto d = p.disclosure;
            assert(d.w > 0 && d.h > 0);
            assert(s.hit(p.x + d.x + d.w / 2, p.y + d.y + d.h / 2) == i);
        } else {
            assert(s.hit(p.x + p.w / 2, p.y + p.h / 2) == i);
        }
        for (int a : p.children) {
            const auto &q = s.nodes[a];
            assert(q.parent == i && q.start > p.start && q.end < p.end);
            assert(q.hidden == p.collapsed);
            if (p.collapsed)
                continue;
            for (int b : p.children)
                if (a < b) {
                    const auto &r = s.nodes[b];
                    assert(q.end <= r.start);
                    assert(q.x + q.w <= r.x || r.x + r.w <= q.x || q.y + q.h <= r.y || r.y + r.h <= q.y);
                }
        }
    }
}

static void check_notation(const Structure &s) {
    const auto &binder = s.nodes[find_part(s, "(x U32)")];
    if (s.notation == Category)
        assert(binder.style != Part::Circuit);
    if (s.notation == Math)
        assert(binder.marks.size() == 1 && binder.marks[0].text == "∈");
    const auto &sum = s.nodes[find_part(s, "(add x 1)")];
    const auto &op = s.nodes[sum.children[0]], &x = s.nodes[sum.children[1]],
               &one = s.nodes[sum.children[2]];
    assert(s.path_label(sum.parent) == "inc");
    assert(s.path_label(x.parent) == "add");
    using P = risp_edit::Placement;
    P where = P::Inside;
    int from = sum.children[2];
    assert(s.drop_target(from, x.x + 1, x.y + 1, where) == sum.children[1] && where == P::Before);
    assert(s.drop_target(from, x.x + x.w - 1, x.y + 1, where) == sum.children[1] && where == P::After);
    assert(s.drop_target(from, sum.x + 12, sum.y + 1, where) == x.parent && where == P::Inside);
    assert(s.drop_target(x.parent, x.x + 1, x.y + 1, where) < 0);
    assert(s.drop_target(from, one.x + 1, one.y + 1, where) < 0);
    assert(s.raw(sum.children[0]) == "add");
    assert(s.nodes[find_part(s, "\"雪 ()\"")].label == "\"雪 ()\"");
    assert(s.nodes[s.head(find_part(s, "(add 2 3)"))].label == "add"); // quoted data
    switch (s.notation) {
        case Blocks:
            assert(sum.style == Part::Piece && op.style == Part::Key);
            break;
        case Indent:
            assert(s.nodes[find_part(s, "()")].label == "∅");
            break;
        case Math:
            assert(op.label == "+" && x.x < op.x && op.x < one.x);
            break;
        case Category:
            assert(sum.style == Part::Circuit && x.x < op.x && one.x < op.x && x.y < one.y);
            break;
        default:
            assert(false);
    }
}

static void check_folds(Structure &s, const std::string &edited, const std::string &replaced) {
    const int text = find_part(s, "\"雪 ()\"");
    const int call = find_part(s, "(inc 41)");
    const int number = find_part(s, "41");
    assert(s.enclosing(s.nodes[number].start, s.nodes[number].end, true) == call);
    s.focus(text);
    s.reflow(180);
    check_geometry(s);
    assert(!s.nodes[text].hidden && s.nodes[call].collapsed && s.nodes[number].hidden);
    // A manually folded branch must survive leaving the focus view.
    auto plain = s;
    plain.toggle_fold(plain.nodes[find_part(plain, "(print \"雪 ()\")")].start);
    plain.leave_focus();
    plain.reflow(180);
    assert(!plain.nodes[call].collapsed && plain.nodes[text].hidden);

    // Mark two pieces in different top-level forms and focus a third.
    // Visible marks open their enclosing branches without losing manual folds.
    auto attention = s;
    attention.leave_focus();
    const int plus = find_part(s, "(add x 1)");
    const int quote = find_part(s, "(quote (add 2 3))");
    attention.toggle_fold(s.nodes[call].start);
    attention.toggle_mark(number);
    attention.toggle_mark(plus);
    attention.focus(text);
    attention.reflow(190);
    assert(!attention.nodes[number].hidden && !attention.nodes[plus].collapsed);
    assert(!attention.nodes[text].hidden && attention.nodes[quote].collapsed);
    assert(attention.contains_mark(attention.nodes[call]));
    attention.leave_focus();
    attention.reflow(190);
    assert(attention.nodes[call].collapsed && !attention.nodes[quote].collapsed);
    assert(attention.outer_fold(number) == call);
    attention.focus(quote);
    attention.reflow(190);
    assert(!attention.nodes[find_part(s, "(add 2 3)")].collapsed);
    assert(attention.outer_fold(number) == number);
    attention.unfold_all();
    assert(!attention.focused() && attention.marked.size() == 2);
    assert(attention.source == s.source);

    // Changing a UTF-8 string before the fold shifts its anchor by bytes.
    const int delta = int(edited.size()) - int(s.source.size());
    const Part old = s.nodes[text];
    const int anchor = s.nodes[call].start;
    attention.shift_folds(old.start, old.end - old.start + delta, old.end - old.start);
    assert(attention.parse(edited));
    assert(attention.marked.count(attention.nodes[number].start));
    s.shift_folds(old.start, old.end - old.start + delta, old.end - old.start);
    assert(s.parse(edited));
    s.reflow(320);
    check_geometry(s);
    assert(s.nodes[call].start == anchor + delta && s.nodes[call].collapsed);
    assert(s.raw(call) == "(inc 41)" && s.nodes[call].style == Part::Fold);

    // Jumping to a descendant opens every ancestor on the path, no siblings.
    s.folds.insert(s.nodes[s.nodes[call].parent].start);
    s.reflow(320);
    assert(s.nodes[call].hidden);
    s.reveal(number);
    s.reflow(180);
    check_geometry(s);
    assert(!s.nodes[number].hidden && !s.nodes[call].collapsed);
    assert(s.nodes[find_part(s, "(quote (add 2 3))")].collapsed);

    // Replacing a folded expression removes that anchor, keeping later folds.
    s.focus(text);
    const Part before = s.nodes[call];
    s.shift_folds(before.start, 2, before.end - before.start);
    assert(!s.folds.count(before.start) && !s.contextual.count(before.start));
    assert(s.parse(replaced));
    s.reflow(230);
    check_geometry(s);
    assert(!s.nodes[find_part(s, "42")].hidden);
    assert(s.nodes[find_part(s, "(quote (add 2 3))")].collapsed);
}

int main(int argc, char **argv) {
    assert(argc == 7);
    for (int i = 1; i < argc; i += 2)
        fixtures.emplace(argv[i], argv[i + 1]);
    assert(Structure::shorten("A雪B", 3) == "A…");
    assert(Structure::shorten("A雪B", 4) == "A雪…");
    Structure s;
    assert(s.parse(argv[1]));
    const int selection = find_part(s, "(add x 1)");
    const int start = s.nodes[selection].start, end = s.nodes[selection].end;
    for (Action mode : {Blocks, Indent, Math, Category}) {
        s.notation = mode;
        s.reflow(900);
        assert(s.enclosing(start, end) == selection);
        check_geometry(s);
        check_notation(s);
        const auto initial = s.nodes;
        s.reflow(180);
        check_geometry(s);
        s.reflow(900);
        check_geometry(s);
        for (size_t i = 0; i < s.nodes.size(); ++i) {
            const auto &a = initial[i], &b = s.nodes[i];
            assert(a.x == b.x && a.y == b.y && a.w == b.w && a.h == b.h);
            assert(a.label == b.label && a.marks.size() == b.marks.size());
        }
        assert(s.source == argv[1]);
        Structure draft = s;
        check_folds(draft, argv[3], argv[5]);
    }
    // An incomplete edit must discard all the previous hit targets.
    assert(!s.parse("(incomplete"));
    s.reflow(180);
    assert(s.nodes.empty() && s.roots.empty() && s.hit(22, 20) == -1);
}
