#include "../../editor/source_projection.hpp"
#include <cassert>

using Range = SourceProjection::Range;

// Every byte in a visible gap round-trips. Selecting even part of a label
// covers the entire expression, regardless of the label's length.
static void check_mapping(const SourceProjection &p, const std::string &source) {
    assert(p.source_size() == int(source.size()));
    int a = 0, b = 0;
    auto gap = [&](int end, int right) {
        assert(end - a == right - b);
        assert(source.substr(a, end - a) == p.text.substr(b, right - b));
        for (; a < end; ++a, ++b) {
            assert(p.to_source(b) == a && p.to_source(b, true) == a);
            assert(p.to_display(a) == b && p.to_display(a, true) == b);
            assert(!p.at(b) && !p.touches(b, b + 1));
        }
    };
    for (auto &s : p.spans) {
        gap(s.start, s.left);
        assert(p.to_source(s.left) == s.start && p.to_source(s.left, true) == s.start);
        assert(p.to_source(s.right) == s.end && p.to_source(s.right, true) == s.end);
        assert(p.to_display(s.start) == s.left && p.to_display(s.start, true) == s.left);
        assert(p.to_display(s.end) == s.right && p.to_display(s.end, true) == s.right);
        assert(!p.touches(s.left, s.left) && !p.touches(s.right, s.right));
        assert(p.at(s.left) == &s && p.at(s.right) != &s);
        for (int i = s.start + 1; i < s.end; ++i)
            assert(p.to_display(i) == s.left && p.to_display(i, true) == s.right);
        for (int i = s.left + 1; i < s.right; ++i) {
            assert(p.at(i) == &s && p.touches(i, i));
            assert(p.to_source(i) == s.start && p.to_source(i, true) == s.end);
        }
        a = s.end;
        b = s.right;
    }
    gap(int(source.size()), int(p.text.size()));
    assert(!p.at(b) && !p.at(-1));
    assert(p.to_source(b) == a && p.to_display(a) == b);
}

int main() {
    SourceProjection p;
    p.build("", {});
    check_mapping(p, "");

    const std::string hidden = "(print \"雪\")";
    const std::string label = "(print …)";
    const std::string prefix = "; (print …)\r\n(begin ";
    const std::string tail = " (x))\n";
    std::string source = prefix + hidden + hidden + tail;
    const int a = int(prefix.size()), b = a + int(hidden.size()), c = b + int(hidden.size());
    // Adjacent identical folds and one whose label is longer than the source.
    p.build(source, {{a, b, label}, {b, c, label}, {c + 1, c + 4, "(x …)"}});
    assert(p.text == prefix + label + label + " (x …))\n");
    assert(p.spans.size() == 3);
    assert(!p.at(2)); // literal occurrence of the label in a comment
    check_mapping(p, source);
    for (int i = 0; i <= int(p.text.size()); ++i)
        for (int j = i; j <= int(p.text.size()); ++j) {
            bool intersects = false;
            for (auto &s : p.spans)
                intersects |= i < s.right && j > s.left;
            assert(p.touches(i, j) == intersects && p.touches(j, i) == intersects);
        }

    const std::string original = p.text;
    assert(!p.splice(-1, 0, "x"));
    assert(!p.splice(0, int(p.text.size()) + 1, ""));
    assert(!p.splice(3, 2, "y"));
    assert(!p.splice(a + 1, a + 1, "y"));
    assert(!p.splice(a - 1, a + 1, ""));
    assert(!p.splice(a, p.spans[1].right, "overwrite"));
    const int split = int(p.text.find("…")) + 1;
    assert(!p.splice(0, split, "雪") && !p.splice(split, split, ""));
    assert(!p.splice(0, 0, std::string("x\0y", 3)));
    for (auto bad : {"\x80", "\xC0\x81", "\xE2\x80", "\xED\xA0\x80", "\xF4\x90\x80\x80"})
        assert(!p.splice(0, 0, bad));
    assert(p.text == original);
    check_mapping(p, source);

    // Mirror visible edits in the actual document, then check both copies
    // after each insertion, deletion and replacement.
    auto apply = [&](int left, int right, const std::string &value) {
        const int start = p.to_source(left);
        source.replace(start, p.to_source(right, true) - start, value);
        assert(p.splice(left, right, value));
        check_mapping(p, source);
        assert(source.substr(p.spans[0].start, hidden.size()) == hidden);
        assert(source.substr(p.spans[1].start, hidden.size()) == hidden);
    };
    apply(a, a, "★🧩é");
    int seam = p.spans[0].right;
    apply(seam, seam, "雪と雨");
    apply(seam, p.spans[1].left, "行");
    apply(seam, p.spans[1].left, "");
    apply(0, p.spans[0].left, "");
    apply(p.spans.back().right, int(p.text.size()), "!");
    assert(source == hidden + hidden + " (x)!");
    assert(p.text == label + label + " (x …)!");
    p.build(source, {});
    assert(p.text == source && p.spans.empty());
    check_mapping(p, source);

    // Overlap, stale endpoints, split UTF-8 or an invisible label must
    // discard the projection and leave the full document available.
    for (Range bad : {Range{1, 4, "…"}, Range{3, 14, "…"}, Range{3, 5, "…"}, Range{3, 6, ""}}) {
        p.build("(x)雪", {{0, 3, "…"}, bad});
        assert(p.spans.empty() && p.text == "(x)雪");
    }

    source.clear();
    std::vector<Range> ranges;
    for (int i = 0; i < 10000; ++i) {
        int start = int(source.size());
        source += hidden;
        ranges.push_back({start, int(source.size()), "…"});
        source += " ";
    }
    p.build(source, ranges);
    assert(p.spans.size() == 10000 && p.text.size() == 40000);
    apply(0, 0, "先頭");
    apply(int(p.text.size()), int(p.text.size()), "末尾");
}
