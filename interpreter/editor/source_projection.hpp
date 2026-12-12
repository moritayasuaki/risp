#pragma once

#include <algorithm>
#include <climits>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The document owns the source. This display buffer replaces each outermost
// folded range with a label. All offsets are half-open UTF-8 byte ranges.
class SourceProjection {
  public:
    struct Range {
        int start, end;
        std::string label;
    };
    struct Span {
        int start, end;  // original source
        int left, right; // displayed label
    };
    std::string text;
    std::vector<Span> spans;

    int source_size() const { return length; }

    void build(std::string_view source, const std::vector<Range> &folds) {
        std::string display;
        display.reserve(source.size());
        spans.clear();
        spans.reserve(folds.size());
        length = int(source.size());
        int prev = 0;
        for (const auto &r : folds) {
            if (r.start < prev || r.end <= r.start || r.end > length || !boundary(source, r.start) ||
                !boundary(source, r.end) || r.label.empty() || !valid_text(r.label) ||
                display.size() + (r.start - prev) + r.label.size() + (length - r.end) > INT_MAX) {
                // A stale set of folds must never obscure the wrong bytes.
                spans.clear();
                text.assign(source);
                return;
            }
            display.append(source.substr(prev, r.start - prev));
            int left = int(display.size());
            display.append(r.label);
            spans.push_back({r.start, r.end, left, int(display.size())});
            prev = r.end;
        }
        display.append(source.substr(prev));
        text = std::move(display);
    }

    // In a visible gap the difference between positions is constant. Inside
    // a label, round selection endpoints out to the complete original form.
    int to_source(int pos, bool round_up = false) const {
        pos = std::clamp(pos, 0, int(text.size()));
        auto it = next(pos);
        if (it == spans.end())
            return length - (int(text.size()) - pos);
        if (pos <= it->left)
            return it->start - (it->left - pos);
        return round_up ? it->end : it->start;
    }

    int to_display(int pos, bool round_up = false) const {
        pos = std::clamp(pos, 0, length);
        auto it = std::upper_bound(spans.begin(), spans.end(), pos,
                                   [](int p, const Span &s) { return p < s.end; });
        if (it == spans.end())
            return int(text.size()) - (length - pos);
        if (pos <= it->start)
            return it->left - (it->start - pos);
        return round_up ? it->right : it->left;
    }

    const Span *at(int pos) const {
        auto it = next(pos);
        return it != spans.end() && it->left <= pos ? &*it : nullptr;
    }

    bool touches(int left, int right) const {
        if (left > right)
            std::swap(left, right);
        auto it = next(left);
        // A caret on either edge is a legal insertion in the visible gap.
        return it != spans.end() && it->left < right;
    }

    // For a visible edit, source and display change by the same number of
    // bytes. Keep the offset map current even while the draft is incomplete.
    bool splice(int left, int right, std::string_view inserted) {
        if (left < 0 || right < left || right > int(text.size()) || !boundary(text, left) ||
            !boundary(text, right) || touches(left, right) ||
            inserted.size() > size_t(INT_MAX - std::max(length, int(text.size())) + (right - left)) ||
            !valid_text(inserted))
            return false;
        int delta = int(inserted.size()) - (right - left);
        text.replace(left, right - left, inserted);
        if (delta) {
            length += delta;
            auto first = next(left) - spans.cbegin();
            for (auto it = spans.begin() + first; it != spans.end(); ++it) {
                it->start += delta;
                it->end += delta;
                it->left += delta;
                it->right += delta;
            }
        }
        return true;
    }

  private:
    int length = 0;
    static bool boundary(std::string_view s, int pos) {
        return pos == int(s.size()) || (s[pos] & 0xc0) != 0x80;
    }
    // FLTK and the source reader exchange NUL-terminated UTF-8. Check only
    // the label or incoming splice, never the whole document on each key.
    static bool valid_text(std::string_view s) {
        for (size_t i = 0; i < s.size();) {
            const auto c = static_cast<unsigned char>(s[i++]);
            if (c && c < 0x80)
                continue;
            if (c < 0xc2 || c > 0xf4)
                return false;
            int extra = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
            if (s.size() - i < size_t(extra))
                return false;
            const auto second = static_cast<unsigned char>(s[i]);
            if ((c == 0xe0 && second < 0xa0) || (c == 0xed && second > 0x9f) ||
                (c == 0xf0 && second < 0x90) || (c == 0xf4 && second > 0x8f))
                return false;
            while (extra--)
                if ((s[i++] & 0xc0) != 0x80)
                    return false;
        }
        return true;
    }
    std::vector<Span>::const_iterator next(int pos) const {
        return std::upper_bound(spans.begin(), spans.end(), pos,
                                [](int p, const Span &s) { return p < s.right; });
    }
};
