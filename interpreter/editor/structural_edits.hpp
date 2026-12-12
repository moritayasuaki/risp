#pragma once

#include <climits>
#include <optional>
#include <string>
#include <string_view>

// Reader spans and FLTK positions both count UTF-8 bytes. One replacement
// keeps the original spelling and makes a complete gesture one undo step.
namespace risp_edit {

enum class Placement { Before, After, Inside };

struct Change {
    int start, end;
    std::string text;
    int select_start, select_end;
};

namespace detail {
using Text = std::string_view;

inline bool space(char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}
inline bool atom(char c) {
    return !space(c) && c != '(' && c != ')' && c != '"' && c != ';';
}

// Dropping back into the current slot must not move a form past a comment.
inline bool trivia(Text gap) {
    for (size_t i = 0; i < gap.size(); ++i) {
        if (gap[i] == ';') {
            i = gap.find('\n', i);
            if (i == Text::npos)
                break;
        } else if (!space(gap[i]))
            return false;
    }
    return true;
}

inline bool span(Text s, int a, int b) {
    if (s.size() > INT_MAX / 4 || a < 0 || a >= b || b > int(s.size()))
        return false;
    if (space(s[a]) || s[a] == ';' || s[a] == ')' || space(s[b - 1]))
        return false;
    if (static_cast<unsigned char>(s[a]) >= 128 || static_cast<unsigned char>(s[b - 1]) >= 128)
        return false;
    if (s[a] == '(')
        return s[b - 1] == ')';
    if (s[a] == '"')
        return b > a + 1 && s[b - 1] == '"';
    if ((a && atom(s[a - 1])) || (b < int(s.size()) && atom(s[b])))
        return false;
    return s.substr(a, b - a).find_first_of(" \t\r\n();\"") == Text::npos;
}

inline int line(Text s, int p) {
    while (p && s[p - 1] != '\n')
        --p;
    return p;
}
inline int next(Text s, int p) {
    while (p < int(s.size()) && (s[p] == ' ' || s[p] == '\t'))
        ++p;
    return p;
}
inline int newline_start(Text s, int p) {
    return p > 0 && s[p - 1] == '\r' ? p - 1 : p;
}

// Remove a whole occupied line when possible. Leave comments in place,
// including the newline that terminates a comment above the last operand.
inline void cut(Text s, int &a, int &b, std::string &gap) {
    const int n = int(s.size()), left = line(s, a), right = next(s, b);
    const bool first = next(s, left) == a;
    if (first && (right == n || s[right] == '\n' || s.substr(right, 2) == "\r\n")) {
        a = right == n && left ? newline_start(s, left - 1) : left;
        b = right == n ? n : right + (s[right] == '\r' ? 2 : 1);
    } else if (first && left && right < n && s[right] == ')') {
        const int prev = line(s, left - 1);
        if (s.substr(prev, left - prev).find(';') == Text::npos)
            a = newline_start(s, left - 1);
    } else if (right > b && right < n && !space(s[right]) && s[right] != ')' && s[right] != ';') {
        b = right;
    } else if (!first) {
        while (a && (s[a - 1] == ' ' || s[a - 1] == '\t'))
            --a;
    }
    // A removed list or string can have been the sole token separator.
    if (a && b < n && atom(s[a - 1]) && atom(s[b]))
        gap = " ";
}

// Spans come from the reader. Only the surrounding separators are inferred.
inline Change insert(Text s, int a, int b, int t, int u, Placement where) {
    const int n = int(s.size()), left = line(s, t), right = next(s, u);
    const std::string nl = s.find("\r\n") == Text::npos ? "\n" : "\r\n";
    int p = where == Placement::Before ? t : u;
    std::string before, after;
    if (where == Placement::Inside) {
        p = u - 1;
        const int close = line(s, p);
        if (close > t) {
            // Reuse the indentation of the first continuation line.
            const int first = int(s.find('\n', t)) + 1;
            std::string indent(s.substr(left, next(s, left) - left));
            if (next(s, first) - first > int(indent.size()) && first < p)
                indent = s.substr(first, next(s, first) - first);
            else
                indent += "  ";
            if (next(s, close) == p)
                p = newline_start(s, close - 1);
            before = nl + indent;
        } else if (p > t + 1 && !space(s[p - 1])) {
            before = " ";
        }
    } else {
        const bool own_line =
            next(s, left) == t && (right == n || space(s[right]) || s[right] == ';' || s[right] == ')');
        const auto sep = own_line ? nl + std::string(s.substr(left, t - left)) : " ";
        if (where == Placement::Before) {
            if (t && !space(s[t - 1]) && s[t - 1] != '(')
                before = " ";
            after = sep;
        } else {
            if (own_line && right < n && s[right] == ';') {
                while (p < n && s[p] != '\n')
                    ++p;
                p = newline_start(s, p);
            }
            before = sep;
            if (p < n && !space(s[p]) && s[p] != ')' && s[p] != ';')
                after = " ";
        }
    }
    const int selected = p + int(before.size());
    return {p, p, before + std::string(s.substr(a, b - a)) + after, selected, selected + b - a};
}
} // namespace detail

// Editing a list or a string can remove the only separator between atoms.
// Add only the spaces needed to keep the neighboring tokens intact. Keep
// those extra spaces outside the new selection.
inline Change replace(std::string_view s, int a, int b, std::string text, int first, int last) {
    using detail::atom;
    const bool left = a && atom(s[a - 1]);
    const bool right = b < int(s.size()) && atom(s[b]);
    if (text.empty()) {
        if (left && right)
            text = " ";
    } else {
        if (left && atom(text.front())) {
            text.insert(0, 1, ' ');
            ++first;
            ++last;
        }
        if (right && atom(text.back()))
            text.push_back(' ');
    }
    return {a, b, std::move(text), first, last};
}

inline std::optional<Change> duplicate(std::string_view s, int a, int b) {
    if (!detail::span(s, a, b))
        return std::nullopt;
    return detail::insert(s, a, b, a, b, Placement::After);
}

inline std::optional<Change> move(std::string_view s, int a, int b, int t, int u, Placement where) {
    if (!detail::span(s, a, b) || !detail::span(s, t, u))
        return std::nullopt;
    if (where == Placement::Inside && s[t] != '(')
        return std::nullopt;
    if (a < u && b > t && !(t < a && b < u && s[t] == '('))
        return std::nullopt;

    auto edit = detail::insert(s, a, b, t, u, where);
    const int point = edit.start;
    if (point >= a && point <= b)
        return std::nullopt;
    const auto between = point < a ? s.substr(point, a - point) : s.substr(b, point - b);
    if (detail::trivia(between))
        return std::nullopt;

    std::string gap;
    detail::cut(s, a, b, gap);
    if (point < a) {
        edit.end = b;
        edit.text.append(s.substr(point, a - point)).append(gap);
    } else {
        edit.start = a;
        const int removed = b - a - int(gap.size());
        edit.select_start -= removed;
        edit.select_end -= removed;
        edit.text = gap.append(s.substr(b, point - b)) + edit.text;
    }
    if (s.substr(edit.start, edit.end - edit.start) == edit.text)
        return std::nullopt;
    return edit;
}
} // namespace risp_edit
