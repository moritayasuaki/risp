// Layout uses the reader's original UTF-8 byte ranges. Notation can reorder
// tokens on screen (e.g. infix operators) but never changes the syntax tree.
struct Rect {
    int x = 0, y = 0, w = 0, h = 0;
    bool contains(int px, int py) const { return x <= px && px < x + w && y <= py && py < y + h; }
};

struct Part : Rect {
    enum Kind { Atom, List, String, Comment };
    int start, end, parent, kind;
    std::vector<int> children;
    Part(int a, int b, int p, int k) : start(a), end(b), parent(p), kind(k) {}
    bool list() const { return kind == List; }
    bool comment() const { return kind == Comment; }
    bool group() const { return !children.empty(); }

    enum Style { Plain, Piece, Token, Key, Paper, Circuit, Fold };
    Style style = Plain;
    int color = 0;
    bool hidden = false, collapsed = false;
    std::string label;
    Fl_Font font = FL_COURIER;
    int size = 15;
    Rect disclosure;
    // Annotations are syntax, not source characters inserted into the file.
    struct Mark {
        int x, y, dx, dy;
        std::string text;
    };
    std::vector<Mark> marks;
    void line(int x1, int y1, int x2, int y2) { marks.push_back({x1, y1, x2, y2, {}}); }
    void text(int X, int Y, const std::string &t) { marks.push_back({X, Y, 0, 0, t}); }
};

struct Structure {
    std::string source;
    std::vector<Part> nodes;
    std::vector<int> roots;
    std::set<int> folds; // opening parentheses, never line numbers
    // These transient anchors are UTF-8 byte positions. Focus is a snapshot
    // of which branches to hide, never a destructive rewrite of manual folds.
    std::set<int> marked, contextual, opened;
    int focus_start = -1;
    int width = 0, height = 0;
    Action notation = Source;

    bool parse(std::string text) {
        source = std::move(text);
        nodes.clear();
        roots.clear();
        bool ok = ed_structure(source.c_str(), this, [](void *ptr, int a, int b, int p, int k) {
                      auto &tree = *static_cast<Structure *>(ptr);
                      const int id = int(tree.nodes.size());
                      tree.nodes.emplace_back(a, b, p, k);
                      (p < 0 ? tree.roots : tree.nodes[p].children).push_back(id);
                  }) != 0;
        if (ok) {
            // An edit can turn a delimiter into the contents of a literal.
            // A stale anchor must never hide whatever later occupies that byte.
            std::set<int> starts, lists;
            for (const auto &node : nodes) {
                starts.insert(node.start);
                if (node.group())
                    lists.insert(node.start);
            }
            auto prune = [](auto &set, const auto &valid) {
                for (auto i = set.begin(); i != set.end();)
                    if (!valid.count(*i))
                        i = set.erase(i);
                    else
                        ++i;
            };
            prune(marked, starts);
            for (auto *set : {&folds, &contextual, &opened})
                prune(*set, lists);
            if (focused() && !starts.count(focus_start))
                leave_focus();
        }
        return ok;
    }
    std::string_view raw(int id) const {
        auto &p = nodes[id];
        return std::string_view(source).substr(p.start, p.end - p.start);
    }
    int head(int id) const {
        const auto &v = nodes[id].children;
        return v.empty() || nodes[v[0]].kind != Part::Atom ? -1 : v[0];
    }
    std::string_view op(int id) const {
        int h = head(id);
        return h < 0 ? std::string_view{} : raw(h);
    }
    int opening_at(int pos) const {
        auto it = std::lower_bound(nodes.begin(), nodes.end(), pos,
                                   [](const Part &p, int at) { return p.start < at; });
        return it != nodes.end() && it->start == pos && it->group() ? int(it - nodes.begin()) : -1;
    }
    int outer_fold(int id) const {
        if (id < 0)
            return id;
        for (int i = nodes[id].parent; i >= 0; i = nodes[i].parent)
            if (folded(nodes[i].start))
                id = i;
        return id;
    }
    // Only delimiters the reader actually used should select a list.
    int list_at_paren(int pos) const {
        int id = enclosing(pos, pos + 1, true);
        if (id < 0)
            return -1;
        const auto &p = nodes[id];
        return p.start == pos || p.end == pos + 1 ? id : -1;
    }
    // Choose the smallest enclosing form. An insertion point in whitespace
    // between top-level forms belongs to the following form, or the last one.
    int enclosing(int start, int end, bool lists = false) const {
        int best = -1, next = -1, last = -1;
        for (int i = 0; i < int(nodes.size()); ++i) {
            const auto &p = nodes[i];
            if (lists && !p.list())
                continue;
            if (p.start > start) {
                if (p.parent == -1)
                    next = i;
                break;
            }
            if (p.parent < 0)
                last = i;
            if (p.start <= start && p.end >= end && (end > start || start < p.end))
                best = i;
        }
        if (best >= 0 || start != end)
            return best;
        return next >= 0 ? next : last;
    }
    void shift_folds(int at, int added, int removed) {
        auto shift = [&](int pos, bool keep_replacement) {
            if (pos < at)
                return pos;
            if (pos >= at + removed)
                return pos + added - removed;
            return keep_replacement && added > 0 && pos == at ? at : -1;
        };
        for (auto *anchors : {&folds, &contextual, &opened, &marked}) {
            if (anchors->empty())
                continue;
            std::set<int> keep;
            for (int pos : *anchors) {
                int next = shift(pos, anchors == &marked);
                if (next >= 0)
                    keep.insert(next);
            }
            anchors->swap(keep);
        }
        focus_start = shift(focus_start, true);
        if (!focused())
            leave_focus();
    }
    bool focused() const { return focus_start >= 0; }
    void leave_focus() {
        focus_start = -1;
        contextual.clear();
        opened.clear();
    }
    void unfold_all() {
        folds.clear();
        leave_focus();
    }
    bool folded(int start) const {
        return (folds.count(start) && !opened.count(start)) || contextual.count(start);
    }
    bool contains_mark(const Part &p) const {
        auto it = marked.lower_bound(p.start);
        return it != marked.end() && *it < p.end;
    }
    void toggle_fold(int start) {
        if (folded(start)) {
            contextual.erase(start);
            folds.erase(start);
        } else
            folds.insert(start);
        opened.erase(start);
    }
    void reveal(int id) {
        for (int i = nodes[id].parent; i >= 0; i = nodes[i].parent) {
            int start = nodes[i].start;
            if (focused() && folds.count(start))
                opened.insert(start);
            else
                folds.erase(start);
            contextual.erase(start);
        }
    }
    // Keep complete selected and marked subtrees, and the path to each.
    // Collapse only the outermost unrelated siblings so one click opens
    // their full contents. Manual folds are restored on leaving Focus.
    void focus(int id) {
        leave_focus();
        if (id < 0)
            return;
        focus_start = nodes[id].start;
        auto keep = marked;
        keep.insert(focus_start);
        // Keep the signature above a visible body readable.
        int through = 0, skip = 0, signature = 0;
        for (int i = 0; i < int(nodes.size()); ++i) {
            const auto &p = nodes[i];
            if (!p.group() || p.start < skip)
                continue;
            auto item = keep.lower_bound(p.start);
            const bool inside = p.start < through;
            const bool path = item != keep.end() && *item < p.end;
            if (inside || path || p.start < signature) {
                int body = op(i) == "def" ? 5 : op(i) == "lambda" ? 3 : 0;
                if (body && int(p.children.size()) > body)
                    signature = std::max(signature, nodes[p.children[body]].start);
                if (folds.count(p.start))
                    opened.insert(p.start);
                if (keep.count(p.start))
                    through = std::max(through, p.end);
            } else if (p.children.size() > 1) {
                if (!folds.count(p.start))
                    contextual.insert(p.start);
                // Skip all descendants of this folded branch.
                skip = p.end;
            }
        }
    }
    void toggle_mark(int id) {
        if (id < 0)
            return;
        int pos = nodes[id].start;
        if (!marked.erase(pos))
            marked.insert(pos);
        if (focused())
            focus(enclosing(focus_start, focus_start));
    }

    static int measure(const std::string &s, Fl_Font font, int size) {
        fl_font(font, size);
        return int(std::ceil(fl_width(s.c_str())));
    }
    static std::string shorten(std::string_view text, size_t max) {
        if (text.size() <= max)
            return std::string(text);
        while (max && (text[max] & 0xc0) == 0x80)
            --max;
        return std::string(text.substr(0, max)) + "…";
    }
    std::string summary(int id) const {
        auto &p = nodes[id];
        std::string title = shorten(op(id), 24);
        if ((title == "def" || title == "view" || title == "let" || title == "let-mut" ||
             title == "import") &&
            p.children.size() > 2 && !nodes[p.children[1]].list())
            title += " " + shorten(raw(p.children[1]), 30);
        return title.empty() ? "(…)" : "(" + title + " …)";
    }
    // Visible path items are identified by their node, including when the
    // same name appears at several levels of a recursive expression.
    std::string path_label(int id) const {
        const auto &p = nodes[id];
        if (!p.group())
            return shorten(p.label, 16);
        auto name = op(id);
        if (name == "def" && p.children.size() > 1 && nodes[p.children[1]].kind == Part::Atom)
            return shorten(raw(p.children[1]), 16);
        return name.empty() ? "list" : shorten(name, 16);
    }
    int drop_target(int from, int px, int py, risp_edit::Placement &where) const {
        int id = hit(px, py);
        if (id < 0 || from < 0)
            return -1;
        const auto &p = nodes[id], &q = nodes[from];
        if (q.comment() || p.comment() || (p.start >= q.start && p.end <= q.end))
            return -1;
        const int mx = px - p.x;
        using risp_edit::Placement;
        where = mx < p.w / 2 ? Placement::Before : Placement::After;
        if (p.list() && mx > 10 && mx < p.w - 10)
            where = Placement::Inside;
        return id;
    }
    static int tint(std::string_view name, int level) {
        if (name == "def" || name == "lambda" || name == "view" || name == "cont")
            return 0;
        if (name == "print" || name == "write-file" || name == "eprint" || name == "read-line")
            return 1;
        if (name == "if" || name == "match" || name == "begin")
            return 3;
        if (name == "let" || name == "let-mut" || name == "assign-root")
            return 4;
        return (level + 2) % 5;
    }
    void token(int id, bool key, bool quoted) {
        Part &p = nodes[id];
        p.label = p.list() ? (notation == Indent ? "∅" : "()") : shorten(raw(id), 110);
        for (char &c : p.label)
            if (c == '\t' || c == '\r' || c == '\n')
                c = ' ';
        p.style = Part::Plain;
        p.font = key ? FL_COURIER_BOLD : FL_COURIER;
        p.size = 16;
        p.h = 26;
        int extra = 7;
        if (p.comment()) {
            p.font = FL_COURIER_ITALIC;
            p.size = 14;
        } else if (notation == Math && !quoted) {
            p.font = p.kind == Part::String
                         ? FL_COURIER
                         : (!p.label.empty() && std::islower((unsigned char)p.label[0]) ? FL_TIMES_ITALIC
                                                                                        : FL_TIMES);
            p.size = p.kind == Part::String ? 17 : 22;
            p.h = 32;
        } else if (notation == Blocks || notation == Category) {
            p.style = key ? Part::Key : Part::Token;
            p.h = 32;
            extra = 22;
            if (notation == Category && key)
                extra = 32;
        }
        p.w = std::max(measure(p.label, p.font, p.size) + extra, 14);
    }
    void collapsed(int id) {
        Part &p = nodes[id];
        p.collapsed = true;
        p.style = Part::Fold;
        p.label = summary(id);
        p.font = FL_COURIER_BOLD;
        p.size = 15;
        p.w = measure(p.label, p.font, p.size) + 43;
        p.h = 32;
        p.disclosure = {3, 4, 24, 24};
    }
    // Horizontal packs may wrap only BETWEEN reader nodes. Large nested
    // expressions keep a single hit box, including their opening and closing
    // edges. A definition's body starts on its own row.
    void pack(int id, int limit) {
        auto &p = nodes[id];
        const bool block = notation == Blocks;
        const int pad = block ? 12 : 1;
        const int gap = block ? 8 : 2;
        const int lead = block ? 33 : 21;
        int indent = block ? 27 : 25;
        p.style = block ? Part::Piece : Part::Plain;
        auto name = op(id);
        int row = 0, x = lead, y = pad, rh = 0, widest = 0;
        const auto &kids = p.children;
        auto finish = [&](int end) {
            for (int k = row; k < end; ++k) {
                auto &q = nodes[kids[k]];
                q.y = y + (rh - q.h) / 2;
            }
            if (!row) {
                int middle = y + rh / 2;
                p.disclosure = {block ? 10 : 0, middle - 10, 20, 20};
            }
            widest = std::max(widest, x - gap);
            y += rh + gap;
            x = indent;
            rh = 0;
            row = end;
        };
        for (int k = 0; k < int(kids.size()); ++k) {
            auto &q = nodes[kids[k]];
            const bool body = (name == "def" && k >= 5) || (name == "lambda" && k >= 3) ||
                              (name == "begin" && k >= 1) || (name == "if" && k >= 2);
            const bool nested = q.group() && !q.collapsed;
            if (row != k && (body || q.comment() || nodes[kids[k - 1]].comment() ||
                             x + q.w + pad > limit || (nested && notation == Indent)))
                finish(k);
            q.x = x;
            x += q.w + gap;
            rh = std::max(rh, q.h);
        }
        finish(int(kids.size()));
        p.w = widest + pad;
        p.h = y - gap + pad;

        if (notation == Indent && row > 1 && p.h > 33)
            p.line(10, p.disclosure.y + 23, 10, p.h - 6);
    }
    void flow(int id, int limit) {
        auto &p = nodes[id];
        auto &kids = p.children;
        int fn = head(id);
        auto name = op(id);
        // A product of arguments feeds one call. Declarations, bindings and
        // quotation aren't applications, so keep their lexical order.
        if (fn < 0 || kids.size() < 2 || name == "def" || name == "view" || name == "lambda" ||
            name == "begin" || name == "cont" || name == "let" || name == "quote" ||
            std::any_of(kids.begin(), kids.end(), [&](int j) { return nodes[j].comment(); })) {
            pack(id, limit);
            p.style = Part::Paper;
            return;
        }
        auto &box = nodes[fn];
        p.style = Part::Circuit;
        int wide = 0, y = 7;
        for (int j : kids)
            if (j != fn) {
                auto &q = nodes[j];
                q.y = y;
                y += q.h + 8;
                wide = std::max(wide, q.w);
            }
        p.h = y - 1;
        p.disclosure = {0, p.h / 2 - 10, 20, 20};
        const int join = 20 + wide + 16;
        for (int j : kids)
            if (j != fn) {
                auto &q = nodes[j];
                q.x = 20 + wide - q.w;
                int ymid = q.y + q.h / 2;
                p.line(20 + wide, ymid, join, ymid);
                p.line(join, ymid, join, p.h / 2);
            }
        p.line(join, p.h / 2, join + 17, p.h / 2);
        p.line(join + 11, p.h / 2 - 4, join + 17, p.h / 2);
        p.line(join + 11, p.h / 2 + 4, join + 17, p.h / 2);
        box.x = join + 20;
        box.y = (p.h - box.h) / 2;
        p.w = box.x + box.w + 9;
    }
    enum Role { Term, Parameters, Binding, Type, Data };
    // Parameter lists and their types look like ordinary applications in
    // the reader. Distinguish them before drawing an arrow or an operator.
    Role child_role(int id, int k, Role role) const {
        if (role == Data || op(id) == "quote")
            return Data;
        if (role == Parameters)
            return Binding;
        if (role == Binding || role == Type)
            return Type;
        if (op(id) == "def") {
            if (k == 3)
                return Parameters;
            if (k == 2 || k == 4)
                return Type;
        }
        if (op(id) == "lambda") {
            if (k == 1)
                return Parameters;
            if (k == 2)
                return Type;
        }
        return Term;
    }
    void formula(int id, int limit, Role role) {
        auto &p = nodes[id];
        const auto &kids = p.children;
        auto name = op(id);
        int n = int(kids.size()), fn = head(id);
        bool comments = std::any_of(kids.begin(), kids.end(), [&](int j) { return nodes[j].comment(); });
        bool literal = role != Term || name == "quote";
        bool binding = role == Binding && n == 2 && !comments;
        p.style = Part::Paper;
        p.disclosure = {0, 6, 20, 20};
        auto glyph = [&](int i, const char *text) {
            auto &q = nodes[kids[i]];
            q.label = text;
            q.font = FL_TIMES;
            q.size = 24;
            q.w = measure(q.label, q.font, q.size) + 10;
        };
        std::vector<int> order;
        for (int k = 0; k < n; ++k)
            order.push_back(k);
        std::string symbol;
        if (!literal && !comments && n == 3) {
            if (name == "add" || name == "i64-add")
                symbol = "+";
            if (name == "i64-sub")
                symbol = "−";
            if (name == "i64-mul")
                symbol = "×";
            if (name == "i64-equal" || name == "string-equal")
                symbol = "=";
            if (name == "i64-lt")
                symbol = "<";
        }
        bool def = !literal && !comments && name == "def" && n == 6;
        bool lam = !literal && !comments && name == "lambda" && n == 4;
        bool infix = !symbol.empty();
        if (infix) {
            glyph(0, symbol.c_str());
            order = {1, 0, 2};
        }
        if (lam)
            glyph(0, "λ");
        if (def)
            glyph(0, "ƒ");
        if (def && nodes[kids[2]].list() && !nodes[kids[2]].group())
            glyph(2, "⟨⟩");
        int x = 21, y = 3, height = 0, first = 0;
        std::vector<std::pair<int, std::string>> signs;
        auto insert = [&](std::string sign) {
            signs.emplace_back(x, sign);
            x += measure(sign, FL_TIMES, 22) + 3;
        };
        auto row = [&](int until) {
            if (!first)
                p.disclosure.y = y + height / 2 - 10;
            for (int j = first; j < until; j++) {
                auto &q = nodes[kids[order[j]]];
                q.y = y + (height - q.h) / 2;
            }
            for (auto &s : signs)
                p.text(s.first, y + height / 2, s.second);
            signs.clear();
            p.w = std::max(p.w, x + 5);
            x = 33;
            y += height + 5;
            height = 0;
            first = until;
        };
        bool call = !def && !lam && !infix && fn >= 0 && !literal;
        if (!def && !lam && !call && !binding)
            insert("(");
        for (int j = 0; j < n; j++) {
            int k = order[j];
            auto &q = nodes[kids[k]];
            bool body = (def || lam) && j == n - 1;
            if (j > first &&
                (body || x + q.w + 26 > limit || q.comment() || nodes[kids[order[j - 1]]].comment()))
                row(j);
            if (body)
                insert("≔");
            else if (binding && j == 1)
                insert("∈");
            else if (role == Parameters && j > 0)
                insert(",");
            else if ((def || lam) && j == n - 2)
                insert("→");
            else if (call && j == 1)
                insert("(");
            else if (call && j > 1)
                insert(",");
            q.x = x;
            x += q.w + 2;
            height = std::max(height, q.h);
        }
        if (!def && !lam && !binding) {
            if (call && n == 1)
                insert("(");
            insert(")");
        }
        row(n);
        p.h = y - 2;
    }
    void layout(int id, int level, int budget, Role role) {
        auto &p = nodes[id];
        p.x = p.y = p.w = p.h = 0;
        p.disclosure = {};
        p.hidden = p.collapsed = false;
        p.marks.clear();
        p.label.clear();
        bool key = p.parent >= 0 && head(p.parent) == id && role == Term;
        p.color = p.group() ? tint(op(id), level) : (p.parent >= 0 ? nodes[p.parent].color : 2);
        if (!p.group()) {
            token(id, key, role == Data);
            return;
        }
        if (folded(p.start)) {
            collapsed(id);
            return;
        }
        const int inset = notation == Blocks ? 40 : 28;
        int k = 0;
        for (int j : p.children) {
            layout(j, level + 1, std::max(220, budget - inset), child_role(id, k, role));
            if (!nodes[j].comment())
                ++k;
        }
        if (notation == Math)
            formula(id, budget, role);
        else if (notation == Category && role == Term)
            flow(id, budget);
        else
            pack(id, budget);
    }
    void place(int id, int left, int top) {
        auto &p = nodes[id];
        p.x += left;
        p.y += top;
        if (!p.collapsed)
            for (int k : p.children)
                place(k, p.x, p.y);
    }
    void reflow(int available) {
        int y = 20;
        width = 0;
        for (auto &p : nodes)
            p.hidden = true;
        for (int i : roots) {
            layout(i, 0, std::max(190, available - 48), Term);
            place(i, 22, y);
            auto &p = nodes[i];
            y += p.h + (p.comment() ? 4 : notation == Indent ? 8 : 18);
            width = std::max(width, p.w + 48);
        }
        height = y + 24;
    }
    int hit(int x, int y) const {
        // Preorder puts a child after its container. Use the deepest match.
        for (int i = int(nodes.size()) - 1; i >= 0; --i)
            if (!nodes[i].hidden && nodes[i].contains(x, y))
                return i;
        return -1;
    }
};
