// FLTK is a projection of the Definitions text buffer. Every committed
// gesture is one edit of that buffer, including moves and replacements.
#include "structure_layout.hpp"

enum class Gesture { Parent, Fold, Expand, Mark, Focus, Clear, Edit, Insert, Duplicate, Remove };
void refresh_text();
void plain_text();
void sync_text();
static int duplicate_modifiers() {
    return FL_COMMAND == FL_CTRL ? FL_CTRL | FL_SHIFT : FL_COMMAND;
}
static void center_text(std::string_view s, int x, int cy, bool centered = false) {
    const int count = int(s.size());
    if (centered)
        x -= int(fl_width(s.data(), count)) / 2;
    fl_draw(s.data(), count, x, cy + fl_height() / 2 - fl_descent());
}
static void round_box(int x, int y, int w, int h, int r, Fl_Color fill, Fl_Color edge) {
    fl_color(fill);
    fl_rounded_rectf(x, y, w, h, r);
    if (fill != edge) {
        fl_color(edge);
        fl_rounded_rect(x, y, w, h, r);
    }
}
static void arrow(int x, int y, bool closed, Fl_Color color) {
    fl_color(color);
    if (closed)
        fl_polygon(x - 2, y - 5, x + 3, y, x - 2, y + 5);
    else
        fl_polygon(x - 5, y - 2, x + 5, y - 2, x, y + 3);
}
struct Swatch {
    Fl_Color dark, light, edge;
};
static const Swatch tones[] = {
    {fl_rgb_color(97, 74, 176), fl_rgb_color(238, 234, 255), fl_rgb_color(181, 167, 233)},
    {fl_rgb_color(0, 118, 103), fl_rgb_color(212, 244, 235), fl_rgb_color(105, 195, 172)},
    {fl_rgb_color(40, 95, 174), fl_rgb_color(223, 237, 255), fl_rgb_color(140, 179, 230)},
    {fl_rgb_color(164, 80, 26), fl_rgb_color(255, 238, 214), fl_rgb_color(233, 178, 116)},
    {fl_rgb_color(163, 56, 98), fl_rgb_color(255, 229, 239), fl_rgb_color(225, 144, 172)}};

class StructureCanvas : public Fl_Group {
    using Placement = risp_edit::Placement;
    struct Field : Fl_Multiline_Input {
        using Fl_Multiline_Input::Fl_Multiline_Input;
        int handle(int ev) override {
            if (ev == FL_KEYDOWN) {
                const int key = Fl::event_key();
                if (key == FL_Escape || ((key == FL_Enter || key == FL_KP_Enter) && !Fl::event_shift())) {
                    static_cast<StructureCanvas *>(parent())->finish(key != FL_Escape);
                    return 1;
                }
            }
            return Fl_Multiline_Input::handle(ev);
        }
    };
    Field *field;
    Fl_Scrollbar *vertical, *horizontal;
    Structure tree;
    bool dirty = true, reflow = true, valid = false;
    int active = -1, hover = -1, grab = -1, target = -1, edit_start = 0, edit_end = 0;
    int dx = 0, dy = 0, mouse_x = 0, mouse_y = 0;
    std::string prefix, suffix;
    bool dragging = false, inserting = false, all = false;
    Placement placement = Placement::After;
    static constexpr int rail = 14;
    int page_w() const { return std::max(1, w() - rail); }
    int page_h() const { return std::max(1, h() - rail); }
    int origin_x() const { return x() - dx; }
    int origin_y() const { return y() - dy; }

    bool parse() {
        if (dirty) {
            dirty = false;
            active = hover = grab = target = -1;
            dragging = all = false;
            valid = tree.parse(take_text(view->source.text()));
        }
        return valid;
    }
    void scroll(int to_x, int to_y) {
        dx = std::clamp(to_x, 0, std::max(0, tree.width - page_w()));
        dy = std::clamp(to_y, 0, std::max(0, tree.height + 30 - page_h()));
        auto bar = [](Fl_Scrollbar *b, int at, int size, int total) {
            if (size >= total)
                b->hide();
            else {
                b->show();
                b->value(at, size, 0, total);
            }
        };
        bar(vertical, dy, page_h(), tree.height + 30);
        bar(horizontal, dx, page_w(), tree.width);
        if (editing())
            position_field();
        redraw();
    }
    void layout() {
        if (!reflow)
            return;
        reflow = false;
        tree.reflow(page_w());
        scroll(dx, dy);
    }
    void ensure_visible(int id) {
        layout();
        if (id < 0)
            return;
        const auto &p = tree.nodes[id];
        auto show = [](int pos, int size, int at, int len) {
            if (pos < at + 8 || size + 16 >= len)
                return pos - 10;
            return std::max(at, pos + size - len + 10);
        };
        scroll(show(p.x, p.w, dx, page_w()), show(p.y, p.h, dy, page_h()));
    }
    void select_range(int a, int b) {
        auto &v = *view;
        v.source.select(a, b);
        v.definitions->insert_position(a);
        v.cursor = -1;
        if (v.notation == Source)
            v.definitions->show_insert_position();
    }
    void choose(int id, bool show = true) {
        active = id;
        all = false;
        if (id >= 0) {
            auto &p = tree.nodes[id];
            select_range(p.start, p.end);
            if (show && visible())
                ensure_visible(id);
        } else
            view->source.unselect();
        view->source_bar->redraw();
        redraw();
    }
    int selected(bool lists = false) {
        int a = view->definitions->insert_position(), b = a;
        int s, e;
        if (view->source.selection_position(&s, &e)) {
            a = s;
            b = e;
        }
        return tree.enclosing(a, b, lists);
    }
    void focus_here() {
        if (visible())
            take_focus();
        else
            view->text_view()->take_focus();
    }
    void fallback() {
        view->notation = Source;
        view->notice = "Use Source to finish or shorten this form";
        hide();
        plain_text();
        view->source_bar->redraw();
        view->notation_bar->redraw();
        focus_here();
    }
    void apply(std::optional<risp_edit::Change> edit) {
        if (!edit)
            return;
        auto &src = view->source;
        if (edit->start < 0 || edit->end < edit->start || edit->end > src.length() ||
            edit->text.find('\0') != std::string::npos)
            return;
        src.replace(edit->start, edit->end, edit->text.c_str());
        select_range(edit->select_start, edit->select_end);
        if (!parse()) {
            fallback();
            return;
        }
        reveal_selection();
        focus_here();
    }
    void apply(int a, int b, std::string text, int start, int end) {
        apply(risp_edit::replace(tree.source, a, b, std::move(text), start, end));
    }
    void fold(int id) {
        if (id < 0)
            return;
        if (!tree.nodes[id].group())
            id = tree.nodes[id].parent;
        if (id < 0)
            return;
        int at = tree.nodes[id].start;
        tree.toggle_fold(at);
        reflow = true;
        choose(id);
        layout();
    }

    void position_field() {
        int left = 20, top = tree.height - 12, width = 250;
        if (active >= 0) {
            auto &p = tree.nodes[active];
            left = p.x;
            top = p.y;
            if (inserting)
                top += std::min(p.h, 40);
            else
                width = std::max(width, p.w + 14);
        }
        const int W = std::min(width, page_w() - 12);
        int lines = 1 + int(std::count(field->value(), field->value() + field->size(), '\n'));
        const int H = std::min(14 + std::min(lines, 8) * 22, std::max(28, page_h() - 8));
        const int X = x() + std::clamp(left - dx, 5, std::max(5, page_w() - W - 5));
        const int Y = y() + std::clamp(top - dy, 3, std::max(3, page_h() - H - 3));
        field->resize(X, Y, std::max(20, W), H);
    }
    void begin_edit(bool insert = false, bool top = false) {
        if (editing() || !visible())
            return;
        layout();
        if (top)
            choose(-1);
        prefix.clear();
        suffix.clear();
        inserting = insert || active < 0;
        int first = 0, last = 0;
        if (all && !insert) {
            edit_start = 0;
            edit_end = int(tree.source.size());
            last = edit_end;
            inserting = false;
        } else if (active < 0) {
            edit_start = edit_end = int(tree.source.size());
            if (edit_start && tree.source.back() != '\n')
                prefix = "\n";
            suffix = "\n";
            scroll(dx, tree.height);
        } else {
            auto &p = tree.nodes[active];
            ensure_visible(active);
            if (insert) {
                if (p.list()) {
                    edit_start = edit_end = p.end - 1;
                    if (p.group())
                        prefix = " ";
                } else {
                    edit_start = edit_end = p.end;
                    prefix = (p.parent < 0 || p.comment()) ? "\n" : " ";
                }
            } else {
                edit_start = p.start;
                edit_end = p.end;
                last = p.end - p.start;
                if (p.kind == Part::String) {
                    first = 1;
                    --last;
                }
            }
        }
        field->value(tree.source.substr(edit_start, edit_end - edit_start).c_str());
        field->insert_position(last, first);
        position_field();
        field->show();
        field->take_focus();
        view->source_bar->redraw();
        redraw();
    }
    void keyboard_move(int key) {
        int id = active;
        if (id < 0) {
            if (!tree.roots.empty())
                choose(tree.roots.front());
            return;
        }
        auto &p = tree.nodes[id];
        if (key == FL_Up || key == FL_Escape) {
            if (p.parent >= 0)
                choose(p.parent);
        } else if (key == FL_Down) {
            if (p.collapsed)
                fold(id);
            else if (p.group())
                choose(p.children.front());
        } else if (key == FL_Tab) {
            int step = Fl::event_shift() ? -1 : 1;
            for (int i = id + step; i >= 0 && i < int(tree.nodes.size()); i += step)
                if (!tree.nodes[i].hidden) {
                    choose(i);
                    break;
                }
        } else {
            auto &row = p.parent < 0 ? tree.roots : tree.nodes[p.parent].children;
            auto it = std::find(row.begin(), row.end(), id);
            int to = -1;
            if (key == FL_Left && it != row.begin())
                to = *std::prev(it);
            if (key == FL_Right && it != row.end() && std::next(it) != row.end())
                to = *std::next(it);
            if (to < 0)
                return;
            if (Fl::event_alt()) {
                const auto &q = tree.nodes[to];
                apply(risp_edit::move(tree.source, p.start, p.end, q.start, q.end,
                                      key == FL_Left ? Placement::Before : Placement::After));
            } else
                choose(to);
        }
    }
    int keydown() {
        int key = Fl::event_key();
        if (key == FL_Escape && grab >= 0) {
            grab = target = -1;
            dragging = false;
            redraw();
        } else if (Fl::event_state(FL_COMMAND)) {
            if (Fl::event_shift() && key == 'm')
                gesture(Gesture::Mark);
            else if (Fl::event_shift() && key == 'f')
                gesture(Gesture::Focus);
            else if (Fl::event_shift() && key == 'u')
                gesture(Gesture::Expand);
            else if (key == 'c')
                clipboard(Copy);
            else if (key == 'v')
                clipboard(Paste);
            else if (key == 'x')
                clipboard(Cut);
            else if (key == 'a')
                clipboard(SelectAll);
            else if (key == 'z')
                clipboard(Fl::event_shift() ? Redo : Undo);
            else if (key == 'd' && (Fl::event_state() & duplicate_modifiers()) == duplicate_modifiers())
                gesture(Gesture::Duplicate);
            else
                return 0;
        } else if (key == FL_Escape || key == FL_Tab || (key >= FL_Left && key <= FL_Down)) {
            keyboard_move(key);
        } else if (key == FL_Delete || key == FL_BackSpace)
            gesture(Gesture::Remove);
        else if (key == ' ')
            gesture(Gesture::Fold);
        else if (key == FL_Enter || key == FL_KP_Enter || key == FL_F + 2)
            begin_edit(Fl::event_shift());
        else if (Fl::event_length() > 0 && !Fl::event_ctrl() && !Fl::event_alt() &&
                 static_cast<unsigned char>(*Fl::event_text()) >= 32) {
            begin_edit();
            field->insert(Fl::event_text(), Fl::event_length());
        } else
            return 0;
        return 1;
    }

  public:
    StructureCanvas(int X, int Y, int W, int H) : Fl_Group(X, Y, W, H) {
        box(FL_FLAT_BOX);
        color(fl_rgb_color(250, 251, 253));
        vertical = new Fl_Scrollbar(X + W - rail, Y, rail, H - rail);
        horizontal = new Fl_Scrollbar(X, Y + H - rail, W - rail, rail);
        horizontal->type(FL_HORIZONTAL);
        for (auto *bar : {horizontal, vertical}) {
            bar->linesize(28);
            bar->callback(
                [](Fl_Widget *sender, void *ptr) {
                    auto &c = *static_cast<StructureCanvas *>(ptr);
                    auto *bar = static_cast<Fl_Scrollbar *>(sender);
                    if (bar == c.vertical)
                        c.scroll(c.dx, bar->value());
                    else
                        c.scroll(bar->value(), c.dy);
                },
                this);
            bar->hide();
        }
        field = new Field(X, Y, 200, 34);
        field->box(FL_FLAT_BOX);
        field->color(FL_WHITE);
        field->textfont(FL_COURIER);
        field->textsize(16);
        field->textcolor(ink);
        field->selection_color(selection);
        field->cursor_color(accent);
        field->when(FL_WHEN_CHANGED);
        field->callback(
            [](Fl_Widget *, void *data) {
                auto &canvas = *static_cast<StructureCanvas *>(data);
                canvas.position_field();
                canvas.redraw();
            },
            this);
        field->hide();
        end();
    }
    bool editing() const { return field->visible(); }
    int selected_piece() const { return dirty || !visible() ? -1 : active; }
    bool read_source() { return parse(); }
    const Structure &model() const { return tree; }
    void select_ancestor(int id) {
        for (int p = selected_piece(); p >= 0; p = tree.nodes[p].parent) {
            if (p == id) {
                choose(id);
                focus_here();
                break;
            }
        }
    }
    void finish(bool commit) {
        if (!editing())
            return;
        std::string value(field->value(), field->size());
        field->hide();
        if (commit && (!inserting || !value.empty()) &&
            value != tree.source.substr(edit_start, edit_end - edit_start)) {
            int start = edit_start + int(prefix.size());
            apply(edit_start, edit_end, prefix + value + suffix, start, start + int(value.size()));
        } else
            focus_here();
        view->source_bar->redraw();
        redraw();
    }
    void changed(int pos, int added, int removed) {
        if (view->replacing) {
            tree.unfold_all();
            tree.marked.clear();
            dx = dy = 0;
        } else
            tree.shift_folds(pos, added, removed);
        dirty = reflow = true;
        view->pending_projection = view->notation == Source;
        view->notice.clear();
        view->notation_bar->redraw();
        view->source_bar->redraw();
    }
    void notation(Action mode) {
        finish(true);
        sync_text();
        view->notice.clear();
        if (mode == Source) {
            hide();
            view->notation = Source;
            refresh_text();
        } else {
            if (!parse()) {
                fallback();
                return;
            }
            tree.notation = mode;
            active = selected();
            if (active >= 0)
                tree.reveal(active);
            all = false;
            view->definitions->hide();
            view->excerpt->hide();
            view->notation = mode;
            show();
            reflow = true;
            ensure_visible(active);
        }
        view->source_bar->redraw();
        view->notation_bar->redraw();
        focus_here();
        view->workspace->redraw();
    }
    void reveal_selection() {
        if (!visible()) {
            if (parse()) {
                int id = selected();
                if (id >= 0)
                    tree.reveal(id);
            }
            refresh_text();
            return;
        }
        if (!parse()) {
            fallback();
            return;
        }
        active = selected();
        all = false;
        if (active >= 0)
            tree.reveal(active);
        reflow = true;
        ensure_visible(active);
        view->source_bar->redraw();
        redraw();
    }
    bool select_paren(int pos) {
        if (!parse())
            return false;
        int id = tree.list_at_paren(pos);
        if (id < 0)
            return false;
        choose(id);
        refresh_text();
        focus_here();
        return true;
    }
    void toggle_source_fold(int start) {
        if (!parse())
            return;
        int id = tree.opening_at(start);
        if (id < 0)
            return;
        view->notice.clear();
        tree.toggle_fold(start);
        select_range(start, start);
        refresh_text();
        focus_here();
    }
    void gesture(Gesture op) {
        finish(true);
        view->notice.clear();
        sync_text();
        if (op == Gesture::Expand || op == Gesture::Clear) {
            if (op == Gesture::Expand)
                tree.unfold_all();
            else {
                tree.marked.clear();
                if (tree.focused() && parse()) {
                    tree.focus(tree.enclosing(tree.focus_start, tree.focus_start));
                    int id = visible() ? active : selected();
                    if (id >= 0)
                        tree.reveal(id);
                }
            }
        } else if (!parse()) {
            fallback();
            return;
        } else if (op == Gesture::Focus || op == Gesture::Mark) {
            int id = visible() ? active : selected();
            if (op == Gesture::Mark) {
                tree.toggle_mark(id);
                if (id >= 0)
                    tree.reveal(id);
            } else if (tree.focused()) {
                tree.leave_focus();
                // Leaving Focus restores manual folds. If the selection
                // is inside one, select its summary, keeping it folded.
                int outer = tree.outer_fold(id);
                if (outer != id)
                    choose(outer, false);
            } else
                tree.focus(id);
        } else if (!visible()) {
            if (op != Gesture::Parent && op != Gesture::Fold)
                return;
            int node = selected(true);
            if (node < 0)
                return;
            const auto &p = tree.nodes[node];
            int a, b;
            if (op == Gesture::Parent) {
                if (view->source.selection_position(&a, &b) && p.start == a && p.end == b &&
                    p.parent >= 0)
                    node = p.parent;
                choose(node);
            } else if (p.group()) {
                tree.toggle_fold(p.start);
                select_range(p.start, p.start);
            }
        } else if (op == Gesture::Edit || op == Gesture::Insert) {
            begin_edit(op == Gesture::Insert);
            return;
        } else if (active >= 0 || all) {
            if (op == Gesture::Remove) {
                if (all)
                    apply(0, int(tree.source.size()), "", 0, 0);
                else {
                    auto &p = tree.nodes[active];
                    apply(p.start, p.end, "", p.start, p.start);
                }
            } else if (active >= 0) {
                auto &p = tree.nodes[active];
                if (op == Gesture::Parent && p.parent >= 0)
                    choose(p.parent);
                if (op == Gesture::Fold)
                    fold(active);
                if (op == Gesture::Duplicate)
                    apply(risp_edit::duplicate(tree.source, p.start, p.end));
            }
            return;
        }
        if (visible()) {
            reflow = true;
            ensure_visible(active);
        } else
            refresh_text();
        focus_here();
        view->notation_bar->redraw();
        view->source_bar->redraw();
    }
    void clipboard(EditAction action) {
        if (editing()) {
            switch (action) {
                case Undo:
                    field->undo();
                    break;
                case Redo:
                    field->redo();
                    break;
                case Copy:
                    field->copy(1);
                    break;
                case Cut:
                    field->copy(1);
                    field->cut();
                    break;
                case Paste:
                    Fl::paste(*field, 1);
                    break;
                case SelectAll:
                    field->insert_position(field->size(), 0);
                    break;
            }
            return;
        }
        if (action == Undo || action == Redo) {
            int pos = 0;
            auto &src = view->source;
            bool done = action == Undo ? src.undo(&pos) : src.redo(&pos);
            if (done) {
                pos = std::clamp(pos, 0, src.length());
                select_range(pos, pos);
                reveal_selection();
            }
        } else if (action == SelectAll) {
            select_range(0, int(tree.source.size()));
            active = -1;
            all = true;
            redraw();
        } else if (action == Paste)
            Fl::paste(*this, 1);
        else if (active >= 0 || all) {
            const std::string_view selected = all ? std::string_view(tree.source) : tree.raw(active);
            Fl::copy(selected.data(), int(selected.size()), 1);
            if (action == Cut)
                gesture(Gesture::Remove);
        }
    }

    void resize(int X, int Y, int W, int H) override {
        Fl_Widget::resize(X, Y, W, H);
        vertical->resize(X + page_w(), Y, rail, page_h());
        horizontal->resize(X, Y + page_h(), page_w(), rail);
        reflow = true;
        redraw();
    }

  private:
    void paint(const Part &p, int id) {
        const int a = origin_x() + p.x, b = origin_y() + p.y, W = p.w, H = p.h;
        if (a + W < x() - 4 || a > x() + w() || b + H < y() - 4 || b > y() + h())
            return;
        const auto &t = tones[p.color];
        bool chosen = active == id || (all && p.parent < 0);
        bool hot = hover == id && !dragging;
        Fl_Color fg = p.comment() ? secondary : p.kind == Part::String ? accent : ink;
        if (p.kind == Part::Atom) {
            char style = word_style(tree.raw(id));
            if (style == 'B')
                fg = tones[0].dark;
            if (style == 'C')
                fg = tones[2].dark;
        }
        int center = a + W / 2, cy = b + H / 2;
        switch (p.style) {
            case Part::Piece: {
                // A rounded tab on the left connects each nested form to its
                // containing piece. The dark key and inset tokens are editable.
                int tab = b + p.disclosure.y + 10;
                fl_color(fl_color_average(t.edge, FL_WHITE, .68f));
                fl_rounded_rectf(a + 7, b + 3, W - 7, H, 13);
                round_box(a + 7, b, W - 7, H, 13, t.light, t.edge);
                fl_color(t.light);
                fl_pie(a, tab - 9, 18, 18, 0, 360);
                fl_color(t.edge);
                fl_arc(a, tab - 9, 18, 18, 100, 260);
                // Leave a grip separate from the fold arrow.
                for (int off : {-3, 0, 3})
                    fl_rectf(a + 4, tab + off, 2, 1);
                break;
            }
            case Part::Key:
                round_box(a, b, W, H, 8, t.dark, t.dark);
                fg = FL_WHITE;
                break;
            case Part::Token:
                round_box(a, b, W, H, 8, FL_WHITE, fl_color_average(t.edge, divider, .5f));
                if (p.list())
                    fg = t.dark;
                break;
            case Part::Fold:
                round_box(a, b, W, H, 10, t.light, t.edge);
                fg = t.dark;
                center += 8;
                break;
            case Part::Paper:
                round_box(a, b, W, H, 7, fl_color_average(t.light, FL_WHITE, .4f), t.light);
                break;
            case Part::Circuit:
                round_box(a, b, W, H, 10, fl_color_average(t.light, FL_WHITE, .45f), t.edge);
                break;
            case Part::Plain:
                break;
        }
        if (!p.label.empty()) {
            fl_color(fg);
            fl_font(p.font, p.size);
            center_text(p.label, center, cy, true);
        }
        for (const auto &m : p.marks) {
            if (m.text.empty()) {
                fl_color(tree.notation == Category ? t.dark : t.edge);
                if (tree.notation == Category)
                    fl_line_style(FL_SOLID, 2);
                fl_line(a + m.x, b + m.y, a + m.dx, b + m.dy);
                fl_line_style(0);
            } else {
                fl_color(t.dark);
                if (tree.notation == Math)
                    fl_font(FL_TIMES, 22);
                else
                    fl_font(FL_COURIER_BOLD, 16);
                center_text(m.text, a + m.x, b + m.y);
            }
        }
        if (p.group()) {
            Rect g = p.disclosure;
            arrow(a + g.x + g.w / 2, b + g.y + g.h / 2, p.collapsed, t.dark);
        }
        // A mark stays visible even when the enclosing branch is folded.
        if (tree.marked.count(p.start) || (p.collapsed && tree.contains_mark(p))) {
            const auto amber = fl_rgb_color(211, 131, 8);
            fl_color(amber);
            fl_line_style(FL_SOLID, 2);
            fl_rounded_rect(a + 1, b + 1, W - 2, H - 2, 7);
            fl_line_style(0);
            fl_pie(a + W - 8, b - 3, 10, 10, 0, 360);
            fl_color(FL_WHITE);
            fl_pie(a + W - 5, b, 4, 4, 0, 360);
        }
        if (chosen || hot) {
            fl_color(chosen ? accent : t.dark);
            fl_line_style(FL_SOLID, chosen ? 2 : 1);
            fl_rounded_rect(a - 2, b - 2, W + 4, H + 4, 9);
            fl_line_style(0);
        }
    }
    void drop_mark() {
        if (!dragging || grab < 0)
            return;
        if (target >= 0) {
            auto &p = tree.nodes[target];
            const int a = origin_x() + p.x, b = origin_y() + p.y;
            fl_color(accent);
            fl_line_style(FL_SOLID | FL_CAP_ROUND, 3);
            if (placement == Placement::Inside)
                fl_rounded_rect(a, b, p.w, p.h, 9);
            else {
                const int side = a + (placement == Placement::Before ? -3 : p.w + 3);
                fl_line(side, b, side, b + p.h);
            }
            fl_line_style(0);
        }
        auto &p = tree.nodes[grab];
        std::string name = p.group() ? tree.summary(grab) : Structure::shorten(tree.raw(grab), 26);
        int W = Structure::measure(name, FL_COURIER_BOLD, 14) + 22;
        int left = std::max(x() + 4, std::min(mouse_x + 12, x() + w() - W - 6));
        round_box(left, mouse_y + 10, W, 31, 7, target >= 0 ? accent : secondary, FL_WHITE);
        fl_color(FL_WHITE);
        center_text(name, left + 11, mouse_y + 25);
    }
    Rect add_button() const { return {22, tree.height - 16, 110, 29}; }
    void draw() override {
        layout();
        fl_push_clip(x(), y(), w(), h());
        fl_color(color());
        fl_rectf(x(), y(), w(), h());
        fl_push_clip(x(), y(), page_w(), page_h());
        if (tree.notation == Blocks || tree.notation == Category) {
            fl_color(fl_rgb_color(221, 228, 237));
            for (int i = x() + 14 - dx % 22; i < x() + w(); i += 22)
                for (int j = y() + 14 - dy % 22; j < y() + h(); j += 22)
                    fl_point(i, j);
        }
        for (int i = 0; i < int(tree.nodes.size()); i++)
            if (!tree.nodes[i].hidden)
                paint(tree.nodes[i], i);
        auto r = add_button();
        round_box(origin_x() + r.x, origin_y() + r.y, r.w, r.h, 7, FL_WHITE, divider);
        fl_font(FL_HELVETICA_BOLD, 13);
        fl_color(accent);
        center_text("+  New form", origin_x() + r.x + r.w / 2, origin_y() + r.y + r.h / 2, true);
        drop_mark();
        fl_pop_clip();
        if (editing()) {
            round_box(field->x() - 3, field->y() - 3, field->w() + 6, field->h() + 6, 7, FL_WHITE,
                      accent);
        }
        for (auto *widget : {static_cast<Fl_Widget *>(vertical), static_cast<Fl_Widget *>(horizontal),
                             static_cast<Fl_Widget *>(field)})
            if (widget->visible())
                draw_child(*widget);
        fl_pop_clip();
    }
    void drag_to(int px, int py) {
        target = -1;
        if (grab < 0 || !Fl::event_inside(this))
            return;
        mouse_x = px;
        mouse_y = py;
        if (py < y() + 18)
            scroll(dx, dy - 18);
        if (py > y() + page_h() - 18)
            scroll(dx, dy + 18);
        if (px < x() + 18)
            scroll(dx - 18, dy);
        if (px > x() + page_w() - 18)
            scroll(dx + 18, dy);
        target = tree.drop_target(grab, px - origin_x(), py - origin_y(), placement);
    }
    void popup(int id) {
        constexpr const char *labels[] = {"Edit source…",   "Add expression…", "Select parent",
                                          "Fold or unfold", "Mark or unmark",  "Focus or leave focus",
                                          "Show all",       "Duplicate",       "Delete"};
        Fl_Menu_Item menu[std::size(labels) + 1] = {};
        for (size_t i = 0; i < std::size(labels); ++i)
            menu[i].label(labels[i]);
        if (id < 0) {
            begin_edit(true, true);
            return;
        }
        if (auto *item = menu->popup(Fl::event_x(), Fl::event_y())) {
            static const Gesture ops[] = {Gesture::Edit,   Gesture::Insert,    Gesture::Parent,
                                          Gesture::Fold,   Gesture::Mark,      Gesture::Focus,
                                          Gesture::Expand, Gesture::Duplicate, Gesture::Remove};
            gesture(ops[item - menu]);
        }
    }
    int handle(int ev) override {
        if (ev == FL_FOCUS || ev == FL_UNFOCUS) {
            redraw();
            return 1;
        }
        if (ev == FL_KEYDOWN) {
            if (editing())
                return 0; // the focused field already declined this key
            return keydown();
        }
        if (ev == FL_PASTE) {
            if (!view || view->replacing || !visible() || dirty)
                return 1;
            std::string clip(Fl::event_text(), Fl::event_length());
            if (!clip.empty() && clip.find('\0') == std::string::npos) {
                if (editing())
                    field->insert(clip.c_str());
                else if (all)
                    apply(0, int(tree.source.size()), clip, 0, int(clip.size()));
                else if (active >= 0) {
                    auto &p = tree.nodes[active];
                    apply(p.start, p.end, clip, p.start, p.start + int(clip.size()));
                } else {
                    begin_edit(true, true);
                    field->insert(clip.c_str());
                    finish(true);
                }
            }
            return 1;
        }
        if (ev == FL_MOUSEWHEEL && !editing()) {
            int sx = Fl::event_dx(), sy = Fl::event_dy();
            if (Fl::event_shift() && !sx) {
                sx = sy;
                sy = 0;
            }
            scroll(dx + sx * 30, dy + sy * 30);
            return 1;
        }
        if (ev == FL_PUSH && editing() && !Fl::event_inside(field)) {
            finish(true);
            if (!visible())
                return 1;
        }
        if (editing() || (ev == FL_PUSH && ((vertical->visible() && Fl::event_inside(vertical)) ||
                                            (horizontal->visible() && Fl::event_inside(horizontal)))))
            return Fl_Group::handle(ev);
        if (ev == FL_LEAVE) {
            hover = -1;
            redraw();
            return 1;
        }
        if (ev == FL_ENTER)
            return 1;
        int px = Fl::event_x(), py = Fl::event_y();
        if (ev == FL_DRAG) {
            if (grab >= 0 && !Fl::event_is_click()) {
                dragging = true;
                drag_to(px, py);
                redraw();
            }
            return 1;
        }
        if (ev == FL_RELEASE) {
            if (dragging && target >= 0 && grab >= 0 && Fl::event_inside(this)) {
                auto &p = tree.nodes[grab], &q = tree.nodes[target];
                apply(risp_edit::move(tree.source, p.start, p.end, q.start, q.end, placement));
            }
            grab = target = -1;
            dragging = false;
            redraw();
            return 1;
        }
        if (ev != FL_PUSH && ev != FL_MOVE)
            return Fl_Group::handle(ev);
        layout();
        int u = px - origin_x(), v = py - origin_y(), id = tree.hit(u, v);
        if (ev == FL_MOVE) {
            if (id != hover) {
                hover = id;
                redraw();
            }
            return 1;
        }
        if (!Fl::event_inside(this))
            return 0;
        take_focus();
        grab = target = -1;
        dragging = false;
        if (add_button().contains(u, v)) {
            begin_edit(true, true);
            return 1;
        }
        choose(id, false);
        if (Fl::event_button() == FL_RIGHT_MOUSE) {
            popup(id);
            return 1;
        }
        if (id >= 0) {
            auto &p = tree.nodes[id];
            if (p.disclosure.contains(u - p.x, v - p.y))
                fold(id);
            else if (Fl::event_clicks())
                begin_edit();
            else
                grab = id;
        } else if (Fl::event_clicks())
            begin_edit(true, true);
        return 1;
    }
};

void structure_changed(int pos, int added, int removed) {
    if (view->canvas)
        view->canvas->changed(pos, added, removed);
}
