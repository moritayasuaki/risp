// A persistent view switcher belongs to Definitions, independent of the
// optional inspector. In a narrow split the same control becomes a menu.
class NotationBar : public Fl_Menu_Button {
    int hover = -1;
    static constexpr const char *short_name[] = {"Source", "Blocks", "Indent", "Math", "Diagram"};
    static constexpr int count = int(std::size(short_name));
    static_assert(std::size(notations) == count);
    static constexpr Gesture tools[] = {Gesture::Mark, Gesture::Focus, Gesture::Expand};
    int tool_width() const { return w() < 420 ? 60 : 80; }
    int split() const { return x() + w() - 3 * tool_width() - 12; }
    bool compact() const { return split() - x() < 345; }
    int left(int i) const { return x() + 8 + (split() - x() - 16) * i / count; }
    int pick() const {
        for (int i = 0; i < 3; ++i)
            if (Fl::event_inside(split() + 5 + i * tool_width(), y() + 6, tool_width() - 3, h() - 12))
                return count + i;
        if (compact())
            return -1;
        for (int i = 0; i < count; i++)
            if (Fl::event_x() >= left(i) && Fl::event_x() < left(i + 1))
                return i;
        return -1;
    }
    void icon(int i, int a, int b) {
        fl_line_style(FL_SOLID | FL_CAP_ROUND, 1);
        switch (i) {
            case 0:
                fl_font(FL_COURIER_BOLD, 14);
                center_text("( )", a, b, true);
                break;
            case 1:
                fl_rounded_rect(a - 7, b - 7, 11, 9, 2);
                fl_rounded_rectf(a - 2, b - 1, 10, 8, 2);
                break;
            case 2:
                for (int d = 0; d < 3; d++)
                    fl_line(a - 7 + d * 4, b - 5 + d * 5, a + 7, b - 5 + d * 5);
                break;
            case 3:
                fl_font(FL_TIMES_ITALIC, 17);
                center_text("fx", a, b, true);
                break;
            case 4:
                fl_rect(a - 8, b - 3, 6, 6);
                fl_line(a - 2, b, a + 4, b);
                fl_rectf(a + 4, b - 3, 6, 6);
                break;
        }
        fl_line_style(0);
    }
    void draw() override {
        fl_color(FL_WHITE);
        fl_rectf(x(), y(), w(), h());
        const auto &model = view->canvas->model();
        fl_color(divider);
        fl_line(split(), y() + 8, split(), y() + h() - 8);
        for (int i = 0; i < 3; ++i) {
            const int a = split() + 5 + tool_width() * i, W = tool_width() - 3;
            const bool emphasis = i == 0 && !model.marked.empty();
            const bool on = i == 1 && model.focused();
            std::string label;
            if (i == 0) {
                label = w() < 420 ? "Mark" : "★ Mark";
                if (emphasis)
                    label += " " + std::to_string(model.marked.size());
            } else if (i == 1)
                label = on ? (w() < 420 ? "Exit" : "Exit focus") : "Focus";
            else
                label = "Show all";
            auto bg = emphasis             ? fl_rgb_color(255, 236, 183)
                      : on                 ? accent
                      : hover == count + i ? section
                                           : FL_WHITE;
            round_box(a, y() + 6, W, h() - 12, 7, bg, (emphasis || on) ? bg : divider);
            fl_font(FL_HELVETICA_BOLD, w() < 420 ? 11 : 12);
            fl_color(emphasis ? fl_rgb_color(117, 67, 0) : on ? FL_WHITE : ink);
            fl_push_clip(a + 1, y(), W - 2, h());
            center_text(label, a + W / 2, y() + h() / 2, true);
            fl_pop_clip();
        }
        if (compact()) {
            for (auto &item : notations)
                if (item.action == view->notation) {
                    round_box(x() + 7, y() + 5, split() - x() - 14, h() - 10, 7, section, divider);
                    fl_color(ink);
                    fl_font(FL_HELVETICA_BOLD, 14);
                    fl_push_clip(x() + 8, y(), std::max(1, split() - x() - 33), h());
                    center_text(item.action == Category ? "Diagram"
                                : item.action == Indent ? "Indent"
                                                        : item.title,
                                x() + 14, y() + h() / 2);
                    fl_pop_clip();
                    arrow(split() - 19, y() + h() / 2, false, accent);
                }
        } else {
            for (int i = 0; i < count; i++) {
                bool on = notations[i].action == view->notation;
                int a = left(i), W = left(i + 1) - a;
                if (on || i == hover) {
                    auto fill = on ? fl_rgb_color(215, 242, 235) : section;
                    round_box(a, y() + 6, W - 2, h() - 12, 7, fill, fill);
                }
                fl_color(on ? accent : secondary);
                bool wide = split() - x() >= 477;
                Fl_Font font = on ? FL_HELVETICA_BOLD : FL_HELVETICA;
                int size = split() - x() > 385 ? 14 : 12;
                int span = Structure::measure(short_name[i], font, size) + (wide ? 26 : 0);
                int start = a + (W - span) / 2;
                if (wide)
                    icon(i, start + 9, y() + h() / 2);
                fl_font(font, size);
                center_text(short_name[i], start + (wide ? 26 : 0), y() + h() / 2);
            }
        }
        fl_color(divider);
        fl_line(x(), y() + h() - 1, x() + w(), y() + h() - 1);
    }
    int handle(int ev) override {
        if (compact() && ev == FL_PUSH && Fl::event_x() < split())
            return Fl_Menu_Button::handle(ev);
        switch (ev) {
            case FL_PUSH: {
                int k = pick();
                if (k >= count)
                    view->canvas->gesture(tools[k - count]);
                else if (k >= 0)
                    enqueue(notations[k].action);
                return 1;
            }
            case FL_ENTER:
            case FL_MOVE: {
                int k = pick();
                if (hover != k) {
                    hover = k;
                    redraw();
                }
                return 1;
            }
            case FL_LEAVE:
                hover = -1;
                redraw();
                return 1;
            default:
                return 0;
        }
    }

  public:
    NotationBar(int x, int y, int w, int h) : Fl_Menu_Button(x, y, w, h) {
        for (auto &item : notations)
            add(item.title, 0, ::callback, action_id(item.action));
        tooltip("Mark important pieces. Focus keeps the selection and marks visible. Show all opens "
                "every fold.");
    }
};

class DefinitionsBar : public Fl_Widget {
    struct Command {
        const char *name;
        Gesture op;
        int width;
    };
    static constexpr Command actions[] = {{"Parent", Gesture::Parent, 62},
                                          {"Fold", Gesture::Fold, 48},

                                          {"Edit", Gesture::Edit, 46},
                                          {"+ Add", Gesture::Insert, 57}};
    int hover = -1;
    int count() const { return view->notation == Source ? 2 : 4; }
    int buttons(bool paint, bool hit = false) {
        int end = x() + w() - 10;
        for (int i = count() - 1; i >= 0; --i) {
            auto &c = actions[i];
            int a = end - c.width;
            if (a < x() + 108)
                break;
            if (paint) {
                round_box(a, y() + 6, c.width, h() - 12, 6, hover == i ? selection : FL_WHITE, divider);
                fl_font(FL_HELVETICA_BOLD, 12);
                fl_color(i == 3 ? accent : ink);
                center_text(c.name, a + c.width / 2, y() + h() / 2, true);
            } else if (hit && Fl::event_inside(a, y() + 6, c.width, h() - 12))
                return i;
            end = a - 5;
        }
        return hit ? -1 : end;
    }
    // Keep the closest enclosing forms when space is tight. Each crumb
    // takes the selection to the exact parent in the current notation.
    int path(bool paint) {
        auto &canvas = *view->canvas;
        int id = canvas.selected_piece();
        if (id < 0 || canvas.editing() || !view->notice.empty())
            return -1;
        const auto &s = canvas.model();
        if (s.nodes[id].parent < 0)
            return -1;
        int left = x() + 113, space = buttons(false) - left - 9;
        std::vector<int> items;
        for (int j = id; j >= 0; j = s.nodes[j].parent) {
            int width = Structure::measure(s.path_label(j), FL_HELVETICA_BOLD, 12) + 16;
            if (width > space)
                break;
            space -= width + 13;
            items.push_back(j);
        }
        if (items.size() < 2)
            return -1;
        for (auto it = items.rbegin(); it != items.rend(); ++it) {
            auto text = s.path_label(*it);
            int width = Structure::measure(text, FL_HELVETICA_BOLD, 12) + 16;
            if (paint) {
                auto fill = *it == id ? selection : FL_WHITE;
                round_box(left, y() + 7, width, h() - 14, 6, fill, fill);
                fl_color(*it == id ? accent : ink);
                center_text(text, left + 8, y() + h() / 2);
                if (*it != id) {
                    fl_font(FL_HELVETICA, 17);
                    fl_color(secondary);
                    center_text("›", left + width + 6, y() + h() / 2, true);
                }
            } else if (Fl::event_inside(left, y() + 7, width, h() - 14))
                return *it;
            left += width + 13;
        }
        return paint ? id : -1;
    }
    void draw() override {
        fl_color(section);
        fl_rectf(x(), y(), w(), h());
        fl_color(ink);
        fl_font(FL_HELVETICA_BOLD, 14);
        center_text("Definitions", x() + 16, y() + h() / 2);
        int space = buttons(true) - x() - 130;
        if (path(true) >= 0)
            return;
        std::string info = view->coords;
        if (!view->notice.empty())
            info = view->notice;
        else if (view->canvas->editing())
            info = "Enter to apply   ·   Esc to cancel";
        else if (view->notation != Source && space > 258)
            info = "Double-click to edit   ·   Drag to move";
        if (space > 35) {
            fl_push_clip(x() + 116, y(), space, h());
            fl_font(FL_HELVETICA, 12);
            fl_color(secondary);
            center_text(info, x() + 116, y() + h() / 2);
            fl_pop_clip();
        }
    }
    int handle(int ev) override {
        if (ev == FL_PUSH) {
            int i = buttons(false, true);
            if (i >= 0)
                view->canvas->gesture(actions[i].op);
            else if (int node = path(false); node >= 0)
                view->canvas->select_ancestor(node);
            return 1;
        }
        if (ev == FL_ENTER || ev == FL_MOVE || ev == FL_LEAVE) {
            int id = ev == FL_LEAVE ? -1 : buttons(false, true);
            if (hover != id) {
                hover = id;
                redraw();
            }
            return 1;
        }
        return 0;
    }

  public:
    DefinitionsBar(int x, int y, int w, int h) : Fl_Widget(x, y, w, h) {}
};

class SourceEditor : public Fl_Text_Editor {
    bool selecting_list = false;
    int raw_position(int pos) const {
        return this == view->excerpt ? view->projection.to_source(pos) : pos;
    }
    int gutter_list(int row) const {
        if (!mLineStarts || row < 0 || row >= mNVisibleLines)
            return -1;
        int pos = mLineStarts[row];
        auto *text = buffer();
        if (pos < 0 || pos >= text->length() || (pos && text->byte_at(pos - 1) != '\n'))
            return -1;
        while (pos < text->length() && (text->byte_at(pos) == ' ' || text->byte_at(pos) == '\t'))
            ++pos;
        if (pos >= text->length() || text->byte_at(pos) != '(')
            return -1;
        int start = raw_position(pos);
        return view->canvas->model().opening_at(start) >= 0 ? start : -1;
    }
    // Draw the original line numbers even when several source lines
    // occupy a single summary. Wrapped continuations get no extra arrow.
    void draw() override {
        Fl_Text_Editor::draw();
        if (!mLineStarts || mMaxsize <= 0 || !view->canvas)
            return;
        auto &v = *view;
        bool valid = v.source.length() <= 1024 * 1024 && v.canvas->read_source();
        const int W = linenumber_width();
        fl_push_clip(x(), text_area.y, W, text_area.h);
        fl_color(FL_WHITE);
        fl_rectf(x(), text_area.y, W, text_area.h);
        int line = 1, prev = 0;
        for (int i = 0; i < mNVisibleLines; ++i) {
            int pos = mLineStarts[i];
            if (pos < 0 || pos > buffer()->length() || (pos && buffer()->byte_at(pos - 1) != '\n'))
                continue;
            int actual = raw_position(pos);
            line += v.source.count_lines(prev, actual);
            prev = actual;
            int cy = text_area.y + i * mMaxsize + mMaxsize / 2;
            auto number = std::to_string(line);
            fl_font(FL_COURIER, line > 9999 ? 9 : 12);
            fl_color(secondary);
            center_text(number, x() + 33 - int(fl_width(number.c_str())), cy);
            int start = valid ? gutter_list(i) : -1;
            if (start >= 0) {
                bool closed = v.canvas->model().folded(start);
                arrow(x() + 45, cy, closed, closed ? accent : fl_rgb_color(143, 163, 179));
            }
        }
        fl_pop_clip();
    }

  public:
    using Fl_Text_Editor::Fl_Text_Editor;
    int handle(int ev) override {
        if (ev == FL_PUSH)
            selecting_list = false;
        if (selecting_list && (ev == FL_DRAG || ev == FL_RELEASE)) {
            if (ev == FL_RELEASE)
                selecting_list = false;
            return 1;
        }
        if (ev == FL_PASTE && (!view || view->replacing || !visible()))
            return 1;
        const bool projected = view && this == view->excerpt;
        if (projected && ev == FL_KEYDOWN && Fl::event_state(FL_COMMAND)) {
            switch (Fl::event_key()) {
                case 'a':
                    excerpt_action(SelectAll);
                    return 1;
                case 'v':
                    excerpt_action(Paste);
                    return 1;
                case 'x':
                    excerpt_action(Cut);
                    return 1;
                case 'c':
                    excerpt_action(Copy);
                    return 1;
                case 'z':
                    excerpt_action(Fl::event_shift() ? Redo : Undo);
                    return 1;
            }
        }
        if (ev == FL_PUSH && Fl::event_button() == FL_LEFT_MOUSE) {
            if (Fl::event_x() < x() + linenumber_width()) {
                if (mMaxsize > 0 &&
                    Fl::event_inside(x() + 35, text_area.y, linenumber_width() - 35, text_area.h) &&
                    view->canvas->read_source()) {
                    int start = gutter_list((Fl::event_y() - text_area.y) / mMaxsize);
                    if (start >= 0) {
                        selecting_list = true;
                        view->canvas->toggle_source_fold(start);
                        return 1;
                    }
                }
                return Fl_Text_Editor::handle(ev);
            }
            int pos = xy_to_position(Fl::event_x(), Fl::event_y(), CHARACTER_POS);
            if (pos >= 0 && pos < buffer()->length()) {
                if (projected) {
                    if (auto *span = view->projection.at(pos)) {
                        selecting_list = true;
                        view->canvas->toggle_source_fold(span->start);
                        return 1;
                    }
                }
                if (Fl::event_clicks() &&
                    (buffer()->byte_at(pos) == '(' || buffer()->byte_at(pos) == ')') &&
                    view->canvas->select_paren(projected ? view->projection.to_source(pos) : pos)) {
                    selecting_list = true;
                    return 1;
                }
            }
        }
        // Native text drags carry display strings, including fold labels.
        // Structural dragging is handled separately on the visual canvas.
        if (projected && (ev == FL_DND_ENTER || ev == FL_DND_DRAG || ev == FL_DND_RELEASE))
            return 0;
        return Fl_Text_Editor::handle(ev);
    }
};
