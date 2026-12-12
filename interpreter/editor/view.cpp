// FLTK widgets for risp edit. The controller owns files, sessions and editor state.
#include <FL/Fl.H>
#include <FL/Fl_Box.H>
#include <FL/Fl_Multiline_Input.H>
#include <FL/Fl_Scrollbar.H>
#include <FL/Fl_Button.H>
#include <FL/Fl_Double_Window.H>
#include <FL/Fl_Group.H>
#include <FL/Fl_Menu_Button.H>
#include <FL/Fl_Native_File_Chooser.H>
#include <FL/Fl_Sys_Menu_Bar.H>
#include <FL/Fl_Text_Buffer.H>
#include <FL/Fl_Text_Display.H>
#include <FL/Fl_Text_Editor.H>
#include <FL/Fl_Tile.H>
#include <FL/fl_ask.H>
#include <FL/fl_draw.H>
#ifdef __APPLE__
#include <FL/platform.H>
#import <AppKit/AppKit.h>
#endif

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <memory>
#include <iterator>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "structural_edits.hpp"
#include "source_projection.hpp"

extern "C" int ed_structure(const char *, void *, void (*)(void *, int, int, int, int));

namespace {
// The numeric values form the interface to editor/widgets.rs.
enum Action { NoAction, New, Open, Save, SaveAs, Run, Stop, Send, Eof, Close, Changed,
              Check, FullAccess, HideReview, Modules, Stages, Definition, Explain,
              Back, Source, Blocks, Indent, Math, Category };

struct Inspection {
    Action action;
    const char *id;
    const char *title;
};
constexpr Inspection inspections[] = {
    {Check, "check", "Effects and imports"},
    {Modules, "modules", "Dependencies"},
    {Stages, "stages", "Staged code"},
    {Definition, "definition", "Go to definition"},
    {Explain, "explain", "Explain symbol"},
};
constexpr Inspection notations[] = {
    {Source, "source", "Source"},
    {Blocks, "blocks", "Blocks"},
    {Indent, "indent", "Indentation"},
    {Math, "math", "Math"},
    {Category, "category", "Category diagram"},
};
const Fl_Color ink = fl_rgb_color(27, 41, 57);
const Fl_Color secondary = fl_rgb_color(81, 100, 119);
const Fl_Color accent = fl_rgb_color(0, 105, 91);
const Fl_Color chrome = fl_rgb_color(248, 250, 252);
const Fl_Color section = fl_rgb_color(236, 241, 246);
const Fl_Color divider = fl_rgb_color(203, 214, 224);
const Fl_Color selection = fl_rgb_color(180, 230, 219);
constexpr int heading_height = 38;

using Vocabulary = std::set<std::string, std::less<>>;

// The draggable horizontal divider belongs to Fl_Tile. Opening the review
// changes only the width of the two panes above that divider.
struct Workspace : Fl_Group {
    using Fl_Group::Fl_Group;
    Fl_Group *code, *review;

    void layout() {
        const int side = review->visible() ? std::clamp(w() * 2 / 5, 270, 540) : 0;
        code->resize(x(), y(), w() - side - (side ? 1 : 0), h());
        if (side) review->resize(x() + w() - side, y(), side, h());
        redraw();
    }
    void resize(int X, int Y, int W, int H) override {
        Fl_Widget::resize(X, Y, W, H);
        layout();
    }
};

class StructureCanvas;
struct View {
    StructureCanvas *canvas = nullptr;
    Fl_Widget *notation_bar = nullptr;
    Fl_Widget *source_bar = nullptr;
    Action notation = Source;
    Fl_Text_Buffer source, styles, output, input, report, condensed, condensed_styles;
    SourceProjection projection;
    bool projecting = false, pending_projection = false, protected_edit = false;
    std::unique_ptr<Fl_Double_Window> window;
    Workspace *workspace;
    Fl_Text_Editor *definitions, *entry, *excerpt;
    Fl_Text_Editor *text_view() { return excerpt && excerpt->visible() ? excerpt : definitions; }
    Fl_Text_Display *transcript, *review;
    Fl_Box *status, *mode;
    std::string coords, notice;
    Fl_Button *stop, *send;
    Fl_Menu_Button *inspector;
    std::deque<int> actions;
    Vocabulary keywords, types;
    std::string source_copy, input_copy, chosen;
    bool replacing = false;
    int cursor = -1;
};
std::unique_ptr<View> view;

#ifdef __APPLE__
// FLTK 1.4.5 samples the current system pointer when it delivers a click.
// For queued events and accessibility input that can be a different row
// (or pane). Route the event using the point recorded by Cocoa instead.
Fl_Event_Dispatch previous_dispatch = nullptr;
int dispatch_pointer(int ev, Fl_Window *window) {
    if (view && window == view->window.get() &&
        (ev == FL_PUSH || ev == FL_RELEASE || ev == FL_MOVE)) {
        NSEvent *event = NSApp.currentEvent;
        NSWindow *native = event.window;
        const NSEventMask mouse = NSEventMaskLeftMouseDown | NSEventMaskLeftMouseUp |
            NSEventMaskLeftMouseDragged | NSEventMaskRightMouseDown | NSEventMaskRightMouseUp |
            NSEventMaskRightMouseDragged | NSEventMaskOtherMouseDown | NSEventMaskOtherMouseUp |
            NSEventMaskOtherMouseDragged | NSEventMaskMouseMoved;
        if (native && native == (NSWindow *)fl_xid(window) &&
            (NSEventMaskFromType(event.type) & mouse)) {
            NSPoint at = event.locationInWindow;
            float scale = Fl::screen_scale(window->screen_num());
            int x = int(at.x / scale);
            int y = int((native.contentView.frame.size.height - at.y) / scale);
            Fl::e_x_root += x - Fl::e_x;
            Fl::e_y_root += y - Fl::e_y;
            Fl::e_x = x;
            Fl::e_y = y;
        }
    }
    return previous_dispatch ? previous_dispatch(ev, window) : Fl::handle_(ev, window);
}
#endif

void enqueue(Action action) {
    auto &pending = view->actions;
    if (action != Changed || pending.empty() || pending.back() != Changed)
        pending.push_back(action);
}
void callback(Fl_Widget *, void *data) {
    enqueue(static_cast<Action>(reinterpret_cast<intptr_t>(data)));
}
void *action_id(Action action) { return reinterpret_cast<void *>(static_cast<intptr_t>(action)); }

std::string take_text(char *allocated) {
    if (!allocated) return {};
    std::string text(allocated);
    std::free(allocated);
    return text;
}

// FLTK style buffers have one entry per UTF-8 byte, including continuation bytes.
// Risp source strings use escapes for newlines: an edit can affect only these lines.
const Fl_Text_Display::Style_Table_Entry palette[] = {
    {ink, FL_COURIER, 16, 0, 0}, {fl_rgb_color(116, 50, 158), FL_COURIER, 16, 0, 0},
    {fl_rgb_color(37, 87, 168), FL_COURIER, 16, 0, 0}, {accent, FL_COURIER, 16, 0, 0},
    {fl_rgb_color(95, 112, 128), FL_COURIER_ITALIC, 16, 0, 0},
    {accent, FL_COURIER_BOLD, 16, Fl_Text_Display::ATTR_BGCOLOR, fl_rgb_color(220,243,237)},
    {fl_rgb_color(112,64,5), FL_COURIER_BOLD, 16, Fl_Text_Display::ATTR_BGCOLOR, fl_rgb_color(255,232,156)}
};

Vocabulary vocabulary(const char *text) {
    std::istringstream input(text);
    Vocabulary words;
    for (std::string word; input >> word;) words.insert(word);
    return words;
}

char word_style(std::string_view word) {
    if (view->keywords.find(word) != view->keywords.end()) return 'B';
    if (view->types.find(word) != view->types.end()) return 'C';
    return 'A';
}

bool delimiter(char c) {
    return c == '(' || c == ')' || c == '"' || c == ';' || std::isspace(static_cast<unsigned char>(c));
}

void structure_changed(int pos, int added, int removed);
void source_changed(int pos, int added, int removed, int, const char *, void *) {
    if (!added && !removed) return;
    auto &v = *view;
    v.cursor = -1;
    v.styles.replace(pos, pos + removed, std::string(added, 'A').c_str());
    int first = v.source.line_start(pos), last = v.source.line_end(pos + added);
    std::string text = take_text(v.source.text_range(first, last));
    std::string marks(text.size(), 'A');
    for (size_t i = 0; i < text.size();) {
        const size_t begin = i;
        char c = text[i++], style = 'A';
        if (c == ';') {
            style = 'E';
            while (i < text.size() && text[i] != '\n') ++i;
        } else if (c == '"') {
            style = 'D';
            while (i < text.size() && text[i] != '\n') {
                const char ch = text[i++];
                if (ch == '"') break;
                if (ch == '\\' && i < text.size() && text[i] != '\n') ++i;
            }
        } else if (!delimiter(c)) {
            while (i < text.size() && !delimiter(text[i])) ++i;
            style = word_style(std::string_view(text).substr(begin, i - begin));
        }
        std::fill(marks.begin() + begin, marks.begin() + i, style);
    }
    v.styles.replace(first, last, marks.c_str());
    v.definitions->redisplay_range(first, last);
    structure_changed(pos, added, removed);
    if (!v.replacing) enqueue(Changed);
}

void update_position() {
    auto &v = *view;
    const int pos = v.definitions->insert_position();
    if (pos == v.cursor) return;
    v.cursor = pos;
    const int line = v.source.count_lines(0, pos) + 1;
    const int column = v.source.count_displayed_characters(v.source.line_start(pos), pos) + 1;
    v.coords = "Ln " + std::to_string(line) + "    Col " + std::to_string(column);
    v.source_bar->redraw();
}

// Vector controls keep consistent line weights across display scales without
// relying on a symbol font or loading images from the document directory.
class Tool : public Fl_Button {
    const Action action;
    bool hover = false;

    void icon(int x, int y) {
        fl_line_style(FL_SOLID | FL_CAP_ROUND | FL_JOIN_ROUND, 2);
        switch (action) {
            case Run: fl_polygon(x - 5, y - 7, x + 7, y, x - 5, y + 7); break;
            case Stop: fl_rounded_rectf(x - 5, y - 5, 11, 11, 2); break;
            case Check: fl_line(x - 6, y, x - 2, y + 4, x + 6, y - 5); break;
            case Send:
                fl_line(x - 5, y, x, y - 5, x + 5, y);
                fl_line(x, y - 5, x, y + 6);
                break;
            case Back:
                fl_line(x + 6, y, x - 6, y);
                fl_line(x - 1, y - 5, x - 6, y, x - 1, y + 5);
                break;
            case HideReview:
                fl_line(x - 4, y - 4, x + 4, y + 4);
                fl_line(x - 4, y + 4, x + 4, y - 4);
                break;
            default: break;
        }
        fl_line_style(0);
    }
    void draw() override {
        const bool primary = action == Run || action == Send;
        const bool plain = action == Open || action == Save || action == HideReview || action == Back;
        Fl_Color bg = primary ? accent : (plain ? parent()->color() : FL_WHITE);
        Fl_Color fg = primary ? FL_WHITE : (action == Stop ? fl_rgb_color(159, 50, 52) : ink);
        if (!active_r()) {
            bg = section;
            fg = fl_rgb_color(110, 124, 139);
        } else if (value() || hover) {
            bg = fl_color_average(bg, ink, value() ? 0.80f : 0.92f);
        }
        fl_color(bg);
        fl_rounded_rectf(x(), y(), w(), h(), 7);
        if (!primary && !plain) {
            fl_color(divider);
            fl_rounded_rect(x(), y(), w(), h(), 7);
        }
        fl_font(labelfont(), labelsize());
        fl_color(fg);
        const int inset = plain ? 0 : 22;
        if (action == HideReview || action == Back) icon(x() + w()/2, y() + h()/2);
        else {
            if (inset) icon(x() + (w() - int(fl_width(label())))/2 - 4, y() + h()/2);
            fl_draw(label(), x() + inset, y(), w() - inset, h(), FL_ALIGN_CENTER);
        }
        if (Fl::focus() == this && Fl::visible_focus())
            draw_focus(FL_FLAT_BOX, x()+3, y()+3, w()-6, h()-6, bg);
    }
    int handle(int event) override {
        if (event == FL_ENTER || event == FL_LEAVE) {
            hover = event == FL_ENTER;
            redraw();
        }
        return Fl_Button::handle(event);
    }
public:
    Tool(int X, int Y, int W, const char *title, Action a)
        : Fl_Button(X, Y, W, 34, title), action(a) {
        callback(::callback, action_id(a));
        labelsize(14);
        if (a == Run || a == Send) labelfont(FL_HELVETICA_BOLD);
    }
};

struct AccessBadge : Fl_Box {
    using Fl_Box::Fl_Box;
    void draw() override {
        fl_color(color());
        fl_rounded_rectf(x(), y(), w(), h(), 11);
        fl_color(labelcolor());
        fl_pie(x() + 10, y() + h()/2 - 3, 6, 6, 0, 360);
        fl_font(FL_HELVETICA_BOLD, 12);
        fl_draw(label(), x() + 23, y(), w() - 23, h(), FL_ALIGN_LEFT);
    }
};

Fl_Box *caption(int x, int y, int w, const char *text, bool trailing = false) {
    auto *label = new Fl_Box(x, y, w, heading_height, text);
    label->align((trailing ? FL_ALIGN_RIGHT : FL_ALIGN_LEFT) | FL_ALIGN_INSIDE | FL_ALIGN_CLIP);
    label->labelfont(trailing ? FL_HELVETICA : FL_HELVETICA_BOLD);
    label->labelsize(trailing ? 13 : 14);
    label->labelcolor(trailing ? secondary : ink);
    return label;
}

Fl_Group *heading(int x, int y, int width, const char *title) {
    auto *head = new Fl_Group(x, y, width, heading_height);
    head->box(FL_FLAT_BOX);
    head->color(section);
    caption(x + 16, y, 104, title);
    return head;
}

void prepare_text(Fl_Text_Display *widget, Fl_Text_Buffer *buffer) {
    widget->box(FL_FLAT_BOX);
    widget->color(FL_WHITE);
    widget->textcolor(ink);
    widget->cursor_color(accent);
    widget->selection_color(selection);
    widget->textfont(FL_COURIER);
    widget->textsize(15);
    widget->buffer(buffer);
}
enum EditAction { Undo, Redo, Cut, Copy, Paste, SelectAll };
#include "structure_canvas.hpp"
#include "folded_source.hpp"
#include "notation_bar.hpp"
void edit_action(Fl_Widget *, void *data) {
    auto action = static_cast<EditAction>(reinterpret_cast<intptr_t>(data));
    Fl_Widget *focus = Fl::focus();
    if (focus == view->transcript || focus == view->review) {
        auto &buffer = focus == view->review ? view->report : view->output;
        if (action == SelectAll) buffer.select(0, buffer.length());
        else if (action == Copy) {
            auto selected = take_text(buffer.selection_text());
            if (!selected.empty()) Fl::copy(selected.data(), static_cast<int>(selected.size()), 1);
        }
        return;
    }
    if (view->canvas->visible() && focus != view->entry) {
        view->canvas->clipboard(action);
        return;
    }
    if (view->excerpt->visible() && focus != view->entry) {
        excerpt_action(action);
        return;
    }
    auto *editor = focus == view->entry ? view->entry : view->definitions;
    if (!editor->active()) return;
    switch (action) {
        case Undo: Fl_Text_Editor::kf_undo(0, editor); break;
        case Redo: Fl_Text_Editor::kf_redo(0, editor); break;
        case Cut: Fl_Text_Editor::kf_cut(0, editor); break;
        case Copy: Fl_Text_Editor::kf_copy(0, editor); break;
        case Paste: Fl_Text_Editor::kf_paste(0, editor); break;
        case SelectAll: Fl_Text_Editor::kf_select_all(0, editor); break;
    }
}

void make_menu(int w, int h) {
    auto *menu = new Fl_Sys_Menu_Bar(0, 0, w, h);
    auto add = [&](const char *name, int key, Action action) {
        menu->add(name, key, callback, action_id(action));
    };
    add("File/New", FL_COMMAND + 'n', New);
    add("File/Open…", FL_COMMAND + 'o', Open);
    add("File/Save", FL_COMMAND + 's', Save);
    add("File/Save As…", FL_COMMAND + FL_SHIFT + 's', SaveAs);
    add("File/Close", FL_COMMAND + 'w', Close);
    auto edit = [&](const char *name, int key, EditAction action) {
        menu->add(name, key, edit_action, reinterpret_cast<void *>(static_cast<intptr_t>(action)));
    };
    edit("Edit/Undo", FL_COMMAND + 'z', Undo);
    edit("Edit/Redo", FL_COMMAND + FL_SHIFT + 'z', Redo);
    edit("Edit/Cut", FL_COMMAND + 'x', Cut);
    edit("Edit/Copy", FL_COMMAND + 'c', Copy);
    edit("Edit/Paste", FL_COMMAND + 'v', Paste);
    edit("Edit/Select All", FL_COMMAND + 'a', SelectAll);
    auto gesture = [&](const char *title, int key, Gesture op) {
        menu->add(title, key, [](Fl_Widget *, void *data) {
            view->canvas->gesture(static_cast<Gesture>(reinterpret_cast<intptr_t>(data)));
        }, reinterpret_cast<void *>(static_cast<intptr_t>(op)));
    };
    gesture("Edit/Select enclosing form", FL_ALT + FL_Up, Gesture::Parent);
    gesture("Edit/Fold or unfold form", FL_COMMAND + FL_SHIFT + '.', Gesture::Fold);
    gesture("Edit/Mark or unmark", FL_COMMAND + FL_SHIFT + 'm', Gesture::Mark);
    gesture("Edit/Focus or leave focus", FL_COMMAND + FL_SHIFT + 'f', Gesture::Focus);
    gesture("Edit/Show all", FL_COMMAND + FL_SHIFT + 'u', Gesture::Expand);
    gesture("Edit/Clear marks", 0, Gesture::Clear);
    gesture("Edit/Duplicate piece", duplicate_modifiers() + 'd', Gesture::Duplicate);
    gesture("Edit/Add expression…", 0, Gesture::Insert);
    for (auto &item : notations)
        add((std::string("View/") + item.title).c_str(), 0, item.action);
    for (auto &item : inspections) {
        if (item.action == Definition || item.action == Explain) continue;
        add((std::string("View/") + item.title).c_str(), 0, item.action);
    }
    add("View/Hide inspector", FL_COMMAND + FL_SHIFT + 'i', HideReview);
    add("Navigate/Go to definition", FL_F + 12, Definition);
    add("Navigate/Explain symbol", FL_SHIFT + FL_F + 1, Explain);
    add("Navigate/Back", FL_COMMAND + '[', Back);
    add("Run/Check", FL_COMMAND + FL_SHIFT + 'k', Check);
    add("Run/Run", FL_COMMAND + 'r', Run);
    add("Run/Run with Full Access…", 0, FullAccess);
    add("Run/Stop", 0, Stop);
    add("Run/Send End of Input", FL_CTRL + 'd', Eof);
}

void enable(Fl_Widget *widget, bool active) {
    if (active) widget->activate();
    else widget->deactivate();
}
void replace_text(Fl_Text_Buffer &buffer, const char *text) {
    // Opening a file or resetting the input starts a new undo history.
    buffer.canUndo(0);
    buffer.text(text);
    buffer.canUndo(1);
}
} // namespace

extern "C" {
void ed_set_mode(int mode) {
    auto *badge = view->mode;
    switch (mode) {
        case 1:
            badge->color(fl_rgb_color(208, 240, 231));
            badge->labelcolor(accent);
            badge->label("Restricted");
            break;
        case 2:
            badge->color(fl_rgb_color(255, 226, 189));
            badge->labelcolor(fl_rgb_color(131, 55, 2));
            badge->label("Full access");
            break;
        case 3:
            badge->color(fl_rgb_color(216, 231, 253));
            badge->labelcolor(fl_rgb_color(33, 76, 154));
            badge->label("Checking");
            break;
        default:
            badge->color(fl_rgb_color(221, 230, 238));
            badge->labelcolor(secondary);
            badge->label("Restricted");
            break;
    }
    badge->redraw();
}

static void build_window(const char *keywords, const char *types) {
    Fl::scheme("gleam");
#ifdef __APPLE__
    Fl::set_font(FL_COURIER, "Menlo");
    Fl::set_font(FL_COURIER_ITALIC, "Menlo Italic");
    constexpr int menu_height = 0;
#else
    constexpr int menu_height = 26;
#endif
    int sx, sy, sw, sh;
    Fl::screen_work_area(sx, sy, sw, sh);
    const int width = std::clamp(sw - 80, 800, 1240), height = std::clamp(sh - 72, 550, 860);
    const int split = height * 2 / 3;
    const int top = menu_height + 58;
    view = std::make_unique<View>();
    auto &v = *view;
    v.keywords = vocabulary(keywords);
    v.types = vocabulary(types);
    v.window = std::make_unique<Fl_Double_Window>(width, height, "risp");
    v.window->size_range(600, 420);
    v.window->callback(callback, action_id(Close));
    make_menu(width, menu_height);

    auto *toolbar = new Fl_Group(0, menu_height, width, 58);
    toolbar->box(FL_FLAT_BOX);
    toolbar->color(chrome);
    auto *brand = new Fl_Box(16, menu_height, 55, 58, "risp");
    brand->align(FL_ALIGN_LEFT | FL_ALIGN_INSIDE);
    brand->labelfont(FL_HELVETICA_BOLD);
    brand->labelsize(22);
    brand->labelcolor(accent);
    auto *rule = new Fl_Box(FL_FLAT_BOX, 78, menu_height + 17, 1, 24, nullptr);
    rule->color(divider);
    const int row = menu_height + 12;
    new Tool(90, row, 72, "Open…", Open);
    new Tool(166, row, 60, "Save", Save);
    toolbar->resizable(new Fl_Box(226, row, width - 530, 34));
    auto *check = new Tool(width - 288, row, 96, "Check", Check);
    check->tooltip("Review the current text without running it");
    auto *run = new Tool(width - 184, row, 82, "Run", Run);
    run->tooltip("Restricted Run (F5) · 5 CPU seconds · 256 MiB");
    run->shortcut(FL_F + 5);
    v.stop = new Tool(width - 94, row, 78, "Stop", Stop);
    toolbar->end();

    auto *tile = new Fl_Tile(0, top, width, height - top);
    auto *upper = v.workspace = new Workspace(0, top, width, split - top);
    upper->box(FL_FLAT_BOX);
    upper->color(divider);
    auto *code = upper->code = new Fl_Group(0, top, width, split - top);
    code->box(FL_FLAT_BOX);
    code->color(FL_WHITE);
    v.source_bar = new DefinitionsBar(0, top, width, heading_height);
    v.source_bar->tooltip("Parent selects the enclosing parentheses. Fold collapses the selected form.");
    v.notation_bar = new NotationBar(0, top + heading_height, width, 44);
    const int body_top = top + heading_height + 10;
    const int surface = top + heading_height + 44;
    auto text_editor = [&](Fl_Text_Buffer &buffer, Fl_Text_Buffer &styles) {
        auto *editor = new SourceEditor(0, surface, width, split - surface);
        prepare_text(editor, &buffer);
        editor->textsize(16);
        buffer.tab_distance(2);
        editor->linenumber_width(54);
        editor->linenumber_font(FL_COURIER);
        editor->linenumber_size(12);
        editor->linenumber_fgcolor(secondary);
        editor->linenumber_bgcolor(FL_WHITE);
        editor->wrap_mode(Fl_Text_Display::WRAP_AT_BOUNDS, 0);
        editor->highlight_data(&styles, palette, int(std::size(palette)), 0, nullptr, nullptr);
        return editor;
    };
    v.definitions = text_editor(v.source, v.styles);
    v.excerpt = text_editor(v.condensed, v.condensed_styles);
    v.excerpt->hide();
    v.condensed.canUndo(0);
    v.condensed.add_modify_callback(visible_edit, nullptr);
    v.source.add_modify_callback(source_changed, nullptr);
    v.canvas = new StructureCanvas(0, surface, width, split - surface);
    v.canvas->hide();
    code->resizable(v.definitions);
    code->end();

    const int side = 400, edge = width - side;
    auto *review = upper->review = new Fl_Group(edge, top, side, split - top);
    review->box(FL_FLAT_BOX);
    review->color(chrome);
    auto *review_bar = new Fl_Group(edge, top, side, heading_height);
    review_bar->box(FL_FLAT_BOX);
    review_bar->color(section);
    auto *back = new Tool(edge + 6, top + 2, 34, "Back", Back);
    back->tooltip("Return to the previous symbol");
    auto *picker = v.inspector = new Fl_Menu_Button(edge + 44, top + 4, side - 94, 30);
    picker->box(FL_FLAT_BOX);
    picker->color(section);
    picker->labelcolor(ink);
    picker->labelfont(FL_HELVETICA_BOLD);
    picker->labelsize(14);
    picker->textsize(14);
    picker->tooltip("Inspect effects, dependencies, staged code or symbols");
    for (auto &item : inspections) {
        int flags = (item.action == Stages) ? FL_MENU_DIVIDER : 0;
        picker->add(item.title, 0, callback, action_id(item.action), flags);
    }
    review_bar->resizable(picker);
    auto *dismiss = new Tool(width - 42, top + 2, 34, "Close review", HideReview);
    dismiss->tooltip("Close review");
    review_bar->end();
    v.review = new Fl_Text_Display(edge + 12, body_top, side - 20, split - body_top - 8);
    prepare_text(v.review, &v.report);
    v.review->color(chrome);
    v.review->textsize(14);

    v.report.canUndo(0);
    review->resizable(v.review);
    review->end();
    review->hide();
    upper->end();

    auto *lower = new Fl_Group(0, split, width, height - split);
    lower->box(FL_FLAT_BOX);
    lower->color(FL_WHITE);
    auto *session_bar = heading(0, split, width, "Interactions");
    v.mode = new AccessBadge(120, split + 7, 106, 24, "Restricted");
    ed_set_mode(0);
    v.status = caption(240, split, width - 256, "", true);
    session_bar->resizable(v.status);
    session_bar->end();
    constexpr int input_height = 62;
    const int input_top = height - input_height;
    const int output_top = split + heading_height + 9;
    v.transcript = new Fl_Text_Display(14, output_top, width - 22, input_top - output_top - 6);
    prepare_text(v.transcript, &v.output);
    v.transcript->wrap_mode(Fl_Text_Display::WRAP_AT_BOUNDS, 0);
    v.output.canUndo(0);
    auto *command = new Fl_Group(0, input_top, width, input_height);
    command->box(FL_FLAT_BOX);
    command->color(chrome);
    auto *prompt = new Fl_Box(4, input_top, 34, input_height, "›");
    prompt->labelcolor(accent);
    prompt->labelsize(25);
    v.entry = new Fl_Text_Editor(38, input_top + 10, width - 148, input_height - 20);
    prepare_text(v.entry, &v.input);
    v.entry->wrap_mode(Fl_Text_Display::WRAP_AT_BOUNDS, 0);
    for (int key : {FL_Enter, FL_KP_Enter}) {
        v.entry->add_key_binding(key, 0, [](int, Fl_Text_Editor *) { enqueue(Send); return 1; });
        v.entry->add_key_binding(key, FL_SHIFT, Fl_Text_Editor::kf_enter);
    }
    v.entry->add_key_binding('d', FL_CTRL, [](int, Fl_Text_Editor *) { enqueue(Eof); return 1; });
    v.send = new Tool(width - 96, input_top + 14, 80, "Send", Send);
    command->resizable(v.entry);
    command->end();
    lower->resizable(v.transcript);
    lower->end();
    tile->size_range(upper, 600, 178);
    tile->size_range(lower, 600, 165);
    tile->end();
    v.window->resizable(tile);
    v.window->end();
#ifdef __APPLE__
    previous_dispatch = Fl::event_dispatch();
    Fl::event_dispatch(dispatch_pointer);
#endif
}

void ed_init(const char *keywords, const char *types) {
    build_window(keywords, types);
    view->window->show();
    view->definitions->take_focus();
}

int ed_poll() {
    Fl::wait(view->actions.empty() ? 0.03 : 0.0);
    auto *focus = Fl::focus();
    bool outside = focus && !view->canvas->contains(focus);
    if (view->canvas->editing() && (!view->actions.empty() || outside)) {
        view->canvas->finish(true);
        if (outside && focus->active_r() && focus->visible_r()) focus->take_focus();
        // A click on Run/Save commits the field and enqueues Changed. Process
        // that edit first so the new session immediately matches the draft.
        auto &actions = view->actions;
        if (actions.size() > 1 && actions.back() == Changed) {
            actions.pop_back();
            actions.push_front(Changed);
        }
    }
    sync_text();
    if (view->pending_projection) refresh_text();
    update_position();
    if (view->actions.empty()) return NoAction;
    int action = view->actions.front();
    view->actions.pop_front();
    return action;
}

const char *ed_get_source() {
    view->source_copy = take_text(view->source.text());
    return view->source_copy.c_str();
}
const char *ed_get_input() {
    view->input_copy = take_text(view->input.text());
    return view->input_copy.c_str();
}
void ed_set_source(const char *text) {
    view->replacing = true;
    replace_text(view->source, text);
    view->replacing = false;
    view->definitions->insert_position(0);
    view->definitions->show_insert_position();
    view->canvas->reveal_selection();
}
void ed_set_input(const char *text) {
    replace_text(view->input, text);
    view->entry->insert_position(view->input.length());
}
int ed_cursor() { return view->definitions->insert_position(); }
void ed_select(int start, int end) {
    auto &v = *view;
    if (start < 0 || start > end || end > v.source.length()) return;
    v.source.select(start, end);
    v.definitions->insert_position(start);
    v.canvas->reveal_selection();
    if (v.canvas->visible()) v.canvas->take_focus();
    else v.text_view()->take_focus();
}
void ed_set_notation(const char *name) {
    for (const auto &item : notations) {
        if (std::string_view(name) == item.id) {
            view->canvas->notation(item.action);
            return;
        }
    }
}
void ed_set_review_mode(const char *mode) {
    for (auto &item : inspections) {
        if (std::string_view(mode) != item.id) continue;
        view->inspector->label(item.title);
        bool wrap = item.action == Check || item.action == Modules ||
                    item.action == Definition || item.action == Explain;
        view->review->wrap_mode(wrap ? Fl_Text_Display::WRAP_AT_BOUNDS :
                                        Fl_Text_Display::WRAP_NONE, 0);
        break;
    }
}
void ed_set_review(const char *text) {
    auto &v = *view;
    v.report.text(text);
    if (*text) {
        v.workspace->review->show();
        v.workspace->layout();
        v.review->insert_position(0);
        v.review->scroll(1, 0);
    } else if (v.workspace->review->visible()) {
        if (v.workspace->review->contains(Fl::focus())) {
            if (v.canvas->visible()) v.canvas->take_focus();
            else v.text_view()->take_focus();
        }
        v.workspace->review->hide();
        v.workspace->layout();
    }
}
void ed_clear_output() { view->output.text(""); }
void ed_append_output(const char *text) {
    view->output.append(text);
    int size = view->output.length();
    if (size > 256 * 1024) {
        int cut = size - 192 * 1024;
        while ((static_cast<unsigned char>(view->output.byte_at(cut)) & 0xc0) == 0x80) ++cut;
        view->output.remove(0, cut);
    }
    view->transcript->insert_position(view->output.length());
    view->transcript->show_insert_position();
}
void ed_set_title(const char *text) { view->window->copy_label(text); }
void ed_set_status(const char *text) { view->status->copy_label(text); }
void ed_set_controls(int running, int input_open) {
    enable(view->stop, running);
    enable(view->send, running && input_open);
    enable(view->entry, running && input_open);
}
void ed_focus_input() { view->entry->take_focus(); }
void ed_finish() {
#ifdef __APPLE__
    Fl::event_dispatch(previous_dispatch);
#endif
    view->source.remove_modify_callback(source_changed, nullptr);
    view->condensed.remove_modify_callback(visible_edit, nullptr);
    view->window.reset();
    view.reset();
}

const char *ed_choose_file(int save, const char *suggested) {
    Fl_Native_File_Chooser dialog(save ? Fl_Native_File_Chooser::BROWSE_SAVE_FILE
                                       : Fl_Native_File_Chooser::BROWSE_FILE);
    dialog.title(save ? "Save risp source" : "Open risp source");
    dialog.filter("risp source\t*.risp");
    if (save) {
        dialog.options(Fl_Native_File_Chooser::SAVEAS_CONFIRM | Fl_Native_File_Chooser::NEW_FOLDER);
        if (suggested && *suggested) dialog.preset_file(suggested);
    }
    int result = dialog.show();
    if (result < 0) fl_alert("%s", dialog.errmsg());
    if (result != 0 || !dialog.filename()) return nullptr;
    view->chosen = dialog.filename();
    return view->chosen.c_str();
}
int ed_ask_save() {
    int choice = fl_choice("Save changes to this document?", "Cancel", "Save", "Discard");
    return choice == 1 ? 2 : choice == 2 ? 1 : 0;
}
int ed_confirm_access() {
    // In FLTK, button 1 is the Return key's default. fl_choice_n reports
    // Escape and window close separately. Only button 2 may grant access.
    fl_message_title("risp — Full access");
    int choice = fl_choice_n(
        "Run with full access for this session?\n\n"
        "The program, its imports and any Interactions can read\n"
        "and change files, start processes and use the network\n"
        "with your account's permissions.\n\n"
        "Continue only if you trust this code. The next ordinary\n"
        "Run starts a new restricted session.",
        nullptr, "Cancel", "Run with Full Access");
    return choice == 2;
}
void ed_error(const char *message) { fl_alert("%s", message); }
} // extern "C"
