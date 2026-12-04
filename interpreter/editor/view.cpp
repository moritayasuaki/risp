// FLTK widgets for risp edit. The controller owns files, sessions and editor state.
#include <FL/Fl.H>
#include <FL/Fl_Box.H>
#include <FL/Fl_Button.H>
#include <FL/Fl_Double_Window.H>
#include <FL/Fl_Group.H>
#include <FL/Fl_Native_File_Chooser.H>
#include <FL/Fl_Sys_Menu_Bar.H>
#include <FL/Fl_Text_Buffer.H>
#include <FL/Fl_Text_Display.H>
#include <FL/Fl_Text_Editor.H>
#include <FL/Fl_Tile.H>
#include <FL/fl_ask.H>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <memory>
#include <set>
#include <sstream>
#include <string>
#include <string_view>

namespace {
enum Action { NoAction, New, Open, Save, SaveAs, Run, Stop, Send, Eof, Close, Changed };
const Fl_Color ink = fl_rgb_color(32, 48, 56);
const Fl_Color secondary = fl_rgb_color(72, 92, 96);
const Fl_Color accent = fl_rgb_color(7, 107, 98);
const Fl_Color chrome = fl_rgb_color(239, 244, 243);
const Fl_Color section = fl_rgb_color(230, 237, 236);
const Fl_Color selection = fl_rgb_color(174, 221, 215);

using Vocabulary = std::set<std::string, std::less<>>;

struct View {
    Fl_Text_Buffer source, styles, output, input;
    std::unique_ptr<Fl_Double_Window> window;
    Fl_Text_Editor *definitions, *entry;
    Fl_Text_Display *transcript;
    Fl_Box *status;
    Fl_Button *stop, *send;
    std::deque<int> actions;
    Vocabulary keywords, types;
    std::string source_copy, input_copy, chosen;
    bool replacing = false;
};
std::unique_ptr<View> view;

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
    {ink, FL_COURIER, 15, 0, 0}, {fl_rgb_color(110, 57, 130), FL_COURIER, 15, 0, 0},
    {fl_rgb_color(48, 82, 150), FL_COURIER, 15, 0, 0}, {accent, FL_COURIER, 15, 0, 0},
    {fl_rgb_color(95, 113, 99), FL_COURIER_ITALIC, 15, 0, 0}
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

void source_changed(int pos, int added, int removed, int, const char *, void *) {
    if (!added && !removed) return;
    auto &v = *view;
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
    if (!v.replacing) enqueue(Changed);
}

Fl_Button *button(int x, int y, int w, const char *label, Action action) {
    auto *b = new Fl_Button(x, y, w, 31, label);
    b->box(FL_THIN_UP_BOX);
    b->color(FL_WHITE);
    b->labelcolor(ink);
    b->labelsize(14);
    b->callback(callback, action_id(action));
    return b;
}

void heading(int y, int width, const char *text) {
    auto *background = new Fl_Box(0, y, width, 29);
    background->box(FL_FLAT_BOX);
    background->color(section);
    auto *label = new Fl_Box(14, y, width - 28, 29, text);
    label->align(FL_ALIGN_LEFT | FL_ALIGN_INSIDE);
    label->labelfont(FL_HELVETICA_BOLD);
    label->labelsize(13);
    label->labelcolor(ink);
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
void edit_action(Fl_Widget *, void *data) {
    auto action = static_cast<EditAction>(reinterpret_cast<intptr_t>(data));
    Fl_Widget *focus = Fl::focus();
    if (focus == view->transcript) {
        if (action == SelectAll) view->output.select(0, view->output.length());
        else if (action == Copy) {
            auto selected = take_text(view->output.selection_text());
            if (!selected.empty()) Fl::copy(selected.data(), static_cast<int>(selected.size()), 1);
        }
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
    add("Run/Run", FL_COMMAND + 'r', Run);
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
void ed_init(const char *keywords, const char *types) {
    Fl::scheme("gleam");
#ifdef __APPLE__
    Fl::set_font(FL_COURIER, "Menlo");
    Fl::set_font(FL_COURIER_ITALIC, "Menlo Italic");
    constexpr int menu_height = 0;
#else
    constexpr int menu_height = 26;
#endif
    constexpr int width = 880, height = 670, split = 390;
    const int top = menu_height + 52;
    view = std::make_unique<View>();
    auto &v = *view;
    v.keywords = vocabulary(keywords);
    v.types = vocabulary(types);
    v.window = std::make_unique<Fl_Double_Window>(width, height, "Risp");
    v.window->size_range(520, 400);
    v.window->callback(callback, action_id(Close));
    make_menu(width, menu_height);

    auto *toolbar = new Fl_Group(0, menu_height, width, 52);
    toolbar->box(FL_FLAT_BOX);
    toolbar->color(chrome);
    auto *run = button(12, menu_height + 10, 68, "Run", Run);
    run->color(accent);
    run->labelcolor(FL_WHITE);
    run->labelfont(FL_HELVETICA_BOLD);
    run->shortcut(FL_F + 5);
    v.stop = button(87, menu_height + 10, 62, "Stop", Stop);
    button(167, menu_height + 10, 72, "Open…", Open);
    button(246, menu_height + 10, 62, "Save", Save);
    v.status = new Fl_Box(325, menu_height, width - 342, 52);
    v.status->align(FL_ALIGN_RIGHT | FL_ALIGN_INSIDE | FL_ALIGN_CLIP);
    v.status->labelsize(13);
    v.status->labelcolor(secondary);
    toolbar->resizable(v.status);
    toolbar->end();

    auto *tile = new Fl_Tile(0, top, width, height - top);
    auto *upper = new Fl_Group(0, top, width, split - top);
    heading(top, width, "Definitions");
    v.definitions = new Fl_Text_Editor(0, top + 29, width, split - top - 29);
    prepare_text(v.definitions, &v.source);
    v.source.tab_distance(2);
    v.definitions->linenumber_width(48);
    v.definitions->linenumber_size(12);
    v.definitions->linenumber_fgcolor(secondary);
    v.definitions->linenumber_bgcolor(chrome);
    v.definitions->wrap_mode(Fl_Text_Display::WRAP_AT_BOUNDS, 0);
    v.definitions->highlight_data(&v.styles, palette, 5, 0, nullptr, nullptr);
    v.source.add_modify_callback(source_changed, nullptr);
    upper->resizable(v.definitions);
    upper->end();

    auto *lower = new Fl_Group(0, split, width, height - split);
    heading(split, width, "Interactions");
    constexpr int input_height = 56;
    const int input_top = height - input_height;
    v.transcript = new Fl_Text_Display(0, split + 29, width, input_top - split - 29);
    prepare_text(v.transcript, &v.output);
    v.output.canUndo(0);
    auto *command = new Fl_Group(0, input_top, width, input_height);
    command->box(FL_FLAT_BOX);
    command->color(chrome);
    auto *prompt = new Fl_Box(0, input_top, 31, input_height, "›");
    prompt->labelcolor(accent);
    prompt->labelsize(23);
    v.entry = new Fl_Text_Editor(31, input_top + 5, width - 115, input_height - 10);
    prepare_text(v.entry, &v.input);
    v.entry->wrap_mode(Fl_Text_Display::WRAP_AT_BOUNDS, 0);
    for (int key : {FL_Enter, FL_KP_Enter}) {
        v.entry->add_key_binding(key, 0, [](int, Fl_Text_Editor *) { enqueue(Send); return 1; });
        v.entry->add_key_binding(key, FL_SHIFT, Fl_Text_Editor::kf_enter);
    }
    v.entry->add_key_binding('d', FL_CTRL, [](int, Fl_Text_Editor *) { enqueue(Eof); return 1; });
    v.send = button(width - 74, input_top + 12, 62, "Send", Send);
    command->resizable(v.entry);
    command->end();
    lower->resizable(v.transcript);
    lower->end();
    tile->size_range(upper, 250, 100);
    tile->size_range(lower, 250, 140);
    tile->end();
    v.window->resizable(tile);
    v.window->end();
    v.window->show();
    v.definitions->take_focus();
}

int ed_poll() {
    Fl::wait(view->actions.empty() ? 0.03 : 0.0);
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
}
void ed_set_input(const char *text) {
    replace_text(view->input, text);
    view->entry->insert_position(view->input.length());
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
    view->source.remove_modify_callback(source_changed, nullptr);
    view.reset();
}

const char *ed_choose_file(int save, const char *suggested) {
    Fl_Native_File_Chooser dialog(save ? Fl_Native_File_Chooser::BROWSE_SAVE_FILE
                                       : Fl_Native_File_Chooser::BROWSE_FILE);
    dialog.title(save ? "Save Risp source" : "Open Risp source");
    dialog.filter("Risp source\t*.risp");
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
void ed_error(const char *message) { fl_alert("%s", message); }
} // extern "C"
