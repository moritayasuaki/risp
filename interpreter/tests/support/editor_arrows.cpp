// Exercise the real window hierarchy, including FLTK text layout, without
// showing a window or sending events to the desktop.
#include <FL/Fl_Image_Surface.H>
#include <cassert>
#include "editor_fixtures.hpp"
#include "../../editor/view.cpp"

static void click(int x, int y) {
    Fl::e_x = x;
    Fl::e_y = y;
    Fl::e_keysym = FL_Button + FL_LEFT_MOUSE;
    Fl::e_state = FL_BUTTON1;
    Fl::e_clicks = 0;
    Fl::e_is_click = 1;
    Fl::handle(FL_PUSH, view->window.get());
    Fl::e_state = 0;
    Fl::handle(FL_RELEASE, view->window.get());
    sync_text();
    if (view->pending_projection)
        refresh_text();
}

// Locate each target in the currently displayed buffer. The same line
// moves when the preceding multi-line definition is folded or reopened.
static void source_click(std::string_view token, int column = 45) {
    auto *editor = view->text_view();
    auto text = take_text(editor->buffer()->text());
    auto pos = text.find(token);
    assert(pos != std::string::npos);
    int x, y;
    assert(editor->position_to_xy(int(pos), &x, &y));
    click(column < 0 ? x + 2 : editor->x() + column, y + editor->textsize() / 2);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    std::string draft = argv[1];
    fixtures.emplace(draft, argv[2]);
    build_window("def", "U32 Unit");
    auto &v = *view;
    Fl_Image_Surface image(v.window->w(), v.window->h());
    Fl_Surface_Device::push_current(&image);
    ed_set_source(draft.c_str());
    ed_set_review("Effects");
    const auto &tree = v.canvas->model();
    auto check = [&](std::set<int> expected) {
        image.draw(v.workspace);
        assert(tree.folds == expected);
        assert(ed_get_source() == draft);
        assert(v.actions.empty());
        if (v.notation == Source)
            assert(v.excerpt->visible() == !expected.empty());
    };
    int second = int(draft.find("(def main"));
    int inner = int(draft.find("(add x x)"));
    check({});
    source_click("(def twice", 30); // line number
    check({});
    source_click("\n(def main"); // blank line
    check({});
    source_click("(add x x)");
    check({inner});
    source_click("(def twice");
    check({0, inner});
    source_click("(def main");
    check({0, inner, second});
    source_click("(def main …)");
    check({0, inner});
    source_click("(def twice …)");
    check({inner});
    source_click("(add …)");
    check({});
    source_click("(def twice");
    check({0});
    source_click("twice …", -1); // a summary opens directly in the text
    check({});

    for (auto mode : {"blocks", "indent", "math", "category"}) {
        ed_set_notation(mode);
        check({});
        auto arrow = [&]() {
            const auto &p = tree.nodes.at(tree.opening_at(0));
            auto d = p.disclosure;
            click(v.canvas->x() + p.x + d.x + d.w / 2, v.canvas->y() + p.y + d.y + d.h / 2);
        };
        arrow();
        check({0});
        ed_set_notation("source");
        check({0});
        ed_set_notation(mode);
        check({0});
        arrow();
        check({});
        ed_set_notation("source");
        check({});
    }
    Fl_Surface_Device::pop_current();
    ed_finish();
}
