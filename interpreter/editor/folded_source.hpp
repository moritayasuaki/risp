// Source keeps the ordinary text editor. A second FLTK buffer holds only
// its visible text when lists are folded or ranges are highlighted. It owns
// no undo history. All editing, saving and analysis use the original bytes.
void sync_text() {
    auto &v = *view;
    if (!v.excerpt->visible() || v.projecting || v.protected_edit ||
        v.projection.source_size() != v.source.length())
        return;
    int pos = v.projection.to_source(v.excerpt->insert_position());
    if (pos != v.definitions->insert_position())
        v.definitions->insert_position(pos);
    int l, r, a, b;
    bool selected = v.source.selection_position(&a, &b);
    if (v.condensed.selection_position(&l, &r)) {
        int start = v.projection.to_source(l), end = v.projection.to_source(r, true);
        if (!selected || a != start || b != end)
            v.source.select(start, end);
    } else if (selected)
        v.source.unselect();
}

void plain_text() {
    auto &v = *view;
    const bool transfer = Fl::focus() == v.excerpt;
    v.excerpt->hide();
    v.definitions->show();
    v.definitions->show_insert_position();
    if (transfer)
        v.definitions->take_focus();
    v.pending_projection = v.protected_edit = false;
}

void refresh_text() {
    auto &v = *view;
    v.pending_projection = false;
    if (v.notation != Source)
        return;
    auto &c = *v.canvas;
    const auto &tree = c.model();
    v.notation_bar->redraw();
    if ((tree.folds.empty() && tree.contextual.empty() && tree.marked.empty()) || !c.read_source()) {
        plain_text();
        return;
    }
    // Skip descendants of a collapsed form. They keep their own folds for
    // later, without competing with the outer summary for a display range.
    std::vector<SourceProjection::Range> ranges;
    std::vector<std::pair<int, int>> emphasis;
    int next = 0, marked_end = 0;
    for (int i = 0; i < int(tree.nodes.size()); ++i) {
        const auto &p = tree.nodes[i];
        if (p.start < next)
            continue;
        bool hidden = p.group() && tree.folded(p.start);
        if (hidden) {
            ranges.push_back({p.start, p.end, tree.summary(i)});
            next = p.end;
        }
        if (p.start >= marked_end && (tree.marked.count(p.start) || (hidden && tree.contains_mark(p)))) {
            emphasis.emplace_back(p.start, p.end);
            marked_end = p.end;
        }
    }
    if (ranges.empty() && emphasis.empty()) {
        plain_text();
        return;
    }
    auto &map = v.projection;
    map.build(tree.source, ranges);
    std::string raw_styles = take_text(v.styles.text()), styles;
    styles.reserve(map.text.size());
    int from = 0;
    for (auto &span : map.spans) {
        styles.append(raw_styles, from, span.start - from);
        styles.append(span.right - span.left, 'F');
        from = span.end;
    }
    styles.append(raw_styles, from);
    for (auto [a, b] : emphasis)
        std::fill(styles.begin() + map.to_display(a), styles.begin() + map.to_display(b, true), 'G');

    const bool transfer = Fl::focus() == v.definitions;
    v.projecting = true;
    v.condensed_styles.text(styles.c_str());
    if (!v.excerpt->visible() || v.protected_edit || v.condensed.length() != int(map.text.size()) ||
        take_text(v.condensed.text()) != map.text)
        v.condensed.text(map.text.c_str());
    v.projecting = v.protected_edit = false;
    int a, b;
    if (v.source.selection_position(&a, &b))
        v.condensed.select(map.to_display(a), map.to_display(b, true));
    else
        v.condensed.unselect();
    v.excerpt->insert_position(map.to_display(v.definitions->insert_position()));
    v.definitions->hide();
    v.excerpt->show();
    v.excerpt->show_insert_position();
    v.excerpt->redraw();
    if (transfer)
        v.excerpt->take_focus();
}

// FLTK calls this synchronously, including both halves of replace-selection.
// Do not rewrite its display buffer until the event has finished.
void visible_edit(int left, int added, int removed, int, const char *old, void *) {
    auto &v = *view;
    if (v.projecting || v.replacing || !v.excerpt->visible() || (!added && !removed))
        return;
    v.condensed_styles.replace(left, left + removed, std::string(added, 'A').c_str());
    if (v.protected_edit)
        return;
    auto &map = v.projection;
    int start = map.to_source(left);
    auto inserted = take_text(v.condensed.text_range(left, left + added));
    if (map.source_size() != v.source.length() || left + removed > int(map.text.size()) ||
        (removed && (!old || map.text.compare(left, removed, old, removed) != 0)) ||
        int(inserted.size()) != added || !map.splice(left, left + removed, inserted)) {
        v.protected_edit = v.pending_projection = true;
        v.notice = "Open the folded expression to edit it";
        v.source_bar->redraw();
        return;
    }
    v.source.replace(start, start + removed, inserted.c_str());
}

void excerpt_action(EditAction op) {
    auto &v = *view;
    sync_text();
    if (op == Undo || op == Redo) {
        int pos = 0;
        if (op == Undo ? v.source.undo(&pos) : v.source.redo(&pos)) {
            v.source.unselect();
            v.definitions->insert_position(std::clamp(pos, 0, v.source.length()));
            v.canvas->reveal_selection();
        }
    } else if (op == SelectAll)
        Fl_Text_Editor::kf_select_all(0, v.excerpt);
    else if (op == Paste)
        Fl::paste(*v.excerpt, 1);
    else {
        auto selected = take_text(v.source.selection_text());
        if (selected.empty())
            return;
        Fl::copy(selected.data(), int(selected.size()), 1);
        if (op == Cut)
            v.condensed.remove_selection();
    }
}
