#include <map>
#include <sstream>
#include <string>

// The Rust test sends each original source buffer and its real reader spans.
static std::map<std::string, std::string> fixtures;
extern "C" int ed_structure(const char *source, void *context, void (*add)(void *, int, int, int, int)) {
    auto item = fixtures.find(source);
    if (item == fixtures.end())
        return 0;
    std::istringstream spans(item->second);
    int a, b, parent, kind;
    while (spans >> a >> b >> parent >> kind)
        add(context, a, b, parent, kind);
    return 1;
}
