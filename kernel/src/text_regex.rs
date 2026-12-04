//! Ordered Thompson NFA for regular expressions on Unicode scalar values.
use std::collections::HashMap;
use std::iter::Peekable;
use std::rc::Rc;
use std::str::Chars;

type Decoded<T> = (bool, (T, String));
const MAX_STATES: usize = 8192;

#[derive(Clone)]
enum Set {
    Range(char, char),
    Digits,
    Space,
    Word,
}
impl Set {
    fn accepts(&self, c: char) -> bool {
        match self {
            Self::Range(a, b) => *a <= c && c <= *b,
            Self::Digits => c.is_ascii_digit(),
            Self::Space => matches!(c, ' ' | '\t'..='\r'),
            Self::Word => c.is_ascii_alphanumeric() || c == '_',
        }
    }
}

#[derive(Clone)]
enum Atom {
    Char(char),
    Any,
    Class(Rc<[(Set, bool)]>, bool),
}
impl Atom {
    fn accepts(&self, c: char) -> bool {
        match self {
            Self::Char(ch) => *ch == c,
            Self::Any => c != '\n',
            Self::Class(items, negate) => {
                items.iter().any(|(set, inv)| set.accepts(c) != *inv) != *negate
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Anchor {
    Start,
    End,
    Boundary(bool),
}

enum Expr {
    Char(Atom),
    Check(Anchor),
    Concat(Vec<Expr>),
    Alt(Vec<Expr>),
    Capture(usize, Box<Expr>),
    Repeat(Box<Expr>, usize, Option<usize>, bool),
}

impl Expr {
    fn can_match_empty(&self) -> bool {
        match self {
            Self::Char(_) => false,
            Self::Check(_) => true,
            Self::Concat(xs) => xs.iter().all(Self::can_match_empty),
            Self::Alt(xs) => xs.iter().any(Self::can_match_empty),
            Self::Capture(_, x) => x.can_match_empty(),
            Self::Repeat(x, lo, _, _) => *lo == 0 || x.can_match_empty(),
        }
    }
}

struct Parser<'a> {
    input: Peekable<Chars<'a>>,
    groups: usize,
}

impl Parser<'_> {
    fn alternatives(&mut self, depth: usize) -> Result<Expr, String> {
        if depth > 64 {
            return Err("regex nesting exceeds 64 groups".into());
        }
        let mut alts = Vec::new();
        loop {
            let mut items = Vec::new();
            while !matches!(self.input.peek(), None | Some('|' | ')')) {
                let e = self.atom(depth)?;
                items.push(self.quantify(e)?);
            }
            alts.push(Expr::Concat(items));
            if self.input.next_if_eq(&'|').is_none() {
                break;
            }
        }
        Ok(Expr::Alt(alts))
    }

    fn atom(&mut self, depth: usize) -> Result<Expr, String> {
        Ok(match self.input.next().ok_or("expected a regex atom")? {
            '(' => {
                let capture = if self.input.next_if_eq(&'?').is_some() {
                    if self.input.next_if_eq(&':').is_none() {
                        return Err("unsupported group modifier".into());
                    }
                    None
                } else {
                    self.groups += 1;
                    if self.groups > 64 {
                        return Err("regex exceeds 64 capturing groups".into());
                    }
                    Some(self.groups)
                };
                let e = self.alternatives(depth + 1)?;
                if self.input.next() != Some(')') {
                    return Err("unterminated regex group".into());
                }
                match capture {
                    Some(i) => Expr::Capture(i, Box::new(e)),
                    None => e,
                }
            }
            '[' => Expr::Char(self.class()?),
            '\\' if matches!(self.input.peek(), Some('b' | 'B')) => {
                Expr::Check(Anchor::Boundary(self.input.next() == Some('b')))
            }
            '\\' => {
                let (set, neg) = self.escape()?;
                Expr::Char(Atom::Class(Rc::from([(set, neg)]), false))
            }
            '.' => Expr::Char(Atom::Any),
            '^' => Expr::Check(Anchor::Start),
            '$' => Expr::Check(Anchor::End),
            '*' | '+' | '?' | '{' => return Err("regex quantifier needs a preceding atom".into()),
            c => Expr::Char(Atom::Char(c)),
        })
    }

    fn escape(&mut self) -> Result<(Set, bool), String> {
        let c = self.input.next().ok_or("trailing regex escape")?;
        let set = match c {
            'd' | 'D' => Set::Digits,
            's' | 'S' => Set::Space,
            'w' | 'W' => Set::Word,
            'n' => Set::Range('\n', '\n'),
            'r' => Set::Range('\r', '\r'),
            't' => Set::Range('\t', '\t'),
            'b' => Set::Range('\x08', '\x08'),
            c if !c.is_ascii_alphanumeric() => Set::Range(c, c),
            _ => return Err(format!("unsupported regex escape \\{c}")),
        };
        Ok((set, matches!(c, 'D' | 'S' | 'W')))
    }

    fn class_item(&mut self) -> Result<(Set, bool), String> {
        match self
            .input
            .next()
            .ok_or("unterminated regex character class")?
        {
            '\\' => self.escape(),
            c => Ok((Set::Range(c, c), false)),
        }
    }

    fn class(&mut self) -> Result<Atom, String> {
        let neg = self.input.next_if_eq(&'^').is_some();
        let mut sets = Vec::new();
        loop {
            if !sets.is_empty() && self.input.next_if_eq(&']').is_some() {
                break;
            }
            let a = self.class_item()?;
            if self.input.peek() == Some(&'-') && self.input.clone().nth(1) != Some(']') {
                self.input.next();
                let b = self.class_item()?;
                match (a, b) {
                    ((Set::Range(lo, _), false), (Set::Range(hi, _), false)) if lo <= hi => {
                        sets.push((Set::Range(lo, hi), false))
                    }
                    _ => return Err("invalid regex character range".into()),
                }
            } else {
                sets.push(a);
            }
        }
        Ok(Atom::Class(sets.into(), neg))
    }

    fn count(&mut self) -> Result<usize, String> {
        let mut value = None;
        while let Some(c) = self.input.next_if(|c| c.is_ascii_digit()) {
            let n = value.unwrap_or(0) * 10 + (c as usize - '0' as usize);
            if n > 1000 {
                return Err("regex repetition exceeds 1000".into());
            }
            value = Some(n);
        }
        value.ok_or_else(|| "expected a repetition count".into())
    }

    fn quantify(&mut self, atom: Expr) -> Result<Expr, String> {
        let (lo, hi) = match self.input.peek() {
            Some('*') => {
                self.input.next();
                (0, None)
            }
            Some('+') => {
                self.input.next();
                (1, None)
            }
            Some('?') => {
                self.input.next();
                (0, Some(1))
            }
            Some('{') => {
                self.input.next();
                let lo = self.count()?;
                let hi = if self.input.next_if_eq(&',').is_some() {
                    if self.input.peek() == Some(&'}') {
                        None
                    } else {
                        Some(self.count()?)
                    }
                } else {
                    Some(lo)
                };
                if self.input.next() != Some('}') || hi.is_some_and(|n| n < lo) {
                    return Err("invalid regex repetition".into());
                }
                (lo, hi)
            }
            _ => return Ok(atom),
        };
        let greedy = self.input.next_if_eq(&'?').is_none();
        Ok(Expr::Repeat(Box::new(atom), lo, hi, greedy))
    }
}

enum Inst {
    Accept,
    Consume(Atom, usize),
    Assert(Anchor, usize),
    Save(usize, usize),
    Split(usize, usize),
}

struct Regex {
    code: Vec<Inst>,
    start: usize,
    slots: usize,
    work: usize,
}

impl Regex {
    fn compile(pattern: &str) -> Result<Self, String> {
        if pattern.len() > 32768 {
            return Err("regex pattern exceeds 32768 bytes".into());
        }
        let mut parser = Parser {
            input: pattern.chars().peekable(),
            groups: 0,
        };
        let ast = parser.alternatives(0)?;
        if parser.input.next().is_some() {
            return Err("unmatched regex parenthesis".into());
        }
        let mut re = Self {
            code: vec![Inst::Accept],
            start: 0,
            slots: (parser.groups + 1) * 2,
            work: 0,
        };
        re.start = re.emit(&ast, 0)?;
        Ok(re)
    }

    fn push(&mut self, op: Inst) -> Result<usize, String> {
        if self.code.len() >= MAX_STATES {
            return Err("compiled regex exceeds 8192 states".into());
        }
        self.code.push(op);
        Ok(self.code.len() - 1)
    }

    // The first empty optional iteration ends a repeat. Its captures still
    // participate. Clone just the epsilon prefix so a consuming transition can
    // continue into the original repetition, while an empty path exits it.
    fn exit_on_empty(&mut self, start: usize, end: usize, exit: usize) -> Result<usize, String> {
        if end == exit {
            return Ok(start);
        }
        let mut copies = HashMap::from([(end, exit)]);
        let mut pending = vec![start];
        while let Some(pc) = pending.pop() {
            if copies.contains_key(&pc) {
                continue;
            }
            match self.code[pc] {
                Inst::Split(a, b) => pending.extend([a, b]),
                Inst::Save(_, next) | Inst::Assert(_, next) => pending.push(next),
                Inst::Accept | Inst::Consume(..) => continue,
            }
            copies.insert(pc, self.push(Inst::Accept)?);
        }
        let copy = |pc: usize| copies.get(&pc).copied().unwrap_or(pc);
        for (&pc, &dest) in &copies {
            if pc == end {
                continue;
            }
            self.code[dest] = match self.code[pc] {
                Inst::Split(a, b) => Inst::Split(copy(a), copy(b)),
                Inst::Save(slot, next) => Inst::Save(slot, copy(next)),
                Inst::Assert(a, next) => Inst::Assert(a, copy(next)),
                _ => unreachable!("only epsilon instructions are copied"),
            };
        }
        Ok(copy(start))
    }

    fn emit(&mut self, e: &Expr, mut next: usize) -> Result<usize, String> {
        self.work += 1;
        if self.work > MAX_STATES * 8 {
            return Err("regex expansion exceeds compiler budget".into());
        }
        match e {
            Expr::Char(a) => self.push(Inst::Consume(a.clone(), next)),
            Expr::Check(a) => self.push(Inst::Assert(*a, next)),
            Expr::Concat(xs) => {
                for x in xs.iter().rev() {
                    next = self.emit(x, next)?;
                }
                Ok(next)
            }
            Expr::Alt(xs) => {
                let mut iter = xs.iter().rev();
                let mut start = self.emit(iter.next().expect("at least one alternative"), next)?;
                for x in iter {
                    let left = self.emit(x, next)?;
                    start = self.push(Inst::Split(left, start))?;
                }
                Ok(start)
            }
            Expr::Capture(i, body) => {
                let end = self.push(Inst::Save(2 * i + 1, next))?;
                let start = self.emit(body, end)?;
                self.push(Inst::Save(2 * i, start))
            }
            Expr::Repeat(body, lo, hi, greedy) => {
                let split = |a, b| {
                    if *greedy {
                        Inst::Split(a, b)
                    } else {
                        Inst::Split(b, a)
                    }
                };
                let exit = next;
                let nullable = body.can_match_empty();
                if let Some(hi) = hi {
                    for _ in *lo..*hi {
                        let take = self.emit(body, next)?;
                        let take = if nullable {
                            self.exit_on_empty(take, next, exit)?
                        } else {
                            take
                        };
                        next = self.push(split(take, exit))?;
                    }
                } else {
                    let loop_pc = self.push(Inst::Accept)?;
                    let take = self.emit(body, loop_pc)?;
                    let take = if nullable {
                        self.exit_on_empty(take, loop_pc, exit)?
                    } else {
                        take
                    };
                    self.code[loop_pc] = split(take, exit);
                    next = loop_pc;
                }
                for _ in 0..*lo {
                    next = self.emit(body, next)?;
                }
                Ok(next)
            }
        }
    }

    // Keep one thread per instruction at a given character boundary. Earlier
    // threads win alternation and capture ties. Splits enqueue the preferred arm first.
    fn closure(&self, thread: Thread, at: &Position, seen: &mut [bool], out: &mut Vec<Thread>) {
        let mut stack = vec![thread];
        while let Some(mut t) = stack.pop() {
            if std::mem::replace(&mut seen[t.pc], true) {
                continue;
            }
            match &self.code[t.pc] {
                Inst::Split(a, b) => {
                    stack.push(Thread {
                        pc: *b,
                        spans: t.spans.clone(),
                    });
                    t.pc = *a;
                }
                Inst::Save(slot, pc) => {
                    t.spans[*slot] = Some(at.byte);
                    t.pc = *pc;
                }
                Inst::Assert(anchor, pc) => {
                    if !at.holds(*anchor) {
                        continue;
                    }
                    t.pc = *pc;
                }
                Inst::Accept | Inst::Consume(..) => {
                    out.push(t);
                    continue;
                }
            }
            stack.push(t);
        }
    }

    fn search(&self, text: &str, start: usize) -> Option<Vec<Option<usize>>> {
        let mut active = Vec::new();
        let mut next = Vec::new();
        let mut seen = vec![false; self.code.len()];
        let mut best = None;
        let mut at = Position::new(text, start);
        loop {
            if best.is_none() {
                let mut spans = vec![None; self.slots];
                spans[0] = Some(at.byte);
                self.closure(
                    Thread {
                        pc: self.start,
                        spans,
                    },
                    &at,
                    &mut seen,
                    &mut active,
                );
            }
            if let Some(index) = active
                .iter()
                .position(|t| matches!(self.code[t.pc], Inst::Accept))
            {
                let mut spans = std::mem::take(&mut active[index].spans);
                spans[1] = Some(at.byte);
                best = Some(spans);
                active.truncate(index);
            }
            if best.is_some() && active.is_empty() {
                return best;
            }
            let c = match at.right {
                Some(c) => c,
                None => return best,
            };
            at = Position::new(text, at.byte + c.len_utf8());
            seen.fill(false);
            for mut t in active.drain(..) {
                if let Inst::Consume(atom, pc) = &self.code[t.pc] {
                    if atom.accepts(c) {
                        t.pc = *pc;
                        self.closure(t, &at, &mut seen, &mut next);
                    }
                }
            }
            std::mem::swap(&mut active, &mut next);
        }
    }

    fn each(&self, text: &str, mut f: impl FnMut(&[Option<usize>], usize, usize)) {
        let mut at = 0;
        while let Some(spans) = self.search(text, at) {
            let (lo, hi) = (spans[0].unwrap(), spans[1].unwrap());
            f(&spans, lo, hi);
            if hi == lo {
                let Some(c) = text[hi..].chars().next() else {
                    break;
                };
                at = hi + c.len_utf8();
            } else {
                at = hi;
            }
        }
    }
}

struct Thread {
    pc: usize,
    spans: Vec<Option<usize>>,
}
struct Position {
    byte: usize,
    left: Option<char>,
    right: Option<char>,
}
impl Position {
    fn new(text: &str, byte: usize) -> Self {
        Self {
            byte,
            left: text[..byte].chars().next_back(),
            right: text[byte..].chars().next(),
        }
    }
    fn holds(&self, a: Anchor) -> bool {
        match a {
            Anchor::Start => self.byte == 0,
            Anchor::End => self.right.is_none(),
            Anchor::Boundary(want) => {
                let word = |v: Option<char>| v.is_some_and(|c| Set::Word.accepts(c));
                (word(self.left) != word(self.right)) == want
            }
        }
    }
}

fn apply<T: Default>(p: &str, f: impl FnOnce(Regex) -> Result<T, String>) -> Decoded<T> {
    match Regex::compile(p).and_then(f) {
        Ok(v) => (true, (v, String::new())),
        Err(e) => (false, (T::default(), e)),
    }
}
fn capture<'a>(s: &'a str, spans: &[Option<usize>], i: usize) -> &'a str {
    match (spans[2 * i], spans[2 * i + 1]) {
        (Some(a), Some(b)) => &s[a..b],
        _ => "",
    }
}

pub fn regex_test(p: String, s: String) -> Decoded<bool> {
    apply(&p, |r| Ok(r.search(&s, 0).is_some()))
}
pub fn regex_find(p: String, s: String) -> Decoded<Vec<String>> {
    apply(&p, |r| {
        Ok(r.search(&s, 0)
            .map(|spans| {
                (0..spans.len() / 2)
                    .map(|i| capture(&s, &spans, i).into())
                    .collect()
            })
            .unwrap_or_default())
    })
}
pub fn regex_find_all(p: String, s: String) -> Decoded<Vec<String>> {
    apply(&p, |r| {
        let mut xs = Vec::new();
        r.each(&s, |_, a, b| xs.push(s[a..b].into()));
        Ok(xs)
    })
}
pub fn regex_split(p: String, s: String) -> Decoded<Vec<String>> {
    apply(&p, |r| {
        let mut xs = Vec::new();
        let mut last = 0;
        r.each(&s, |_, a, b| {
            xs.push(s[last..a].into());
            last = b;
        });
        xs.push(s[last..].into());
        Ok(xs)
    })
}
pub fn regex_replace(p: String, s: String, replacement: String) -> Decoded<String> {
    apply(&p, |r| {
        let mut parts = Vec::new();
        let mut literal = String::new();
        let mut chars = replacement.chars().peekable();
        while let Some(c) = chars.next() {
            if c != '$' || chars.next_if_eq(&'$').is_some() {
                literal.push(c);
                continue;
            }
            let mut group = None;
            while let Some(d) = chars.next_if(char::is_ascii_digit) {
                let n = group.unwrap_or(0) * 10 + (d as usize - '0' as usize);
                if n >= r.slots / 2 {
                    return Err("replacement references an unknown capture".into());
                }
                group = Some(n);
            }
            parts.push((
                std::mem::take(&mut literal),
                group.ok_or("use $$ or $N in a regex replacement")?,
            ));
        }
        let mut out = String::new();
        let mut last = 0;
        r.each(&s, |spans, a, b| {
            out.push_str(&s[last..a]);
            for (prefix, i) in &parts {
                out.push_str(prefix);
                out.push_str(capture(&s, spans, *i));
            }
            out.push_str(&literal);
            last = b;
        });
        out.push_str(&s[last..]);
        Ok(out)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn success<T>(r: Decoded<T>) -> T {
        let (ok, (v, diagnostic)) = r;
        assert!(ok, "{diagnostic}");
        assert!(diagnostic.is_empty());
        v
    }

    fn groups(p: &str, s: &str) -> Vec<String> {
        success(regex_find(p.into(), s.into()))
    }

    #[test]
    fn leftmost_start_then_alternation_then_repetition_priority() {
        for (p, s, expected) in [
            ("a|ab", "xxab", "a"),
            ("ab|a", "xxab", "ab"),
            ("a|b.*", "ba", "ba"),
            ("(ab|a)b", "ab", "ab"),
            ("a{2,4}a", "aaaaaa", "aaaaa"),
            ("a{2,4}?a", "aaaaaa", "aaa"),
            ("a+?", "aaaaaa", "a"),
            ("a+?b", "aaab", "aaab"),
            ("^a+$", "aaa", "aaa"),
        ] {
            assert_eq!(groups(p, s)[0], expected, "{p} on {s}");
        }
        assert!(groups("^a$", "a\n").is_empty());
        assert!(groups(".", "\n").is_empty());
    }

    #[test]
    fn captures_belong_to_the_winning_path() {
        assert_eq!(groups("(a|(ab))b", "abb"), ["ab", "a", ""]);
        assert_eq!(groups("((ab)|a)b", "abb"), ["abb", "ab", "ab"]);
        assert_eq!(groups("(a|b)+(c)?", "ab"), ["ab", "b", ""]);
        assert_eq!(groups("(?:(a)|(b))+", "ab"), ["ab", "a", "b"]);
        assert_eq!(
            groups("((雪)(🌍)?)+", "雪🌍雪"),
            ["雪🌍雪", "雪", "雪", "🌍"]
        );
        assert!(groups("(xy)", "x").is_empty());
    }

    #[test]
    fn empty_iterations_terminate_in_priority_order_and_save_captures() {
        assert_eq!(groups("(?:|a)*", "aaa"), [""]);
        assert_eq!(groups("(b??)+", "bb"), ["", ""]);
        assert_eq!(groups("(a?)*", "aa"), ["aa", ""]);
        assert_eq!(groups("([ab]*?|){0,2}b", "aba"), ["ab", ""]);
        assert_eq!(groups("(a??){2,}", "aa"), ["", ""]);
        assert_eq!(groups("((a?)*)*b", "aab"), ["aab", "", ""]);
        assert_eq!(groups("(?:|a)*b", "aab"), ["aab"]);
        assert_eq!(groups("(?:^|a)+b", "ab"), ["ab"]);
    }

    #[test]
    fn global_empty_matches_advance_by_a_whole_scalar() {
        assert_eq!(
            success(regex_find_all("".into(), "é🌍".into())),
            ["", "", ""]
        );
        assert_eq!(
            success(regex_split("".into(), "é🌍".into())),
            ["", "é", "🌍", ""]
        );
        assert_eq!(
            success(regex_replace("".into(), "é🌍".into(), ".".into())),
            ".é.🌍."
        );
        assert_eq!(
            success(regex_find_all("a*".into(), "ab".into())),
            ["a", "", ""]
        );
        assert_eq!(
            success(regex_replace("$".into(), "é".into(), "!".into())),
            "é!"
        );
        assert_eq!(success(regex_split("x".into(), "xx".into())), ["", "", ""]);
        assert_eq!(groups(r"\b[a-z]+\b", "aébc"), ["a"]);
        assert_eq!(groups(r"\B雪\B", " 🌍雪。"), ["雪"]);
    }

    #[test]
    fn scalar_classes_ranges_negation_and_literal_punctuation() {
        for (p, s, expect) in [
            ("[é-ê]", "ê", true),
            ("[^é-ê]", "ê", false),
            (r"^[\w-]+$", "a_2-", true),
            (r"^[\w-]+$", "é", false),
            ("[]-]", "]", true),
            ("[]-]", "-", true),
            (r"[\]a]", "]", true),
            ("[-a]", "-", true),
            (r"[^\D]", "7", true),
            (r"[^\D]", "٧", false),
            (r"[\s]", "\x0b", true),
            (r"[\S]", "\u{a0}", true),
            (r"[\b]", "\x08", true),
            (r"[.^$*]", "$", true),
        ] {
            assert_eq!(
                success(regex_test(p.into(), s.into())),
                expect,
                "{p} on {s:?}"
            );
        }
    }

    #[test]
    fn substitution_validates_groups_and_preserves_unmatched_text() {
        assert_eq!(
            success(regex_replace(
                "(雪)(🌍)?".into(),
                "a雪🌍é雪".into(),
                "$2:$$$1:$0".into()
            )),
            "a🌍:$雪:雪🌍é:$雪:雪"
        );
        assert_eq!(
            success(regex_replace(
                "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)".into(),
                "abcdefghij".into(),
                "$10-$1-$0".into()
            )),
            "j-a-abcdefghij"
        );
        assert_eq!(
            success(regex_replace("q".into(), "雪".into(), "$0".into())),
            "雪"
        );
        for replacement in ["$", "$x", "$1", "$999999999999999999999"] {
            let (ok, (value, msg)) = regex_replace("q".into(), "雪".into(), replacement.into());
            assert!(!ok && value.is_empty() && !msg.is_empty(), "{replacement}");
        }
    }

    #[test]
    fn malformed_and_over_budget_patterns_return_diagnostics() {
        for p in [
            r"\", r"\1", "[", "[a", "[]", "[^]", "[z-a]", r"[a-\d]", "(x", ")", "(?=x)", "*x",
            "a**", "a+??", "a{,2}", "a{3,1}", "a{2", "a{1001}",
        ] {
            let (ok, (matched, msg)) = regex_test(p.into(), String::new());
            assert!(!ok && !matched && !msg.is_empty(), "{p}");
        }
        for (p, diag) in [
            ("雪".repeat(10923), "32768 bytes"),
            ("()".repeat(65), "64 capturing groups"),
            (
                format!("{}x{}", "(?:".repeat(65), ")".repeat(65)),
                "nesting",
            ),
            ("a{1000}".repeat(9), "8192 states"),
            ("(?:(?:x{0}){1000}){1000}".into(), "compiler budget"),
        ] {
            let (ok, (_, msg)) = regex_test(p, String::new());
            assert!(!ok && msg.contains(diag), "{msg:?}, expected {diag}");
        }
        assert!(Regex::compile(&"()".repeat(64)).is_ok());
    }

    #[test]
    fn counted_repetitions_share_large_classes() {
        let p = format!("[{}]{{1000}}", "ab".repeat(8000));
        let r = Regex::compile(&p).unwrap();
        let classes = r
            .code
            .iter()
            .filter_map(|state| match state {
                Inst::Consume(Atom::Class(items, false), _) => Some(items),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(classes.len(), 1000);
        assert!(classes.iter().all(|items| Rc::ptr_eq(classes[0], items)));
    }
}
