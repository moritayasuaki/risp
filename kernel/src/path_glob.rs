//! Case-sensitive pathname patterns, relative to an explicit directory.
use std::{fs, io, path::Path};

enum Token {
    Literal(char),
    AnyChar,
    Star,
    Class {
        negated: bool,
        ranges: Vec<(char, char)>,
    },
}

enum Segment {
    Recursive,
    Name(Vec<Token>),
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}

fn character_class(chars: &[char]) -> io::Result<(Token, usize)> {
    let negated = chars.first() == Some(&'!');
    let first = usize::from(negated);
    // A closing bracket in the first data position is a literal.
    let end = chars
        .iter()
        .enumerate()
        .skip(first + 1)
        .find(|(_, c)| **c == ']')
        .map(|(i, _)| i)
        .ok_or_else(|| invalid("unterminated glob character class"))?;
    let mut ranges = Vec::new();
    let mut i = first;
    while i < end {
        let lo = chars[i];
        if i + 2 < end && chars[i + 1] == '-' {
            let hi = chars[i + 2];
            if hi < lo {
                return Err(invalid("reversed glob character range"));
            }
            ranges.push((lo, hi));
            i += 3;
        } else {
            ranges.push((lo, lo));
            i += 1;
        }
    }
    Ok((Token::Class { negated, ranges }, end + 1))
}

fn compile(pattern: &str) -> io::Result<Vec<Segment>> {
    if pattern.contains('\0') {
        return Err(invalid("NUL in glob pattern"));
    }
    let mut segments = Vec::new();
    for part in pattern.split('/') {
        match part {
            "." => continue,
            "" | ".." => {
                return Err(invalid(
                    "glob needs a relative pattern with nonempty components and no '..'",
                ))
            }
            "**" => segments.push(Segment::Recursive),
            _ => {
                let chars: Vec<_> = part.chars().collect();
                let mut tokens = Vec::new();
                let mut i = 0;
                while i < chars.len() {
                    let token = match chars[i] {
                        '[' => {
                            let (class, consumed) = character_class(&chars[i + 1..])?;
                            i += consumed;
                            class
                        }
                        '*' => Token::Star,
                        '?' => Token::AnyChar,
                        c => Token::Literal(c),
                    };
                    tokens.push(token);
                    i += 1;
                }
                segments.push(Segment::Name(tokens));
            }
        }
    }
    if segments.is_empty() {
        return Err(invalid("glob pattern must name an entry"));
    }
    Ok(segments)
}

fn matches_name(tokens: &[Token], name: &str) -> bool {
    if name.starts_with('.') && !matches!(tokens.first(), Some(Token::Literal('.'))) {
        return false;
    }
    let chars: Vec<_> = name.chars().collect();
    let mut states = vec![false; chars.len() + 1];
    states[0] = true;
    for token in tokens {
        if matches!(token, Token::Star) {
            for j in 1..states.len() {
                states[j] |= states[j - 1];
            }
        } else {
            for (i, &c) in chars.iter().enumerate().rev() {
                let matched = match token {
                    Token::Literal(literal) => c == *literal,
                    Token::AnyChar => true,
                    Token::Class { negated, ranges } => {
                        ranges.iter().any(|&(lo, hi)| lo <= c && c <= hi) != *negated
                    }
                    Token::Star => unreachable!(),
                };
                states[i + 1] = states[i] && matched;
            }
            states[0] = false;
        }
    }
    states[chars.len()]
}

// States are offsets into the pattern. A whole-component ** can advance
// without consuming an entry or stay at its current offset for another name.
fn skip_recursive(segments: &[Segment], states: &mut [bool]) {
    for (i, part) in segments.iter().enumerate() {
        if states[i] && matches!(part, Segment::Recursive) {
            states[i + 1] = true;
        }
    }
}

fn advance(segments: &[Segment], states: &[bool], name: &str) -> Vec<bool> {
    let mut next = vec![false; states.len()];
    for (i, part) in segments.iter().enumerate() {
        if !states[i] {
            continue;
        }
        match part {
            Segment::Recursive if !name.starts_with('.') => next[i] = true,
            Segment::Name(tokens) if matches_name(tokens, name) => next[i + 1] = true,
            _ => {}
        }
    }
    skip_recursive(segments, &mut next);
    next
}

pub fn paths(base: &str, pattern: &str) -> io::Result<Vec<String>> {
    let pattern = compile(pattern)?;
    let end = pattern.len();
    let mut start = vec![false; end + 1];
    start[0] = true;
    skip_recursive(&pattern, &mut start);
    let mut stack = vec![(Path::new(base).to_owned(), String::new(), start)];
    let mut matches = Vec::new();
    while let Some((dir, prefix, states)) = stack.pop() {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let name = entry.file_name().into_string().map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 directory entry")
            })?;
            let next = advance(&pattern, &states, &name);
            let descend = next[..end].iter().any(|&x| x);
            if !next[end] && !descend {
                continue;
            }
            let relative = if prefix.is_empty() {
                name
            } else {
                format!("{prefix}/{name}")
            };
            if next[end] {
                matches.push(relative.clone());
            }
            if descend && entry.file_type()?.is_dir() {
                stack.push((entry.path(), relative, next));
            }
        }
    }
    matches.sort_unstable();
    Ok(matches)
}
