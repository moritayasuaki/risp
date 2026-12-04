#![forbid(unsafe_code)]
#![allow(dead_code, unused_variables, unused_mut, unused_parens, dropping_copy_types)]

#[derive(Copy, Clone, PartialEq, Eq)]
struct Sym(&'static str);

#[derive(Clone)]
enum Dat {
    Nil,
    Bool(bool),
    Num(u32),
    Sym(Sym),
    Cons(Box<Dat>, Box<Dat>),
}

fn make_cons(a: Dat, b: Dat) -> Dat { Dat::Cons(Box::new(a), Box::new(b)) }
fn add32(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
fn is_zero(a: u32) -> bool { a == 0 }
fn sym_eq(a: Sym, b: Sym) -> bool { a == b }
fn seen<T>(_: &T) {}
fn put<T>(p: &mut T, value: T) { std::mem::drop(std::mem::replace(p, value)); }
