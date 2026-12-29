//! `cobolpp verify`: runs a program on symbols instead of values, and asks a
//! solver whether any FAIL that [`crate::strict`] put in can be reached.
//!
//! - A paragraph with a contract is proved once, for every state its REQUIRES
//!   allows. A PERFORM of it proves REQUIRES and then knows only ENSURES.
//!   A paragraph without one is followed at each PERFORM.
//! - A loop is proved for any number of rounds: what it changes is forgotten,
//!   and only facts that hold at its start and survive a round are kept. They
//!   are the INVARIANTs and a set of guesses (counters stay within their
//!   limits, totals grow by at most so much a round).
//! - What isn't understood (a function, a CALL, STRING) gives any value of the
//!   right type. Control flow that isn't understood stops the analysis, and
//!   then nothing counts as proved.

use crate::lower::{children, marker};
use crate::model::*;
use crate::smt::{self, Answer, Solver, B, T};
use crate::strict::{self, Claim, Contract, Instrumented};
use cobfront::ast::*;
use cobfront::diag::Pos;
use cobfront::printer;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

#[derive(Debug, Clone, PartialEq)]
pub enum Verdict {
    Proved,
    /// It can happen, with these values; the text says where from.
    Fails(String),
    /// No proof; perhaps the values that stood in the way.
    Open(String),
    /// No path gets here.
    Unreached,
}

pub struct Report {
    pub verdicts: Vec<Verdict>,
    /// Why nothing counts as proved.
    pub stopped: Option<(Pos, String)>,
    pub solver: String,
    pub queries: usize,
}

#[derive(Debug, Clone)]
enum V {
    /// A number and whether its bytes are one.
    Num(T, B),
    /// Text, as a number that stands for its characters without trailing spaces.
    Text(T),
    /// A table: its values, and whether each is a number.
    Table(Rc<str>, Option<Rc<str>>),
    Unknown,
}

#[derive(Clone)]
struct St {
    pc: B,
    v: Rc<Vec<V>>,
    /// Nothing on the way here was made up.
    exact: bool,
}

impl St {
    fn dead(&self) -> bool {
        &*self.pc == "false"
    }
}

/// n / 10^scale / div
#[derive(Debug, Clone)]
struct Val {
    n: T,
    scale: u32,
    div: Option<T>,
}

type Stop = (Pos, String);
type R<X> = Result<X, Stop>;

#[derive(Default)]
struct Exits {
    breaks: Vec<St>,
    cycles: Vec<St>,
    para: Vec<St>,
    section: Vec<St>,
    gotos: Vec<(String, St, Pos)>,
}

enum Until<'a> {
    Cond(&'a Cond),
    /// A hidden counter from 0 to the count.
    Times(T),
    Never,
}

enum Body<'a> {
    Inline(&'a [Statement]),
    Range(usize, usize),
    /// PERFORM VARYING ... AFTER: the loops inside this one.
    Inner(&'a [VaryingClause], &'a Body<'a>, bool),
}

struct LoopSpec<'a> {
    pos: Pos,
    until: Until<'a>,
    after: bool,
    step: Option<&'a VaryingClause>,
    body: Body<'a>,
    info: Option<&'a strict::Loop>,
}

/// A fact a loop might keep.
#[derive(Debug, Clone)]
enum Guess {
    AtLeast(usize, T),
    AtMost(usize, T),
    Number(usize),
    /// x - x0 = y - y0
    Together(usize, T, usize, T),
    /// x - x0 is between lo and hi times the rounds so far
    Rate(usize, T, i128, i128),
    /// The counter is at most (or at least) an expression plus something.
    Limit(usize, Expr, i128, bool),
    User(usize),
    /// An INVARIANT, unless the loop is about to end.
    UserIn(usize),
}

impl Guess {
    /// The guess without the values that depend on where the loop started.
    fn kind(&self) -> String {
        match self {
            Guess::AtLeast(i, t) | Guess::AtMost(i, t) => {
                let up = matches!(self, Guess::AtMost(..));
                format!("{} {} {}", i, up, if t.lo.is_some() && t.lo == t.hi { t.s.to_string() } else { "x".into() })
            }
            Guess::Number(i) => format!("{} number", i),
            Guess::Together(a, _, b, _) => format!("{} with {}", a, b),
            Guess::Rate(i, _, a, b) => format!("{} rate {} {}", i, a, b),
            Guess::Limit(i, e, k, up) => format!("{} limit {} {} {}", i, cobfront::printer::expr(e), k, up),
            Guess::User(k) => format!("user {}", k),
            Guess::UserIn(k) => format!("user in {}", k),
        }
    }
}

/// What counts a loop's rounds: an item (with its first value), or the hidden counter of TIMES.
#[derive(Clone)]
enum Rounds {
    Item(usize, T),
    Hidden,
    None,
}

struct Exec<'a> {
    m: &'a Model,
    ins: &'a Instrumented,
    paras: &'a [Para],
    s: Solver,
    trial: usize,
    verdicts: Vec<Verdict>,
    texts: HashMap<String, i128>,
    words: Vec<String>,
    calls: Vec<usize>,
    from: String,
    shown: Vec<Ident>,
    program: Option<Contract>,
    /// EXIT PARAGRAPH, EXIT SECTION and GO TO out of an inline PERFORM, on their way out.
    left: Exits,
    /// Loops around the current statement.
    depth: usize,
    /// For the loops in the outermost one: guesses that a round didn't keep, so that a trial
    /// of the outer loop doesn't try them again. Forgetting a guess is always safe.
    failed: HashMap<(Pos, String), HashSet<String>>,
    steps: usize,
}

fn tdiv_const(s: &mut Solver, n: &T, d: i128) -> T {
    if d == 1 {
        return n.clone();
    }
    let q = |x: Option<i128>| x.map(|x| x / d);
    if let Some(c) = n.constant() {
        return T::int(c / d);
    }
    let dt = T::int(d);
    let t = if n.lo.map(|l| l >= 0).unwrap_or(false) {
        format!("(div {} {})", n.s, dt.s)
    } else {
        format!("(ite (<= 0 {0}) (div {0} {1}) (- (div (- {0}) {1})))", n.s, dt.s)
    };
    let t = T { s: t.into(), lo: q(n.lo), hi: q(n.hi) };
    s.keep("q", t)
}

fn abs(t: &T) -> T {
    smt::ite(&smt::le(&T::int(0), t), t, &smt::neg(t))
}

/// A numeric literal as (digits, scale).
fn number(s: &str) -> Option<(i128, u32)> {
    let neg = s.starts_with('-');
    let t = s.trim_start_matches(['-', '+']);
    let (a, b) = t.split_once(['.', ',']).unwrap_or((t, ""));
    if a.len() + b.len() > 37 || !a.chars().chain(b.chars()).all(|c| c.is_ascii_digit()) {
        return None;
    }
    let n: i128 = format!("0{}{}", a, b).parse().ok()?;
    Some((if neg { -n } else { n }, b.len() as u32))
}

impl<'a> Exec<'a> {
    // ---- states

    fn assume(&mut self, st: &St, c: &B) -> St {
        let mut s = st.clone();
        let pc = smt::and(&st.pc, c);
        s.pc = self.s.keep_b(pc);
        s
    }

    fn unknown(&mut self, st: &mut St) -> B {
        st.exact = false;
        self.s.declare("u", "Bool")
    }

    fn merge(&mut self, states: Vec<St>, like: &St) -> St {
        let mut live: Vec<St> = states.into_iter().filter(|s| !s.dead()).collect();
        let Some(mut out) = live.pop() else {
            let mut s = like.clone();
            s.pc = smt::no();
            return s;
        };
        while let Some(s) = live.pop() {
            let exact = out.exact && s.exact;
            if !Rc::ptr_eq(&s.v, &out.v) {
                let mut v = (*out.v).clone();
                for (i, x) in v.iter_mut().enumerate() {
                    let y = &s.v[i];
                    let bool_ite = |e: &mut Self, a: &B, b: &B| -> B {
                        if a == b {
                            a.clone()
                        } else {
                            e.s.define("k", "Bool", &format!("(ite {} {} {})", s.pc, a, b))
                        }
                    };
                    *x = match (&*x, y) {
                        (V::Num(a, ao), V::Num(b, bo)) => {
                            let t = smt::ite(&s.pc, b, a);
                            let t = self.s.keep("m", t);
                            V::Num(t, bool_ite(self, bo, ao))
                        }
                        (V::Text(a), V::Text(b)) => {
                            let t = smt::ite(&s.pc, b, a);
                            V::Text(self.s.keep("m", t))
                        }
                        (V::Table(a, ao), V::Table(b, bo)) => {
                            let t = if a == b {
                                a.clone()
                            } else {
                                self.s.define("a", "(Array Int Int)", &format!("(ite {} {} {})", s.pc, b, a))
                            };
                            let o = match (ao, bo) {
                                (Some(ao), Some(bo)) if ao != bo => {
                                    Some(self.s.define("ao", "(Array Int Bool)", &format!("(ite {} {} {})", s.pc, bo, ao)))
                                }
                                _ => ao.clone(),
                            };
                            V::Table(t, o)
                        }
                        _ => V::Unknown,
                    };
                }
                out.v = Rc::new(v);
            }
            let pc = smt::or(&out.pc, &s.pc);
            out.pc = self.s.keep_b(pc);
            out.exact = exact;
        }
        out
    }

    fn range(&self, i: usize) -> (i128, i128) {
        match &self.m.items[i].ty {
            Ty::Num(n) => (n.lo, n.hi),
            _ => (0, 0),
        }
    }

    /// Any value the item can hold. `bytes`: whatever was written there may not be a number.
    fn any(&mut self, i: usize, bytes: bool) -> V {
        let it = &self.m.items[i];
        let name = it.name.clone().unwrap_or_else(|| "FILLER".into()).replace(|c: char| !c.is_ascii_alphanumeric(), "_");
        let garbage = bytes && self.m.untrusted.contains(&i);
        match &it.ty {
            Ty::Num(n) if it.dims.is_empty() => {
                if garbage {
                    let ok = self.s.declare("ok", "Bool");
                    let t = self.s.declare(&name, "Int");
                    self.s.send(&format!("(assert (=> {} (and (<= {} {}) (<= {} {}))))", ok, T::int(n.lo).s, t, t, T::int(n.hi).s));
                    V::Num(T { s: t, lo: Some(n.lo), hi: Some(n.hi) }, ok)
                } else {
                    V::Num(self.s.fresh(&name, n.lo, n.hi), smt::yes())
                }
            }
            Ty::Text if it.dims.is_empty() => V::Text(self.any_text(it.size)),
            Ty::Num(_) => {
                let a = self.s.declare(&name, "(Array Int Int)");
                let ok = if self.m.untrusted.contains(&i) {
                    Some(if garbage {
                        self.s.declare("ok", "(Array Int Bool)")
                    } else {
                        "((as const (Array Int Bool)) true)".into()
                    })
                } else {
                    None
                };
                V::Table(a, ok)
            }
            Ty::Text => V::Table(self.s.declare(&name, "(Array Int Int)"), None),
            _ => V::Unknown,
        }
    }

    fn any_text(&mut self, size: u64) -> T {
        let s = self.s.declare("text", "Int");
        self.text_facts(&s, size, &smt::yes());
        T { s, lo: None, hi: None }
    }

    fn text_facts(&mut self, s: &str, size: u64, pc: &B) {
        self.s.send(&format!(
            "(assert (=> {} (and (<= 0 (len {1})) (<= (len {1}) {2}) (= (= (len {1}) 0) (= {1} 0)))))",
            pc, s, size
        ));
    }

    /// The number that stands for a text.
    fn text(&mut self, s: &str) -> T {
        let t = s.trim_end_matches(' ').to_string();
        let len = t.len();
        let n = if t.is_empty() {
            0
        } else if let Some(n) = self.texts.get(&t) {
            *n
        } else {
            self.words.push(t.clone());
            let n = self.words.len() as i128;
            self.texts.insert(t, n);
            n
        };
        self.s.send(&format!("(assert (= (len {}) {}))", n, len));
        T::int(n)
    }

    fn set(&mut self, st: &mut St, i: usize, v: V) {
        Rc::make_mut(&mut st.v)[i] = v;
    }

    /// Forget an item, and what shares its storage.
    fn forget(&mut self, st: &mut St, i: usize, bytes: bool) {
        let v = self.any(i, bytes);
        self.set(st, i, v);
    }

    fn forget_overlaps(&mut self, st: &mut St, i: usize) {
        for o in self.m.overlaps[i].clone() {
            self.forget(st, o, true);
        }
    }

    // ---- references

    /// Position in a table, from 0. None: not a table. Err: can't tell.
    fn place(&mut self, st: &mut St, i: usize, id: &Ident) -> Result<Option<T>, ()> {
        let dims = self.m.items[i].dims.clone();
        if dims.is_empty() {
            return Ok(None);
        }
        if id.subscripts.len() != dims.len() {
            return Err(());
        }
        let mut at = T::int(0);
        for ((max, _), s) in dims.iter().zip(&id.subscripts) {
            let Subscript::Expr { expr } = s else { return Err(()) };
            let v = self.expr(st, expr).ok_or(())?;
            if v.scale != 0 || v.div.is_some() {
                return Err(());
            }
            // a check before the statement made sure of 1 to max
            let n = T { lo: Some(v.n.lo.unwrap_or(1).max(1)), hi: Some(v.n.hi.unwrap_or(i128::MAX).min(*max as i128)), ..v.n };
            let k = self.s.mul(&at, &T::int(*max as i128));
            at = smt::add(&k, &smt::sub(&n, &T::int(1)));
        }
        Ok(Some(self.s.keep("i", at)))
    }

    fn read(&mut self, st: &mut St, i: usize, id: &Ident) -> V {
        if id.refmod.is_some() {
            return V::Unknown;
        }
        let v = st.v[i].clone();
        let V::Table(a, ok) = &v else { return v };
        let at = match self.place(st, i, id) {
            Ok(Some(t)) => t,
            _ => {
                st.exact = false;
                return V::Unknown;
            }
        };
        let e = self.s.define("e", "Int", &format!("(select {} {})", a, at.s));
        match &self.m.items[i].ty {
            Ty::Num(n) => {
                let ok = match ok {
                    Some(o) => self.s.define("k", "Bool", &format!("(select {} {})", o, at.s)),
                    None => smt::yes(),
                };
                let fact = format!("(and (<= {} {}) (<= {} {}))", T::int(n.lo).s, e, e, T::int(n.hi).s);
                self.s.send(&format!("(assert (=> (and {} {}) {}))", st.pc, ok, fact));
                V::Num(T { s: e, lo: Some(n.lo), hi: Some(n.hi) }, ok)
            }
            _ => {
                let size = self.m.items[i].size;
                self.text_facts(&e, size, &st.pc.clone());
                V::Text(T { s: e, lo: None, hi: None })
            }
        }
    }

    /// Put a value in an elementary item.
    fn write(&mut self, st: &mut St, i: usize, id: &Ident, v: V) {
        self.forget_overlaps(st, i);
        if id.refmod.is_some() {
            st.exact = false;
            self.any_here(st, i, id);
            return;
        }
        let V::Table(a, ok) = st.v[i].clone() else {
            let v = match (v, &self.m.items[i].ty) {
                (V::Num(t, ok), Ty::Num(_)) => V::Num(self.s.keep("v", t), ok),
                (V::Text(t), Ty::Text) => V::Text(t),
                _ => self.any(i, true),
            };
            return self.set(st, i, v);
        };
        match (self.place(st, i, id), v) {
            (Ok(Some(at)), V::Num(t, o)) => {
                let a = self.s.define("a", "(Array Int Int)", &format!("(store {} {} {})", a, at.s, t.s));
                let ok = ok.map(|k| self.s.define("ao", "(Array Int Bool)", &format!("(store {} {} {})", k, at.s, o)));
                self.set(st, i, V::Table(a, ok));
            }
            (Ok(Some(at)), V::Text(t)) => {
                let a = self.s.define("a", "(Array Int Int)", &format!("(store {} {} {})", a, at.s, t.s));
                self.set(st, i, V::Table(a, ok));
            }
            _ => {
                st.exact = false;
                self.forget(st, i, true);
            }
        }
    }

    /// One element (or the item) becomes anything.
    fn any_here(&mut self, st: &mut St, i: usize, id: &Ident) {
        let plain = Ident { refmod: None, ..id.clone() };
        if self.m.items[i].dims.is_empty() || plain.subscripts.len() != self.m.items[i].dims.len() {
            return self.forget(st, i, true);
        }
        let v = match self.m.items[i].ty.clone() {
            Ty::Num(n) => {
                let ok = if self.m.untrusted.contains(&i) { self.s.declare("ok", "Bool") } else { smt::yes() };
                let t = self.s.declare("any", "Int");
                self.s.send(&format!("(assert (=> {} (and (<= {} {}) (<= {} {}))))", ok, T::int(n.lo).s, t, t, T::int(n.hi).s));
                V::Num(T { s: t, lo: Some(n.lo), hi: Some(n.hi) }, ok)
            }
            Ty::Text => V::Text(self.any_text(self.m.items[i].size)),
            _ => return,
        };
        self.write(st, i, &plain, v);
    }

    /// A statement wrote this from somewhere we don't model.
    fn havoc(&mut self, st: &mut St, id: &Ident) {
        let Some(i) = self.m.find(id) else { return };
        for l in self.m.leaves(i) {
            self.forget_overlaps(st, l);
            self.any_here(st, l, id);
        }
    }

    // ---- expressions

    fn operand(&mut self, st: &mut St, o: &Operand) -> Option<Val> {
        let whole = |n: T| Some(Val { n, scale: 0, div: None });
        match o {
            Operand::Ident { ident } => {
                if ident.refmod.is_some() {
                    return None;
                }
                let Some(i) = self.m.find(ident) else {
                    let e = self.m.constants.get(&ident.name)?;
                    return self.expr(st, e);
                };
                let Ty::Num(n) = &self.m.items[i].ty else { return None };
                match self.read(st, i, ident) {
                    V::Num(t, _) => Some(Val { n: t, scale: n.scale, div: None }),
                    _ => None,
                }
            }
            Operand::Literal { lit } if lit.kind == LitKind::Numeric => {
                let (n, scale) = number(&lit.value)?;
                Some(Val { n: T::int(n), scale, div: None })
            }
            Operand::Figurative { fig: Figurative::Zero } => whole(T::int(0)),
            Operand::LengthOf { ident } => whole(T::int(self.m.items[self.m.find(ident)?].size as i128)),
            Operand::Function { call } if call.refmod.is_none() => {
                if call.name == "LENGTH" {
                    let Some(Expr::Operand { operand: Operand::Ident { ident } }) = call.args.first() else { return None };
                    if ident.refmod.is_some() {
                        return None;
                    }
                    return whole(T::int(self.m.items[self.m.find(ident)?].size as i128));
                }
                if !matches!(call.name.as_str(), "ABS" | "MAX" | "MIN" | "INTEGER-PART") {
                    return None;
                }
                let args: Option<Vec<Val>> = call.args.iter().map(|a| self.expr(st, a)).collect();
                let args = args?;
                if args.iter().any(|a| a.div.is_some()) || args.is_empty() {
                    return None;
                }
                let scale = args.iter().map(|a| a.scale).max()?;
                let mut v: Vec<T> = vec![];
                for a in &args {
                    v.push(self.s.mul(&a.n, &T::int(pow10(scale - a.scale))));
                }
                let n = match call.name.as_str() {
                    "ABS" => abs(&v[0]),
                    "INTEGER-PART" => return whole(tdiv_const(&mut self.s, &v[0], pow10(scale))),
                    f => {
                        let mut it = v.into_iter();
                        let mut a = it.next()?;
                        for b in it {
                            let less = smt::le(&a, &b);
                            let c = if f == "MIN" { less } else { smt::not(&less) };
                            let t = smt::ite(&c, &a, &b);
                            a = self.s.keep("f", t);
                        }
                        a
                    }
                };
                Some(Val { n: self.s.keep("f", n), scale, div: None })
            }
            _ => None,
        }
    }

    fn expr(&mut self, st: &mut St, e: &Expr) -> Option<Val> {
        match e {
            Expr::Operand { operand } => self.operand(st, operand),
            Expr::Plus { expr } => self.expr(st, expr),
            Expr::Neg { expr } => {
                let v = self.expr(st, expr)?;
                Some(Val { n: smt::neg(&v.n), ..v })
            }
            Expr::Binary { op, left, right } => {
                let a = self.expr(st, left)?;
                let b = self.expr(st, right)?;
                // a quotient that isn't the last step is cut off somewhere, which isn't modelled
                if a.div.is_some() || b.div.is_some() {
                    return None;
                }
                match op {
                    BinOp::Add | BinOp::Sub => {
                        let scale = a.scale.max(b.scale);
                        if scale > 36 {
                            return None;
                        }
                        let x = self.s.mul(&a.n, &T::int(pow10(scale - a.scale)));
                        let y = self.s.mul(&b.n, &T::int(pow10(scale - b.scale)));
                        let n = if *op == BinOp::Add { smt::add(&x, &y) } else { smt::sub(&x, &y) };
                        Some(Val { n: self.s.keep("x", n), scale, div: None })
                    }
                    BinOp::Mul => {
                        let n = self.s.mul(&a.n, &b.n);
                        (a.scale + b.scale <= 36).then(|| Val { n: self.s.keep("x", n), scale: a.scale + b.scale, div: None })
                    }
                    BinOp::Div => {
                        // a/10^p / (b/10^q) = a * 10^q / 10^p / b
                        let mut n = self.s.mul(&a.n, &T::int(pow10(b.scale)));
                        let mut scale = a.scale;
                        if let Some(mut d) = b.n.constant() {
                            if d == 0 {
                                return None;
                            }
                            if d < 0 {
                                d = -d;
                                n = smt::neg(&n);
                            }
                            // a divisor of twos and fives gives a finite decimal: exact
                            let (mut up, mut left) = (0, d);
                            while left % 2 == 0 {
                                left /= 2;
                                up += 1;
                            }
                            let mut fives = 0;
                            while left % 5 == 0 {
                                left /= 5;
                                fives += 1;
                            }
                            let k = up.max(fives);
                            if left == 1 && scale + k <= 36 {
                                n = self.s.mul(&n, &T::int(pow10(k) / d));
                                scale += k;
                                return Some(Val { n: self.s.keep("x", n), scale, div: None });
                            }
                            return Some(Val { n: self.s.keep("x", n), scale, div: Some(T::int(d)) });
                        }
                        Some(Val { n: self.s.keep("x", n), scale, div: Some(b.n) })
                    }
                    BinOp::Pow => {
                        let k = b.n.constant().filter(|k| b.scale == 0 && (1..=4).contains(k))?;
                        let mut n = a.n.clone();
                        for _ in 1..k {
                            n = self.s.mul(&n, &a.n);
                        }
                        (a.scale * k as u32 <= 36).then(|| Val { n: self.s.keep("x", n), scale: a.scale * k as u32, div: None })
                    }
                }
            }
        }
    }

    /// The value as a whole number of 10^-scale: cut off, or rounded half away from zero.
    fn to_scale(&mut self, st: &St, v: &Val, scale: u32, round: bool) -> T {
        if v.div.is_none() && v.scale <= scale {
            let t = self.s.mul(&v.n, &T::int(pow10(scale - v.scale)));
            return self.s.keep("x", t);
        }
        let (mut n, mut d) = (v.n.clone(), T::int(pow10(v.scale.saturating_sub(scale))));
        if scale > v.scale {
            n = self.s.mul(&n, &T::int(pow10(scale - v.scale)));
        }
        if let Some(k) = &v.div {
            d = self.s.mul(&d, k);
        }
        if let Some(d) = d.constant() {
            if !round {
                return tdiv_const(&mut self.s, &n, d);
            }
            // cut (2n + d) / 2d, with d on n's side of zero
            let two = self.s.mul(&n, &T::int(2));
            let half = smt::ite(&smt::le(&T::int(0), &n), &T::int(d), &T::int(-d));
            let t = smt::add(&two, &half);
            let t = self.s.keep("x", t);
            return tdiv_const(&mut self.s, &t, d.saturating_mul(2));
        }
        // a divisor that varies: the quotient is the q with q*d <= n < q*d + d, on absolute values
        let neg_n = smt::lt(&n, &T::int(0));
        let neg_d = smt::lt(&d, &T::int(0));
        let (an, ad) = (abs(&n), abs(&d));
        let (mut an, mut ad) = (self.s.keep("x", an), self.s.keep("x", ad));
        if round {
            let t = self.s.mul(&an, &T::int(2));
            an = smt::add(&t, &ad);
            an = self.s.keep("x", an);
            ad = self.s.mul(&ad, &T::int(2));
            ad = self.s.keep("x", ad);
        }
        let hi = an.hi.unwrap_or(i128::MAX / 4);
        let q = self.s.fresh("q", 0, hi);
        let p = self.s.mul(&q, &ad);
        self.s.send(&format!(
            "(assert (=> (and {} (< 0 {2})) (and (<= {1} {3}) (< {3} (+ {1} {2})))))",
            st.pc, p.s, ad.s, an.s
        ));
        let flip = self.s.define("c", "Bool", &format!("(xor {} {})", neg_n, neg_d));
        let t = smt::ite(&flip, &smt::neg(&q), &q);
        self.s.keep("q", t)
    }

    // ---- conditions

    fn cond(&mut self, st: &mut St, c: &Cond) -> B {
        let b = self.cond1(st, c);
        self.s.keep_b(b)
    }

    fn text_of(&mut self, st: &mut St, o: &Operand, size: u64) -> Option<T> {
        match o {
            Operand::Ident { ident } => {
                let i = self.m.find(ident)?;
                match self.read(st, i, ident) {
                    V::Text(t) => Some(t),
                    _ => None,
                }
            }
            Operand::Literal { lit } if lit.kind == LitKind::Alphanumeric && !lit.value.starts_with("@CPPF") => Some(self.text(&lit.value)),
            Operand::Figurative { fig } => {
                let c = match fig {
                    Figurative::Zero => "0",
                    Figurative::Space => " ",
                    Figurative::HighValue => "\u{ff}",
                    Figurative::LowValue => "\0",
                    Figurative::Quote => "\"",
                    Figurative::Null => return None,
                };
                // two texts of one repeated character: known only when the size is
                (size > 0).then(|| {
                    let s = if *fig == Figurative::HighValue { format!("\u{1}H{size}") } else { c.repeat(size as usize) };
                    if *fig == Figurative::HighValue {
                        let n = self.texts.len() as i128 + 1;
                        let n = *self.texts.entry(s.clone()).or_insert(n);
                        if n as usize > self.words.len() {
                            self.words.push(s);
                        }
                        self.s.send(&format!("(assert (= (len {}) {}))", n, size));
                        T::int(n)
                    } else {
                        self.text(&s)
                    }
                })
            }
            _ => None,
        }
    }

    fn cond1(&mut self, st: &mut St, c: &Cond) -> B {
        match c {
            Cond::Not { cond } => {
                let b = self.cond(st, cond);
                smt::not(&b)
            }
            Cond::And { left, right } => {
                let a = self.cond(st, left);
                let b = self.cond(st, right);
                smt::and(&a, &b)
            }
            Cond::Or { left, right } => {
                let a = self.cond(st, left);
                let b = self.cond(st, right);
                smt::or(&a, &b)
            }
            Cond::Sign { operand, sign, not } => {
                let Some(v) = self.expr(st, operand) else { return self.unknown(st) };
                let n = match v.div {
                    None => v.n,
                    Some(_) => return self.unknown(st),
                };
                let z = T::int(0);
                let b = match sign {
                    SignTest::Positive => smt::lt(&z, &n),
                    SignTest::Negative => smt::lt(&n, &z),
                    SignTest::Zero => smt::eq(&n, &z),
                };
                if *not {
                    smt::not(&b)
                } else {
                    b
                }
            }
            Cond::Class { operand: Expr::Operand { operand: Operand::Ident { ident } }, class: class @ (ClassTest::Numeric | ClassTest::Named { .. }), not } if ident.refmod.is_none() && !matches!(class, ClassTest::Named { name } if name != strict::FITS) => {
                let v = match self.m.find(ident) {
                    Some(i) => self.read(st, i, ident),
                    None => V::Unknown,
                };
                // NUMERIC says nothing about the bytes of a COMP
                let any = matches!(class, ClassTest::Numeric)
                    && !matches!(self.m.find(ident).map(|i| &self.m.items[i].ty), Some(Ty::Num(n)) if n.can_be_garbage);
                match v {
                    V::Num(_, ok) if !any => {
                        if *not {
                            smt::not(&ok)
                        } else {
                            ok
                        }
                    }
                    _ => self.unknown(st),
                }
            }
            Cond::Name { ident } => {
                let Some((c, p)) = self.m.find_cond(ident) else { return self.unknown(st) };
                let (parent, values) = (c.parent, c.values.clone());
                let size = self.m.items[parent].size;
                let me = Operand::Ident { ident: p };
                let mut any = smt::no();
                for v in &values {
                    let op = |v: &Value| match v {
                        Value::Literal { lit } => Operand::Literal { lit: lit.clone() },
                        Value::Figurative { fig, .. } => Operand::Figurative { fig: *fig },
                        Value::AllLiteral { lit } => Operand::AllLiteral { lit: lit.clone() },
                    };
                    let a = op(&v.from);
                    let b = match &v.thru {
                        None => self.compare(st, &op_expr(&me), RelOp::Eq, &op_expr(&a), size),
                        Some(t) => {
                            let x = self.compare(st, &op_expr(&me), RelOp::Ge, &op_expr(&a), size);
                            let y = self.compare(st, &op_expr(&me), RelOp::Le, &op_expr(&op(t)), size);
                            smt::and(&x, &y)
                        }
                    };
                    any = smt::or(&any, &b);
                }
                any
            }
            Cond::Relation { left, op, right } => {
                let size = [left, right]
                    .iter()
                    .find_map(|e| match e {
                        Expr::Operand { operand: Operand::Ident { ident } } if ident.refmod.is_none() => self.m.find(ident).map(|i| self.m.items[i].size),
                        _ => None,
                    })
                    .unwrap_or(0);
                self.compare(st, left, *op, right, size)
            }
            _ => self.unknown(st),
        }
    }

    fn compare(&mut self, st: &mut St, l: &Expr, op: RelOp, r: &Expr, size: u64) -> B {
        // X (n:) = SPACES: X is shorter than n
        if let (Expr::Operand { operand: Operand::Ident { ident } }, Expr::Operand { operand: Operand::Figurative { fig: Figurative::Space } }, RelOp::Eq | RelOp::Ne) = (l, r, op) {
            if let Some(RefMod { start, length: None }) = &ident.refmod {
                let whole = Ident { refmod: None, ..ident.clone() };
                if let (Some(n), Some(t)) = (strict::const_int(start), self.text_of(st, &Operand::Ident { ident: whole }, 0)) {
                    let b: B = format!("(< (len {}) {})", t.s, n).into();
                    return if op == RelOp::Eq { b } else { smt::not(&b) };
                }
            }
        }
        if let (Some(a), Some(b)) = (self.expr(st, l), self.expr(st, r)) {
            // bring both to whole numbers; a divisor goes to the other side, on the side of zero it is
            let scale = a.scale.max(b.scale);
            let mut x = self.s.mul(&a.n, &T::int(pow10(scale - a.scale)));
            let mut y = self.s.mul(&b.n, &T::int(pow10(scale - b.scale)));
            match (&a.div, &b.div) {
                (None, None) => {}
                (Some(d), None) | (None, Some(d)) => {
                    let plus = smt::lt(&T::int(0), d);
                    let ad = abs(d);
                    let ad = self.s.keep("x", ad);
                    let (n, other) = if a.div.is_some() { (&mut x, &mut y) } else { (&mut y, &mut x) };
                    let t = smt::ite(&plus, n, &smt::neg(n));
                    *n = self.s.keep("x", t);
                    *other = self.s.mul(other, &ad);
                }
                _ => return self.unknown(st),
            }
            let (x, y) = (self.s.keep("x", x), self.s.keep("x", y));
            return match op {
                RelOp::Eq => smt::eq(&x, &y),
                RelOp::Ne => smt::not(&smt::eq(&x, &y)),
                RelOp::Lt => smt::lt(&x, &y),
                RelOp::Le => smt::le(&x, &y),
                RelOp::Gt => smt::lt(&y, &x),
                RelOp::Ge => smt::le(&y, &x),
            };
        }
        if let (Expr::Operand { operand: a }, Expr::Operand { operand: b }, RelOp::Eq | RelOp::Ne) = (l, r, op) {
            if let (Some(x), Some(y)) = (self.text_of(st, a, size), self.text_of(st, b, size)) {
                let e = smt::eq(&x, &y);
                return if op == RelOp::Eq { e } else { smt::not(&e) };
            }
        }
        self.unknown(st)
    }

    // ---- checks

    /// `bad` must be impossible here.
    fn must_not(&mut self, check: usize, st: &St, bad: &B) {
        if self.trial > 0 {
            return;
        }
        let b = smt::and(&st.pc, bad);
        let mut st = st.clone();
        let mut names = vec![];
        let mut terms = vec![];
        // the value of something that isn't a number says nothing
        if &*b != "false" && self.ins.checks[check].kind != "number" {
            for id in self.shown.clone() {
                let Some(i) = self.m.find(&id) else { continue };
                let name = match self.ins.contracts.values().flat_map(|c| &c.olds).find(|o| o.0.name == id.name) {
                    Some((_, x)) => format!("OLD {}", printer::ident(x)),
                    None => printer::ident(&id),
                };
                if name.contains("CPP-") || names.iter().any(|(n, _)| *n == crate::strict::plain(&name)) {
                    continue;
                }
                let name = crate::strict::plain(&name);
                match self.read(&mut st, i, &id) {
                    V::Num(t, _) => {
                        let Ty::Num(n) = &self.m.items[i].ty else { continue };
                        names.push((name, Some(n.scale)));
                        terms.push(t.s);
                    }
                    V::Text(t) => {
                        names.push((name, None));
                        terms.push(t.s);
                    }
                    _ => {}
                }
            }
        }
        let new = match self.s.can(&b, &terms) {
            Answer::Never => Verdict::Proved,
            Answer::Unknown => Verdict::Open(String::new()),
            Answer::Yes(vals) => {
                let mut with = vec![];
                for ((n, scale), v) in names.iter().zip(vals) {
                    match (scale, v.parse::<i128>()) {
                        (Some(s), Ok(v)) => {
                            let d = format!("{:0>w$}", v.unsigned_abs(), w = *s as usize + 1);
                            let (a, b) = d.split_at(d.len() - *s as usize);
                            with.push(format!("{} = {}{}{}{}", n, if v < 0 { "-" } else { "" }, a, if *s > 0 { "." } else { "" }, b));
                        }
                        (None, Ok(0)) => with.push(format!("{} = SPACES", n)),
                        (None, Ok(v)) if v > 0 && (v as usize) <= self.words.len() => with.push(format!("{} = \"{}\"", n, self.words[v as usize - 1])),
                        _ => {}
                    }
                }
                let mut t = with.join(", ");
                if !self.from.is_empty() {
                    t = if t.is_empty() { self.from.clone() } else { format!("{}, {}", t, self.from) };
                }
                if st.exact {
                    Verdict::Fails(t)
                } else {
                    Verdict::Open(t)
                }
            }
        };
        let old = &mut self.verdicts[check];
        *old = match (&*old, new) {
            (Verdict::Unreached, n) => n,
            (Verdict::Proved, n) => n,
            (Verdict::Open(_), n @ Verdict::Fails(_)) => n,
            (o, _) => o.clone(),
        };
    }

    fn show_from(&mut self, c: &Cond) {
        struct Names(Vec<Ident>);
        impl cobfront::visit::Visitor for Names {
            fn ident(&mut self, id: &Ident) {
                let mut id = id.clone();
                id.refmod = None;
                self.0.push(id);
            }
        }
        let mut n = Names(vec![]);
        cobfront::visit::cond(c, &mut n);
        self.shown = n.0;
        for id in self.shown.iter_mut() {
            if let Some((_, p)) = self.m.find_cond(id) {
                *id = p;
            }
        }
    }

    fn claim(&mut self, st: &mut St, c: &Claim) {
        if st.dead() {
            return;
        }
        let bad = self.cond(st, &c.bad);
        self.show_from(&c.bad);
        self.must_not(c.check, st, &bad);
        *st = self.assume(st, &smt::not(&bad));
    }

    // ---- statements

    fn list(&mut self, v: &[Statement], mut st: St, ex: &mut Exits) -> R<St> {
        for s in v {
            if st.dead() {
                break;
            }
            st = self.stmt(s, st, ex)?;
        }
        Ok(st)
    }

    fn branch(&mut self, b: &Branch, st: St, ex: &mut Exits, pos: Pos) -> R<St> {
        match b {
            Branch::Statements { body } => self.list(body, st, ex),
            Branch::NextSentence => Err((pos, "NEXT SENTENCE isn't analysed; use CONTINUE or END-IF".into())),
        }
    }

    fn target_items(&self, id: &Ident) -> Option<usize> {
        self.m.find(id).filter(|_| id.refmod.is_none())
    }

    /// (value in the target's scale, whether it fits), for a number or an edited item.
    fn fit(&mut self, st: &St, i: usize, v: &Val, round: bool) -> Option<(T, B)> {
        let (scale, lo, hi) = match &self.m.items[i].ty {
            // the sign is a check of its own: SIZE ERROR doesn't look at it
            Ty::Num(n) if !n.native => (n.scale, -n.hi, n.hi),
            Ty::Num(n) => (n.scale, n.lo.min(if n.lo == 0 { -n.hi } else { n.lo }), n.hi),
            Ty::Edited { int, scale, .. } => (*scale, 1 - pow10(int + scale), pow10(int + scale) - 1),
            _ => return None,
        };
        let q = self.to_scale(st, v, scale, round);
        let ok = smt::and(&smt::le(&T::int(lo), &q), &smt::le(&q, &T::int(hi)));
        Some((q, self.s.keep_b(ok)))
    }

    /// Store a value known to fit.
    fn store(&mut self, st: &mut St, i: usize, id: &Ident, q: T) {
        let v = match &self.m.items[i].ty {
            Ty::Num(n) => {
                let t = T { s: q.s, lo: Some(q.lo.unwrap_or(n.lo).max(n.lo)), hi: Some(q.hi.unwrap_or(n.hi).min(n.hi)) };
                V::Num(t, smt::yes())
            }
            _ => V::Unknown,
        };
        self.write(st, i, id, v);
    }

    fn assign(&mut self, st: &mut St, from: &Operand, to: &Ident) {
        let Some(i) = self.target_items(to) else { return self.havoc(st, to) };
        match self.m.items[i].ty.clone() {
            Ty::Num(_) => {
                let v = if self.m.is_number(from) { self.operand(st, from) } else { None };
                let fitted = v.and_then(|v| self.fit(st, i, &v, false));
                match fitted {
                    Some((q, ok)) => {
                        *st = self.assume(st, &ok);
                        self.store(st, i, to, q);
                    }
                    None => {
                        st.exact = false;
                        self.forget_overlaps(st, i);
                        if self.m.is_number(from) {
                            // some number, and the checks let it through
                            let (lo, hi) = self.range(i);
                            let t = self.s.fresh("n", lo, hi);
                            self.write(st, i, to, V::Num(t, smt::yes()));
                        } else {
                            self.any_here(st, i, to);
                        }
                    }
                }
            }
            Ty::Text => {
                let size = self.m.items[i].size;
                let t = if self.m.is_number(from) && !matches!(from, Operand::Figurative { .. }) { None } else { self.text_of(st, from, size) };
                match t {
                    Some(t) => {
                        // the check before this made sure nothing is cut off
                        let ok: B = match t.constant() {
                            Some(_) => smt::yes(),
                            None => format!("(<= (len {}) {})", t.s, size).into(),
                        };
                        *st = self.assume(st, &ok);
                        let cut = matches!(from, Operand::Literal { lit } if lit.value.trim_end().len() as u64 > size);
                        let v = if cut { V::Text(self.any_text(size)) } else { V::Text(t) };
                        self.write(st, i, to, v);
                    }
                    None => {
                        st.exact = false;
                        let v = V::Text(self.any_text(size));
                        self.write(st, i, to, v);
                    }
                }
            }
            Ty::Group => {
                if let Operand::Ident { ident } = from {
                    if let Some(f) = self.m.find(ident).filter(|_| ident.refmod.is_none()) {
                        if self.m.same_layout(f, i) {
                            for (a, b) in self.m.leaves(f).into_iter().zip(self.m.leaves(i)) {
                                let (da, db) = (self.m.items[a].dims.len(), self.m.items[b].dims.len());
                                if da == 0 && db == 0 || da == ident.subscripts.len() && db == to.subscripts.len() {
                                    let v = self.read(st, a, ident);
                                    if matches!(v, V::Unknown) && !matches!(self.m.items[b].ty, Ty::Num(_) | Ty::Text) {
                                        continue;
                                    }
                                    self.write(st, b, to, v);
                                } else if ident.subscripts.is_empty() && to.subscripts.is_empty() {
                                    let v = st.v[a].clone();
                                    let v = match (v, self.m.untrusted.contains(&b)) {
                                        (V::Table(t, None), true) => V::Table(t, Some("((as const (Array Int Bool)) true)".into())),
                                        (v, _) => v,
                                    };
                                    self.forget_overlaps(st, b);
                                    self.set(st, b, v);
                                } else {
                                    st.exact = false;
                                    self.forget(st, b, true);
                                }
                            }
                            return;
                        }
                    }
                }
                st.exact = false;
                self.havoc(st, to);
            }
            _ => self.forget_overlaps(st, i),
        }
    }

    fn stmt(&mut self, s: &Statement, mut st: St, ex: &mut Exits) -> R<St> {
        self.steps += 1;
        if self.steps > 100_000 || self.s.queries > 20_000 {
            return Err((s.pos, "the program is too big to follow as one piece; give its larger paragraphs REQUIRES and ENSURES".into()));
        }
        let pos = s.pos;
        if let Some((k, n)) = marker(&s.stmt) {
            return match k.as_str() {
                "FAIL" => {
                    self.must_not(n.parse().unwrap(), &st, &smt::yes());
                    st.pc = smt::no();
                    Ok(st)
                }
                "LOOP" => Ok(st),
                _ => Err((pos, "a program with goroutines or channels isn't analysed yet".into())),
            };
        }
        if let Some(a) = arith(&s.stmt) {
            return self.arith(s, a, st, ex);
        }
        match &s.stmt {
            Stmt::Move { from, to, corresponding: false } => {
                if strict::unclear(&s.stmt) {
                    st.exact = false;
                    to.iter().for_each(|t| self.havoc(&mut st, t));
                    return Ok(st);
                }
                for t in to {
                    self.assign(&mut st, from, t);
                }
                Ok(st)
            }
            Stmt::If { cond, then, otherwise } => {
                let c = self.cond(&mut st, cond);
                let (a, b) = (self.assume(&st, &c), self.assume(&st, &smt::not(&c)));
                if let Branch::Statements { body } = then {
                    if let (1, Some(("FAIL", n))) = (body.len(), marker(&body[0].stmt).as_ref().map(|(k, n)| (k.as_str(), n))) {
                        self.show_from(cond);
                        self.must_not(n.parse().unwrap(), &st, &c);
                        return Ok(b);
                    }
                }
                let a = if a.dead() { a } else { self.branch(then, a, ex, pos)? };
                let b = match otherwise {
                    Some(o) if !b.dead() => self.branch(o, b, ex, pos)?,
                    _ => b,
                };
                Ok(self.merge(vec![a, b], &st))
            }
            Stmt::Evaluate { subjects, whens, other } => {
                let mut out = vec![];
                let mut rest = st.clone();
                for w in whens {
                    let mut c = smt::no();
                    for objs in &w.conditions {
                        let x = match when_cond(subjects, objs) {
                            Some(c) => self.cond(&mut rest, &c),
                            None => smt::yes(),
                        };
                        c = smt::or(&c, &x);
                    }
                    let c = self.s.keep_b(c);
                    let a = self.assume(&rest, &c);
                    if !a.dead() {
                        out.push(self.list(&w.body, a, ex)?);
                    }
                    rest = self.assume(&rest, &smt::not(&c));
                }
                if let Some(o) = other {
                    self.shown = subjects
                        .iter()
                        .filter_map(|s| match s {
                            EvalSubject::Expr { expr: Expr::Operand { operand: Operand::Ident { ident } } } => Some(ident.clone()),
                            _ => None,
                        })
                        .collect();
                    if let Some((_, n)) = o.first().and_then(|s| marker(&s.stmt)) {
                        self.shown = self.ins.checks[n.parse::<usize>().unwrap_or(0)].shown.clone();
                    }
                    if !rest.dead() {
                        rest = self.list(o, rest, ex)?;
                    }
                }
                out.push(rest);
                Ok(self.merge(out, &st))
            }
            Stmt::Perform { .. } => {
                let st = self.perform(s, st)?;
                ex.para.append(&mut self.left.para);
                ex.section.append(&mut self.left.section);
                ex.gotos.append(&mut self.left.gotos);
                Ok(st)
            }
            Stmt::Exit { kind } => {
                let mut dead = st.clone();
                dead.pc = smt::no();
                match kind {
                    ExitKind::Plain => return Ok(st),
                    ExitKind::Perform { cycle: true } => ex.cycles.push(st),
                    ExitKind::Perform { cycle: false } => ex.breaks.push(st),
                    ExitKind::Paragraph => ex.para.push(st),
                    ExitKind::Section => ex.section.push(st),
                    ExitKind::Program { .. } => {
                        // the main program goes on after it
                        self.leave(&st);
                        return Ok(st);
                    }
                    ExitKind::Function => self.leave(&st),
                }
                Ok(dead)
            }
            Stmt::GoBack { .. } | Stmt::Stop { kind: StopKind::Run { .. } } => {
                self.leave(&st);
                st.pc = smt::no();
                Ok(st)
            }
            Stmt::GoTo { targets, depending } => {
                if let (Some(d), n) = (depending, targets.len()) {
                    let v = self.operand(&mut st, &Operand::Ident { ident: d.clone() });
                    let mut rest = st.clone();
                    for (k, t) in targets.iter().enumerate() {
                        let c = match &v {
                            Some(v) if v.scale == 0 => smt::eq(&v.n, &T::int(k as i128 + 1)),
                            _ => self.unknown(&mut rest),
                        };
                        let a = self.assume(&rest, &c);
                        ex.gotos.push((t.clone(), a, pos));
                        rest = self.assume(&rest, &smt::not(&c));
                    }
                    let _ = n;
                    return Ok(rest);
                }
                let mut dead = st.clone();
                dead.pc = smt::no();
                ex.gotos.push((targets[0].clone(), st, pos));
                Ok(dead)
            }
            Stmt::Initialize { targets, with_filler, to_value, replacing, to_default } => {
                for t in targets {
                    // back to every VALUE, which is how a PERFORMed ROUTINE begins
                    let all = *with_filler && *to_default && to_value.as_deref() == Some("ALL") && replacing.is_empty();
                    if let Some(i) = self.m.find(t).filter(|_| all && t.refmod.is_none() && t.subscripts.is_empty()) {
                        for l in self.m.leaves(i) {
                            self.forget_overlaps(&mut st, l);
                            match self.first_value(l) {
                                Some(v) => self.set(&mut st, l, v),
                                None => {
                                    st.exact = false;
                                    self.forget(&mut st, l, true);
                                }
                            }
                        }
                        continue;
                    }
                    let i = self.m.find(t).filter(|_| t.refmod.is_none() && !with_filler && to_value.is_none() && replacing.is_empty());
                    let Some(i) = i else {
                        st.exact = false;
                        self.havoc(&mut st, t);
                        continue;
                    };
                    let leaves = self.m.leaves(i);
                    for &l in &leaves {
                        let it = &self.m.items[l];
                        let named = it.name.is_some() || leaves.len() == 1;
                        if !named || self.m.overlaps[l].iter().any(|o| leaves.contains(o)) {
                            self.forget_overlaps(&mut st, l);
                            self.forget(&mut st, l, true);
                            continue;
                        }
                        let blank = match it.ty {
                            Ty::Num(_) => V::Num(T::int(0), smt::yes()),
                            Ty::Text => V::Text(T::int(0)),
                            _ => {
                                self.forget_overlaps(&mut st, l);
                                continue;
                            }
                        };
                        if t.subscripts.len() == it.dims.len() {
                            self.write(&mut st, l, t, blank);
                        } else if t.subscripts.is_empty() {
                            self.forget_overlaps(&mut st, l);
                            let ok = self.m.untrusted.contains(&l).then(|| "((as const (Array Int Bool)) true)".into());
                            self.set(&mut st, l, V::Table("((as const (Array Int Int)) 0)".into(), ok));
                        } else {
                            self.forget_overlaps(&mut st, l);
                            self.forget(&mut st, l, true);
                        }
                    }
                }
                Ok(st)
            }
            Stmt::Set { targets, action } => {
                for t in targets {
                    let Operand::Ident { ident } = t else { continue };
                    match action {
                        SetAction::ToTrue => {
                            let Some((c, p)) = self.m.find_cond(ident) else {
                                self.havoc(&mut st, ident);
                                continue;
                            };
                            let op = match c.values.first().map(|v| v.from.clone()) {
                                Some(Value::Literal { lit }) => Operand::Literal { lit },
                                Some(Value::Figurative { fig, .. }) => Operand::Figurative { fig },
                                Some(Value::AllLiteral { lit }) => Operand::AllLiteral { lit },
                                None => continue,
                            };
                            self.assign(&mut st, &op, &p);
                        }
                        SetAction::To { value } if self.m.is_number(value) => self.assign(&mut st, value, ident),
                        SetAction::UpBy { value } | SetAction::DownBy { value } => {
                            let op = if matches!(action, SetAction::UpBy { .. }) { BinOp::Add } else { BinOp::Sub };
                            let e = bin(op, op_expr(t), op_expr(value));
                            let v = self.expr(&mut st, &e);
                            match (v, self.m.find(ident)) {
                                (Some(v), Some(i)) => {
                                    if let Some((q, ok)) = self.fit(&st, i, &v, false) {
                                        st = self.assume(&st, &ok);
                                        self.store(&mut st, i, ident, q);
                                    } else {
                                        self.havoc(&mut st, ident);
                                    }
                                }
                                _ => self.havoc(&mut st, ident),
                            }
                        }
                        _ => {
                            for (id, _) in self.m.writes(&s.stmt) {
                                self.havoc(&mut st, &id);
                            }
                        }
                    }
                }
                Ok(st)
            }
            Stmt::Search { table, at_end, whens, .. } => {
                let max = self.m.find(table).and_then(|t| self.m.items[t].dims.last().map(|d| d.0)).unwrap_or(1);
                for (id, _) in self.m.writes(&s.stmt) {
                    self.havoc(&mut st, &id);
                }
                st.exact = false;
                let mut out = vec![];
                // ways that are merged have to exclude each other
                let nothing = self.s.declare("end", "Bool");
                let none = self.assume(&st, &nothing);
                st = self.assume(&st, &smt::not(&nothing));
                let end = match at_end {
                    Some(b) => self.list(b, none, ex)?,
                    None => none,
                };
                out.push(end);
                // some entry, inside the table
                for (id, _) in self.m.writes(&s.stmt) {
                    if let Some(Val { n, scale: 0, div: None }) = self.operand(&mut st, &Operand::Ident { ident: id }) {
                        let c = smt::and(&smt::le(&T::int(1), &n), &smt::le(&n, &T::int(max as i128)));
                        st = self.assume(&st, &c);
                    }
                }
                for w in whens {
                    let c = self.cond(&mut st, &w.cond);
                    let a = self.assume(&st, &c);
                    st = self.assume(&st, &smt::not(&c));
                    match &w.body {
                        Some(b) => out.push(self.list(b, a, ex)?),
                        None => return Err((pos, "NEXT SENTENCE isn't analysed; use CONTINUE".into())),
                    }
                }
                Ok(self.merge(out, &st))
            }
            Stmt::Sort { input, output, .. } => {
                if let SortInput::Procedure { target } = input {
                    st = self.range_of(target, st, pos)?;
                }
                self.other(s, st, ex).and_then(|st| match output {
                    SortOutput::Procedure { target } => self.range_of(target, st, pos),
                    _ => Ok(st),
                })
            }
            Stmt::Merge { output: SortOutput::Procedure { target }, .. } => {
                let st = self.other(s, st, ex)?;
                self.range_of(target, st, pos)
            }
            Stmt::Alter { .. } | Stmt::Entry { .. } | Stmt::Exec { .. } | Stmt::NextSentence | Stmt::Unparsed { .. } => {
                Err((pos, format!("{} isn't analysed", printer::statement(s, 0).split_whitespace().take(2).collect::<Vec<_>>().join(" "))))
            }
            _ => self.other(s, st, ex),
        }
    }

    /// Any other statement: what it writes becomes anything, and any of its phrases may run.
    fn other(&mut self, s: &Statement, mut st: St, ex: &mut Exits) -> R<St> {
        let input = matches!(s.stmt, Stmt::Accept { .. } | Stmt::Read { .. } | Stmt::Display { .. } | Stmt::Open { .. } | Stmt::Close { .. } | Stmt::Continue);
        if !input {
            st.exact = false;
        }
        for (id, _) in self.m.writes(&s.stmt) {
            self.havoc(&mut st, &id);
        }
        self.shown.clear();
        let bodies = children(&s.stmt);
        if bodies.is_empty() {
            return Ok(st);
        }
        let mut out = vec![];
        let mut rest = st.clone();
        for b in bodies {
            let u = self.s.declare("u", "Bool");
            let a = self.assume(&rest, &u);
            out.push(self.list(b, a, ex)?);
            rest = self.assume(&rest, &smt::not(&u));
        }
        out.push(rest);
        Ok(self.merge(out, &st))
    }

    fn arith(&mut self, s: &Statement, a: Arith, st0: St, ex: &mut Exits) -> R<St> {
        let mut st = st0;
        let handlers: Vec<&Handler> = match &s.stmt {
            Stmt::Add { handlers, .. }
            | Stmt::Subtract { handlers, .. }
            | Stmt::Multiply { handlers, .. }
            | Stmt::Divide { handlers, .. }
            | Stmt::Compute { handlers, .. } => handlers.iter().collect(),
            _ => vec![],
        };
        let start = st.clone();
        let mut all_fit = smt::yes();
        let clear = !strict::unclear(&s.stmt);
        for (t, e) in &a.sets {
            let mut from = start.clone();
            let v = if clear { self.expr(&mut from, e) } else { None };
            st.exact &= from.exact;
            let mode = t.rounded.as_ref().map(|r| r.mode.clone().unwrap_or_default());
            let round = match mode.as_deref() {
                None | Some("TRUNCATION") => Some(false),
                Some("") | Some("NEAREST-AWAY-FROM-ZERO") => Some(true),
                _ => None,
            };
            let item = self.target_items(&t.ident);
            let fitted = match (v, round, item) {
                (Some(v), Some(r), Some(i)) => self.fit(&start, i, &v, r),
                _ => None,
            };
            match (fitted, item) {
                (Some((q, ok)), Some(i)) => {
                    let mut yes = self.assume(&st, &ok);
                    self.store(&mut yes, i, &t.ident, q);
                    let no = self.assume(&st, &smt::not(&ok));
                    st = self.merge(vec![yes, no], &start);
                    all_fit = smt::and(&all_fit, &ok);
                }
                (_, Some(i)) => {
                    st.exact = false;
                    let u = self.s.declare("u", "Bool");
                    all_fit = smt::and(&all_fit, &u);
                    if let Ty::Num(n) = self.m.items[i].ty.clone() {
                        let x = self.s.fresh("n", n.lo, n.hi);
                        // after a SIZE ERROR it keeps what it had, a number or not
                        let had = if self.m.untrusted.contains(&i) { self.s.declare("had", "Bool") } else { smt::yes() };
                        self.write(&mut st, i, &t.ident, V::Num(x, smt::or(&u, &had)));
                    } else {
                        self.havoc(&mut st, &t.ident);
                    }
                }
                (_, None) => {
                    st.exact = false;
                    let u = self.s.declare("u", "Bool");
                    all_fit = smt::and(&all_fit, &u);
                    self.havoc(&mut st, &t.ident);
                }
            }
        }
        if let Some((r, n, d)) = &a.remainder {
            // dividend - quotient * divisor, with the quotient as its item keeps it
            let mut from = start.clone();
            let parts = (self.expr(&mut from, n), self.expr(&mut from, d), a.sets.first().and_then(|(t, e)| Some((self.target_items(&t.ident)?, self.expr(&mut from, e)?))));
            let mut done = false;
            if let ((Some(n), Some(d), Some((qi, qv))), Some(ri), true) = (parts, self.target_items(r), clear) {
                if let Ty::Num(qn) = self.m.items[qi].ty.clone() {
                    let q = self.to_scale(&start, &qv, qn.scale, false);
                    let p = self.s.mul(&q, &d.n);
                    let ps = qn.scale + d.scale;
                    let scale = ps.max(n.scale);
                    let x = self.s.mul(&n.n, &T::int(pow10(scale - n.scale)));
                    let y = self.s.mul(&p, &T::int(pow10(scale - ps)));
                    let v = Val { n: smt::sub(&x, &y), scale, div: None };
                    if let Some((q, ok)) = self.fit(&start, ri, &v, false) {
                        let mut yes = self.assume(&st, &ok);
                        self.store(&mut yes, ri, r, q);
                        let no = self.assume(&st, &smt::not(&ok));
                        st = self.merge(vec![yes, no], &start);
                        all_fit = smt::and(&all_fit, &ok);
                        done = true;
                    }
                }
            }
            if !done {
                st.exact = false;
                let u = self.s.declare("u", "Bool");
                all_fit = smt::and(&all_fit, &u);
                if let Some(Ty::Num(n)) = self.target_items(r).map(|i| self.m.items[i].ty.clone()) {
                    let x = self.s.fresh("n", n.lo, n.hi);
                    self.write(&mut st, self.m.find(r).unwrap(), r, V::Num(x, smt::yes()));
                } else {
                    self.havoc(&mut st, r);
                }
            }
        }
        let all_fit = self.s.keep_b(all_fit);
        let mut good = self.assume(&st, &all_fit);
        let mut bad = self.assume(&st, &smt::not(&all_fit));
        for h in handlers {
            if h.not {
                if !good.dead() {
                    good = self.list(&h.body, good, ex)?;
                }
            } else if !bad.dead() {
                struct Names(Vec<Ident>);
                impl cobfront::visit::Visitor for Names {
                    fn ident(&mut self, id: &Ident) {
                        self.0.push(id.clone());
                    }
                }
                let mut n = Names(vec![]);
                a.sets.iter().for_each(|(_, e)| cobfront::visit::expr(e, &mut n));
                self.shown = n.0;
                bad = self.list(&h.body, bad, ex)?;
            } else if let (false, [one]) = (start.dead(), h.body.as_slice()) {
                if let Some(("FAIL", k)) = crate::lower::marker(&one.stmt).as_ref().map(|(k, n)| (k.as_str(), n)) {
                    self.must_not(k.parse().unwrap(), &start, &smt::no());
                }
            }
        }
        Ok(self.merge(vec![good, bad], &start))
    }

    /// Leaving the program: its ENSURES has to hold.
    fn leave(&mut self, st: &St) {
        if let Some(c) = self.program.clone() {
            let mut st = st.clone();
            for e in &c.ensures {
                self.claim(&mut st, e);
            }
        }
    }

    // ---- PERFORM

    fn range_of(&mut self, t: &PerformTarget, st: St, pos: Pos) -> R<St> {
        match perform_range(self.paras, t) {
            Some((a, b)) => self.range_run(a, b, st, pos),
            None => Err((pos, format!("PERFORM {}: which paragraph that is isn't clear", t.from))),
        }
    }

    fn range_run(&mut self, a: usize, b: usize, st: St, pos: Pos) -> R<St> {
        if self.calls.iter().any(|&c| (a..=b).contains(&c)) && self.calls.last().is_some() {
            return Err((pos, format!("{} is performed while it is still running", self.paras[a].name)));
        }
        let mut waiting: HashMap<usize, Vec<St>> = HashMap::new();
        let mut cur = st.clone();
        for p in a..=b {
            let mut all = waiting.remove(&p).unwrap_or_default();
            all.push(cur);
            cur = self.merge(all, &st);
            if cur.dead() {
                continue;
            }
            if let Some(c) = self.ins.contracts.get(&p) {
                if !(p == 0 && self.paras[0].name.is_empty()) {
                    cur = self.contract(p, c, cur);
                    continue;
                }
            }
            self.calls.push(p);
            let mut ex = Exits::default();
            let paras = self.paras;
            let r = self.list(&paras[p].body, cur, &mut ex)?;
            self.calls.pop();
            ex.para.push(r);
            cur = self.merge(ex.para, &st);
            let mut jump = |to: usize, s: St, pos: Pos, name: &str| -> R<()> {
                if to <= p || to > b + 1 {
                    return Err((pos, format!("GO TO {} goes back, or out of what was performed; that isn't analysed, so write it as a PERFORM", name)));
                }
                waiting.entry(to).or_default().push(s);
                Ok(())
            };
            for (n, s, pos) in ex.gotos {
                if s.dead() {
                    continue;
                }
                let t = perform_range(self.paras, &PerformTarget { from: n.clone(), thru: None });
                match t {
                    Some((to, _)) if to <= b => jump(to, s, pos, &n)?,
                    _ => jump(0, s, pos, &n)?,
                }
            }
            for s in ex.section {
                let sec = &self.paras[p].section;
                let to = (p..self.paras.len()).find(|&k| self.paras[k].section != *sec).unwrap_or(self.paras.len());
                jump(to.min(b + 1), s, pos, "the end of the section")?;
            }
        }
        let mut all = waiting.remove(&(b + 1)).unwrap_or_default();
        all.push(cur);
        Ok(self.merge(all, &st))
    }

    /// A PERFORM of a paragraph with a contract: all that is known afterwards is its ENSURES.
    fn contract(&mut self, p: usize, c: &Contract, mut st: St) -> St {
        for r in &c.requires {
            self.claim(&mut st, r);
        }
        self.olds(c, &mut st);
        let mut w = BTreeSet::new();
        all_writes(self.m, self.paras, &self.paras[p].body, &mut HashSet::from([p]), &mut w);
        for i in w {
            self.forget(&mut st, i, true);
        }
        for e in &c.ensures {
            let bad = self.cond(&mut st, &e.bad);
            st = self.assume(&st, &smt::not(&bad));
        }
        st.exact = false;
        st
    }

    fn olds(&mut self, c: &Contract, st: &mut St) {
        for (o, x) in &c.olds {
            self.assign(st, &Operand::Ident { ident: x.clone() }, o);
        }
    }

    fn perform(&mut self, s: &Statement, mut st: St) -> R<St> {
        let Stmt::Perform { target, kind, body } = &s.stmt else { unreachable!() };
        let pos = s.pos;
        let (a, b) = match target {
            Some(t) => perform_range(self.paras, t).ok_or((pos, format!("PERFORM {}: which paragraph that is isn't clear", t.from)))?,
            None => (0, 0),
        };
        let mk = || match body {
            Some(b) => Body::Inline(b),
            None => Body::Range(a, b),
        };
        let info = body
            .as_ref()
            .and_then(|b| b.first())
            .and_then(|s| marker(&s.stmt))
            .filter(|m| m.0 == "LOOP")
            .map(|m| &self.ins.loops[m.1.parse::<usize>().unwrap()]);
        match kind {
            PerformKind::Once => {
                let mut breaks = vec![];
                let r = self.body(&mk(), st.clone(), &mut breaks, pos)?;
                breaks.push(r);
                Ok(self.merge(breaks, &st))
            }
            PerformKind::Times { count } => {
                let v = self.operand(&mut st, count);
                let n = match v {
                    Some(Val { n, scale: 0, div: None }) => n,
                    _ => {
                        st.exact = false;
                        self.s.fresh("n", 0, 1 << 60)
                    }
                };
                self.run_loop(st, LoopSpec { pos, until: Until::Times(n), after: false, step: None, body: mk(), info })
            }
            PerformKind::Until { test_after, cond } => {
                let until = if *cond == strict::never() { Until::Never } else { Until::Cond(cond) };
                self.run_loop(st, LoopSpec { pos, until, after: *test_after, step: None, body: mk(), info })
            }
            PerformKind::Forever => self.run_loop(st, LoopSpec { pos, until: Until::Never, after: false, step: None, body: mk(), info }),
            PerformKind::Varying { test_after, clauses } => {
                // every counter starts before the first test
                for c in clauses {
                    self.start(&mut st, c);
                }
                let inner = mk();
                let mut breaks = vec![];
                let r = self.varying(st.clone(), clauses, &inner, *test_after, info, pos, &mut breaks)?;
                breaks.push(r);
                Ok(self.merge(breaks, &st))
            }
        }
    }

    fn start(&mut self, st: &mut St, c: &VaryingClause) {
        match &c.from {
            Expr::Operand { operand } => self.assign(st, operand, &c.var),
            e => {
                let v = self.expr(st, e);
                let i = self.m.find(&c.var);
                match v.zip(i).and_then(|(v, i)| Some((self.fit(st, i, &v, false)?, i))) {
                    Some(((q, ok), i)) => {
                        // nothing checked that it fits
                        let mut yes = self.assume(st, &ok);
                        self.store(&mut yes, i, &c.var, q);
                        let mut no = self.assume(st, &smt::not(&ok));
                        self.havoc(&mut no, &c.var);
                        *st = self.merge(vec![yes, no], st);
                    }
                    None => {
                        st.exact = false;
                        self.havoc(st, &c.var)
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn varying(&mut self, st: St, clauses: &[VaryingClause], body: &Body, after: bool, info: Option<&strict::Loop>, pos: Pos, breaks: &mut Vec<St>) -> R<St> {
        let c = &clauses[0];
        let until = if c.until == strict::never() { Until::Never } else { Until::Cond(&c.until) };
        let b = match body {
            Body::Inline(b) => Body::Inline(b),
            Body::Range(a, b) => Body::Range(*a, *b),
            Body::Inner(..) => unreachable!(),
        };
        let b = if clauses.len() > 1 { Body::Inner(&clauses[1..], &b, after) } else { b };
        self.loop_with(st, &LoopSpec { pos, until, after, step: Some(c), body: b, info }, breaks)
    }

    /// The body once: the state after it, cycles included.
    fn body(&mut self, b: &Body, st: St, breaks: &mut Vec<St>, pos: Pos) -> R<St> {
        match b {
            Body::Range(x, y) => self.range_run(*x, *y, st, pos),
            Body::Inner(clauses, inner, after) => {
                let r = self.varying(st, clauses, inner, *after, None, pos, breaks)?;
                // the inner counters start again before the outer one steps
                let mut r = r;
                for c in clauses.iter() {
                    self.start(&mut r, c);
                }
                Ok(r)
            }
            Body::Inline(v) => {
                let mut ex = Exits::default();
                let r = self.list(v, st.clone(), &mut ex)?;
                Ok(self.finish(ex, r, &st, breaks))
            }
        }
    }

    fn run_loop(&mut self, st: St, l: LoopSpec) -> R<St> {
        let mut breaks = vec![];
        let r = self.loop_with(st.clone(), &l, &mut breaks)?;
        breaks.push(r);
        Ok(self.merge(breaks, &st))
    }
}

/// Relations between an item and something else, anywhere in a condition.
fn relations(c: &Cond, f: &mut dyn FnMut(&Ident, RelOp, &Expr)) {
    match c {
        Cond::And { left, right } | Cond::Or { left, right } => {
            relations(left, f);
            relations(right, f);
        }
        Cond::Not { cond } => relations(cond, f),
        Cond::Relation { left, op, right } => {
            let flip = |o: RelOp| match o {
                RelOp::Lt => RelOp::Gt,
                RelOp::Le => RelOp::Ge,
                RelOp::Gt => RelOp::Lt,
                RelOp::Ge => RelOp::Le,
                o => o,
            };
            if let Expr::Operand { operand: Operand::Ident { ident } } = left {
                f(ident, *op, right);
            }
            if let Expr::Operand { operand: Operand::Ident { ident } } = right {
                f(ident, flip(*op), left);
            }
        }
        _ => {}
    }
}

impl<'a> Exec<'a> {
    /// The statements a loop's body runs, PERFORMed ones too. `nested`: inside a loop in it.
    fn reach<'s>(&self, v: &'s [Statement], nested: bool, seen: &mut HashSet<usize>, f: &mut dyn FnMut(&Statement, bool))
    where
        'a: 's,
    {
        for s in v {
            f(s, nested);
            let mut inner = nested;
            if let Stmt::Perform { target, kind, .. } = &s.stmt {
                inner |= !matches!(kind, PerformKind::Once);
                if let Some((a, b)) = target.as_ref().and_then(|t| perform_range(self.paras, t)) {
                    for p in a..=b {
                        if seen.insert(p) {
                            let paras = self.paras;
                            self.reach(&paras[p].body, inner, seen, f);
                            seen.remove(&p);
                        }
                    }
                }
            }
            for b in children(&s.stmt) {
                self.reach(b, inner, seen, f);
            }
        }
    }

    fn scalar(&self, id: &Ident) -> Option<(usize, u32)> {
        let i = self.m.find(id)?;
        match &self.m.items[i].ty {
            Ty::Num(n) if self.m.items[i].dims.is_empty() && id.refmod.is_none() => Some((i, n.scale)),
            _ => None,
        }
    }

    fn guesses(&mut self, st: &St, l: &LoopSpec, w: &BTreeSet<usize>, head: &St) -> (Vec<Guess>, Rounds) {
        let mut g = vec![];
        let now = |i: usize| match &st.v[i] {
            V::Num(t, _) => Some(t.clone()),
            _ => None,
        };
        for &i in w {
            if let (Ty::Num(n), Some(t)) = (&self.m.items[i].ty, now(i)) {
                if self.m.untrusted.contains(&i) {
                    g.push(Guess::Number(i));
                }
                g.push(Guess::AtLeast(i, t.clone()));
                g.push(Guess::AtMost(i, t));
                if n.lo < 0 {
                    g.push(Guess::AtLeast(i, T::int(0)));
                }
            }
        }
        // what the body adds to each item, and the numbers it compares with
        let mut adds: HashMap<usize, Option<[i128; 4]>> = HashMap::new();
        let mut ones: Vec<usize> = vec![];
        let mut consts: Vec<(usize, i128)> = vec![];
        // so are the limits that contracts talk about
        for c in self.ins.contracts.values().flat_map(|c| c.requires.iter().chain(&c.ensures)) {
            relations(&c.bad, &mut |id, _, e| {
                if let (Some((i, scale)), Some(k)) = (self.scalar(id), strict::const_int(e)) {
                    consts.extend(k.checked_mul(pow10(scale)).filter(|_| w.contains(&i)).map(|k| (i, k)));
                }
            });
        }
        let mut found: Vec<(Statement, bool)> = vec![];
        let paras = self.paras;
        let mut seen = HashSet::new();
        let mut take = |s: &Statement, n: bool| {
            found.push((crate::lower::shallow(s), n));
        };
        match &l.body {
            Body::Inline(v) => self.reach(v, false, &mut seen, &mut take),
            Body::Range(a, b) => (*a..=*b).for_each(|p| self.reach(&paras[p].body, false, &mut seen, &mut take)),
            Body::Inner(_, b, _) => match b {
                Body::Inline(v) => self.reach(v, true, &mut seen, &mut take),
                Body::Range(a, b) => (*a..=*b).for_each(|p| self.reach(&paras[p].body, true, &mut seen, &mut take)),
                _ => {}
            },
        }
        for (s, nested) in &found {
            let conds: Vec<&Cond> = match &s.stmt {
                Stmt::If { cond, .. } => vec![cond],
                Stmt::Perform { kind: PerformKind::Until { cond, .. }, .. } => vec![cond],
                Stmt::Perform { kind: PerformKind::Varying { clauses, .. }, .. } => clauses.iter().map(|c| &c.until).collect(),
                _ => vec![],
            };
            for c in conds {
                relations(c, &mut |id, _, e| {
                    if let (Some((i, scale)), Some(k)) = (self.scalar(id), strict::const_int(e)) {
                        if let Some(k) = k.checked_mul(pow10(scale)).filter(|_| w.contains(&i)) {
                            consts.push((i, k));
                        }
                    }
                });
            }
            let writes = self.m.writes(&s.stmt);
            let sets = arith(&s.stmt);
            for (id, _) in writes {
                let Some((i, scale)) = self.scalar(&id) else { continue };
                let me = op_expr(&Operand::Ident { ident: id.clone() });
                let step = sets.as_ref().filter(|_| !nested).and_then(|a| a.sets.iter().find(|(t, _)| t.ident == id)).and_then(|(_, e)| match e {
                    Expr::Binary { op: BinOp::Add, left, right } if **left == me => Some((*right.clone(), 1)),
                    Expr::Binary { op: BinOp::Add, left, right } if **right == me => Some((*left.clone(), 1)),
                    Expr::Binary { op: BinOp::Sub, left, right } if **left == me => Some((*right.clone(), -1)),
                    _ => None,
                });
                let bounds = step.and_then(|(e, sign)| {
                    let v = self.expr(&mut head.clone(), &e)?;
                    if v.div.is_some() || v.scale > scale {
                        return None;
                    }
                    let up = pow10(scale - v.scale);
                    let (a, b) = (v.n.lo?.checked_mul(up)?, v.n.hi?.checked_mul(up)?);
                    Some(if sign > 0 { (a, b) } else { (-b, -a) })
                });
                if bounds == Some((1, 1)) && scale == 0 {
                    ones.push(i);
                }
                let e = adds.entry(i).or_insert(Some([0; 4]));
                // when any of them may be skipped, and when all of them always run
                *e = e.zip(bounds).and_then(|([a, b, x, y], (c, d))| {
                    Some([a.checked_add(c.min(0))?, b.checked_add(d.max(0))?, x.checked_add(c)?, y.checked_add(d)?])
                });
            }
        }
        consts.sort();
        consts.dedup();
        for (i, k) in consts {
            for t in [k - 1, k, k + 1] {
                g.push(Guess::AtMost(i, T::int(t)));
            }
            g.push(Guess::AtLeast(i, T::int(k)));
        }
        // the loop's own limit
        let written = l.info.and_then(|i| i.was.as_ref()).map(|w| &w.1);
        let until: Option<&Cond> = match (written, &l.until) {
            (Some(PerformKind::Until { cond, .. }), _) => Some(cond),
            (Some(PerformKind::Varying { clauses, .. }), _) => Some(&clauses[0].until),
            (_, Until::Cond(c)) => Some(c),
            _ => None,
        };
        let by = match l.step {
            Some(c) => strict::const_int(&c.by),
            None => Some(1),
        };
        if let (Some(c), Some(by)) = (until, by) {
            relations(c, &mut |id, op, e| {
                let Some((i, 0)) = self.scalar(id).filter(|(i, _)| w.contains(i)) else { return };
                match op {
                    RelOp::Gt if by > 0 => g.push(Guess::Limit(i, e.clone(), by, true)),
                    RelOp::Ge if by > 0 => g.push(Guess::Limit(i, e.clone(), by - 1, true)),
                    RelOp::Eq | RelOp::Ne => {
                        g.push(Guess::Limit(i, e.clone(), 0, true));
                        g.push(Guess::Limit(i, e.clone(), 0, false));
                    }
                    RelOp::Lt if by < 0 => g.push(Guess::Limit(i, e.clone(), by, false)),
                    RelOp::Le if by < 0 => g.push(Guess::Limit(i, e.clone(), by + 1, false)),
                    _ => {}
                }
            });
        }
        // totals against the number of rounds
        let own = l.step.filter(|_| by == Some(1)).and_then(|c| self.scalar(&c.var)).filter(|x| x.1 == 0).map(|x| x.0);
        let rounds = match (&l.until, own) {
            (Until::Times(_), _) => Rounds::Hidden,
            (_, Some(i)) if !adds.contains_key(&i) => now(i).map(|t| Rounds::Item(i, t)).unwrap_or(Rounds::None),
            _ => Rounds::None,
        };
        ones.sort();
        ones.dedup();
        let first = match &rounds {
            Rounds::Item(i, _) => Some(*i),
            _ => ones.first().copied(),
        };
        for &o in &ones {
            if let (Some(f), Some(a), Some(b)) = (first.filter(|f| *f != o), now(o), first.and_then(now)) {
                g.push(Guess::Together(o, a, f, b));
            }
        }
        let rounds = match (rounds, ones.first()) {
            (Rounds::None, Some(&i)) => now(i).map(|t| Rounds::Item(i, t)).unwrap_or(Rounds::None),
            (r, _) => r,
        };
        if !matches!(rounds, Rounds::None) {
            let mut v: Vec<_> = adds.into_iter().filter_map(|(i, b)| Some((i, b?))).collect();
            v.sort();
            for (i, [lo, hi, x, y]) in v {
                if let Some(t) = now(i).filter(|_| !matches!(rounds, Rounds::Item(j, _) if i == j)) {
                    if (x, y) != (lo, hi) {
                        g.push(Guess::Rate(i, t.clone(), x, y));
                    }
                    g.push(Guess::Rate(i, t, lo, hi));
                }
            }
        }
        if let Some(info) = l.info {
            g.extend((0..info.invariants.len()).map(Guess::User));
            if !l.after {
                g.extend((0..info.invariants.len()).map(Guess::UserIn));
            }
        }
        (g, rounds)
    }

    fn holds(&mut self, st: &mut St, g: &Guess, l: &LoopSpec, rounds: &Rounds, hidden: &T) -> B {
        let about: &[usize] = match g {
            Guess::AtLeast(i, _) | Guess::AtMost(i, _) | Guess::Rate(i, ..) | Guess::Limit(i, ..) => &[*i],
            Guess::Together(a, _, b, _) => &[*a, *b],
            _ => &[],
        };
        let count = match rounds {
            Rounds::Item(c, _) => Some(c),
            _ => None,
        };
        if about.iter().chain(count).any(|&i| !matches!(st.v[i], V::Num(..))) {
            return smt::no();
        }
        let val = |st: &St, i: usize| match &st.v[i] {
            V::Num(t, _) => t.clone(),
            _ => unreachable!("a guess about something that isn't a number"),
        };
        let b = match g {
            Guess::AtLeast(i, t) => smt::le(t, &val(st, *i)),
            Guess::AtMost(i, t) => smt::le(&val(st, *i), t),
            Guess::Number(i) => match &st.v[*i] {
                V::Num(_, ok) => ok.clone(),
                _ => smt::yes(),
            },
            Guess::Together(a, a0, b, b0) => {
                let (x, y) = (smt::sub(&val(st, *a), a0), smt::sub(&val(st, *b), b0));
                smt::eq(&x, &y)
            }
            Guess::Rate(i, t, lo, hi) => {
                let n = match rounds {
                    Rounds::Item(c, t0) => smt::sub(&val(st, *c), t0),
                    _ => hidden.clone(),
                };
                let d = smt::sub(&val(st, *i), t);
                let (a, b) = (self.s.mul(&n, &T::int(*lo)), self.s.mul(&n, &T::int(*hi)));
                smt::and(&smt::le(&a, &d), &smt::le(&d, &b))
            }
            Guess::Limit(i, e, k, up) => {
                let v = self.expr(st, e);
                match v {
                    Some(Val { n, scale: 0, div: None }) => {
                        let lim = smt::add(&n, &T::int(*k));
                        if *up {
                            smt::le(&val(st, *i), &lim)
                        } else {
                            smt::le(&lim, &val(st, *i))
                        }
                    }
                    _ => smt::no(),
                }
            }
            Guess::User(k) => {
                let c = l.info.unwrap().invariants[*k].bad.clone();
                let b = self.cond(st, &c);
                smt::not(&b)
            }
            Guess::UserIn(k) => {
                let c = l.info.unwrap().invariants[*k].bad.clone();
                let b = self.cond(st, &c);
                let end = self.ends(st, l, hidden);
                smt::or(&end, &smt::not(&b))
            }
        };
        self.s.keep_b(b)
    }

    /// The loop's condition as written, where a round begins.
    fn ends(&mut self, st: &mut St, l: &LoopSpec, hidden: &T) -> B {
        match l.info.and_then(|i| i.was.as_ref()).map(|w| &w.1) {
            Some(PerformKind::Until { cond, .. }) => return self.cond(st, cond),
            Some(PerformKind::Varying { clauses, .. }) => return self.cond(st, &clauses[0].until),
            _ => {}
        }
        match &l.until {
            Until::Cond(c) => self.cond(st, c),
            Until::Times(n) => smt::le(n, hidden),
            Until::Never => smt::no(),
        }
    }

    /// The body of a loop with claims: they are checked where a round starts, after the condition.
    /// Also gives what DECREASES was then.
    fn claimed(&mut self, v: &[Statement], info: &strict::Loop, st: St, breaks: &mut Vec<St>) -> R<(St, Option<Val>)> {
        let mut ex = Exits::default();
        let from = st.clone();
        let (lead, rest) = v.split_at(1 + info.lead);
        let mut st = self.list(lead, st, &mut ex)?;
        let mut m0 = None;
        if !st.dead() {
            for c in &info.invariants {
                let bad = self.cond(&mut st, &c.bad);
                self.show_from(&c.bad);
                self.must_not(c.check, &st, &bad);
                st = self.assume(&st, &smt::not(&bad));
            }
            if let Some((check, e, _)) = &info.decreases {
                m0 = self.expr(&mut st, e);
                let bad = match &m0 {
                    Some(m) if m.div.is_none() => smt::lt(&m.n, &T::int(0)),
                    _ => self.unknown(&mut st),
                };
                self.shown.clear();
                self.must_not(*check, &st, &bad);
                st = self.assume(&st, &smt::not(&bad));
            }
        }
        let r = self.list(rest, st, &mut ex)?;
        Ok((self.finish(ex, r, &from, breaks), m0))
    }

    fn finish(&mut self, mut ex: Exits, end: St, from: &St, breaks: &mut Vec<St>) -> St {
        self.left.para.append(&mut ex.para);
        self.left.section.append(&mut ex.section);
        self.left.gotos.append(&mut ex.gotos);
        breaks.append(&mut ex.breaks);
        ex.cycles.push(end);
        self.merge(ex.cycles, from)
    }

    /// One round from `head`: (left by the condition, back at the top).
    fn round(&mut self, head: &St, l: &LoopSpec, hidden: &T, breaks: &mut Vec<St>) -> R<(St, St)> {
        let test = |e: &mut Self, st: &mut St| match &l.until {
            Until::Cond(c) => e.cond(st, c),
            Until::Times(n) => smt::le(n, hidden),
            Until::Never => smt::no(),
        };
        let mut st = head.clone();
        let mut done = head.clone();
        done.pc = smt::no();
        if !l.after {
            let c = test(self, &mut st);
            done = self.assume(&st, &c);
            st = self.assume(&st, &smt::not(&c));
        }
        if st.dead() {
            return Ok((done, st));
        }
        let mut before = None;
        st = match (&l.body, l.info) {
            (Body::Inline(v), Some(info)) => {
                let (st, m) = self.claimed(v, info, st, breaks)?;
                before = m;
                st
            }
            _ => self.body(&l.body, st, breaks, l.pos)?,
        };
        if l.after {
            let c = test(self, &mut st);
            done = self.assume(&st, &c);
            st = self.assume(&st, &smt::not(&c));
        }
        if let (Some(c), false) = (l.step, st.dead()) {
            let next = bin(BinOp::Add, op_expr(&Operand::Ident { ident: c.var.clone() }), c.by.clone());
            let v = self.expr(&mut st, &next);
            match v.zip(self.m.find(&c.var)) {
                Some((v, i)) => match self.fit(&st, i, &v, false) {
                    Some((q, ok)) => {
                        // a check at the end of the body made sure, or a note says that nothing did
                        let (lo, _) = self.range(i);
                        let ok = smt::and(&ok, &smt::le(&T::int(lo), &q));
                        let ok = self.s.keep_b(ok);
                        let mut fits = self.assume(&st, &ok);
                        self.store(&mut fits, i, &c.var, q);
                        let mut not = self.assume(&st, &smt::not(&ok));
                        self.havoc(&mut not, &c.var);
                        st = self.merge(vec![fits, not], &st);
                    }
                    None => self.havoc(&mut st, &c.var),
                },
                None => self.havoc(&mut st, &c.var),
            }
        }
        if let (Some(d), false) = (l.info.and_then(|i| i.decreases.as_ref()), st.dead()) {
            let m1 = self.expr(&mut st, &d.1);
            let bad = match (before, m1) {
                (Some(m0), Some(m1)) if m0.div.is_none() && m1.div.is_none() && m0.scale == m1.scale => {
                    smt::not(&smt::lt(&m1.n, &m0.n))
                }
                _ => self.unknown(&mut st),
            };
            // a round that ends the loop doesn't have to get closer to it
            let more = if l.after { smt::yes() } else { smt::not(&self.ends(&mut st, l, &smt::add(hidden, &T::int(1)))) };
            self.shown.clear();
            self.must_not(d.0, &st, &smt::and(&more, &bad));
        }
        Ok((done, st))
    }

    fn loop_with(&mut self, st: St, l: &LoopSpec, breaks: &mut Vec<St>) -> R<St> {
        if self.depth == 0 {
            self.failed.clear();
        }
        self.depth += 1;
        let r = self.loop_in(st, l, breaks);
        self.depth -= 1;
        r
    }

    fn loop_in(&mut self, st: St, l: &LoopSpec, breaks: &mut Vec<St>) -> R<St> {
        if st.dead() {
            return Ok(st);
        }
        // everything a round can change
        let mut w = BTreeSet::new();
        let mut seen = HashSet::new();
        let paras = self.paras;
        let mut clauses: Vec<&VaryingClause> = l.step.iter().copied().collect();
        let mut b = &l.body;
        while let Body::Inner(c, inner, _) = b {
            clauses.extend(c.iter());
            b = *inner;
        }
        match b {
            Body::Inline(v) => all_writes(self.m, paras, v, &mut seen, &mut w),
            Body::Range(x, y) => {
                for p in *x..=*y {
                    seen.insert(p);
                    all_writes(self.m, paras, &paras[p].body, &mut seen, &mut w);
                }
            }
            Body::Inner(..) => unreachable!(),
        }
        for c in clauses {
            if let Some(i) = self.m.find(&c.var) {
                w.extend(self.m.touched(i));
            }
        }
        let forget = |e: &mut Self| {
            let mut h = st.clone();
            for &i in &w {
                e.forget(&mut h, i, true);
            }
            h.exact = false;
            h
        };
        let zero = T::int(0);
        let probe = forget(self);
        let (all, rounds) = self.guesses(&st, l, &w, &probe);
        // true when the loop starts?
        let mut keep: Vec<(Guess, B)> = vec![];
        let mut entry = st.clone();
        for g in all {
            let b = self.holds(&mut entry, &g, l, &rounds, &zero);
            keep.push((g, b));
        }
        let mut good = vec![];
        let key = (l.pos, l.step.map(|c| c.var.name.clone()).unwrap_or_default());
        let known = self.failed.get(&key).cloned().unwrap_or_default();
        for (g, b) in keep {
            if known.contains(&g.kind()) {
                continue;
            }
            if &*b == "true" || self.s.can(&smt::and(&st.pc, &smt::not(&b)), &[]) == Answer::Never {
                good.push(g);
            }
        }
        let count = |e: &mut Self| match &l.until {
            Until::Times(n) => {
                let k = e.s.fresh("round", 0, n.hi.unwrap_or(1 << 60).max(0));
                let b = format!("(assert (or (= {0} 0) (<= {0} {1})))", k.s, n.s);
                e.s.send(&b);
                k
            }
            _ => T::int(0),
        };
        let start = |e: &mut Self, good: &[Guess], k: &T| {
            let mut h = forget(e);
            for g in good {
                let b = e.holds(&mut h, g, l, &rounds, k);
                h = e.assume(&h, &b);
            }
            h.exact = false;
            h
        };
        // drop what one round doesn't keep, until nothing drops
        let mut tries = 0;
        while !good.is_empty() {
            tries += 1;
            if tries == 6 {
                // limits that fall one by one; what ties items together matters more
                good.retain(|g| !matches!(g, Guess::AtLeast(..) | Guess::AtMost(..)));
            }
            if tries > 16 {
                good.clear();
                break;
            }
            self.trial += 1;
            self.s.push();
            let k = count(self);
            let h = start(self, &good, &k);
            let left = (self.left.para.len(), self.left.section.len(), self.left.gotos.len());
            let r = self.round(&h, l, &k, &mut vec![]);
            self.left.para.truncate(left.0);
            self.left.section.truncate(left.1);
            self.left.gotos.truncate(left.2);
            let mut next = vec![];
            let mut failed = None;
            match r {
                Ok((_, mut back)) if !back.dead() => {
                    let k1 = smt::add(&k, &T::int(1));
                    for g in &good {
                        let b = self.holds(&mut back, g, l, &rounds, &k1);
                        if &*b == "true" || self.s.can(&smt::and(&back.pc, &smt::not(&b)), &[]) == Answer::Never {
                            next.push(g.clone());
                        } else {
                            self.failed.entry(key.clone()).or_default().insert(g.kind());
                        }
                    }
                }
                Ok(_) => next = good.clone(),
                Err(e) => failed = Some(e),
            }
            self.s.pop();
            self.trial -= 1;
            if let Some(e) = failed {
                return Err(e);
            }
            let done = next.len() == good.len();
            good = next;
            if done {
                break;
            }
        }
        let k = count(self);
        let h = start(self, &good, &k);
        let (done, _) = self.round(&h, l, &k, breaks)?;
        Ok(done)
    }
}

/// Prove what can be proved. `effort`: how long to try each question, in millions of solver steps.
pub fn verify(prog: &Program, m: &Model, ins: &Instrumented, effort: u64) -> Result<Report, String> {
    let mut s = Solver::start(effort)?;
    s.send("(declare-fun len (Int) Int)\n(assert (= (len 0) 0))");
    let empty = vec![];
    let paras = prog.procedure.as_ref().map(paragraphs).unwrap_or_default();
    let mut e = Exec {
        m,
        ins,
        paras: &paras,
        s,
        trial: 0,
        verdicts: vec![Verdict::Unreached; ins.checks.len()],
        texts: HashMap::new(),
        words: vec![],
        calls: vec![],
        from: String::new(),
        shown: empty,
        program: None,
        left: Exits::default(),
        depth: 0,
        failed: HashMap::new(),
        steps: 0,
    };
    let mut stopped = None;
    if let Some(pd) = &prog.procedure {
        if !pd.declaratives.is_empty() {
            stopped = Some((pd.pos, "DECLARATIVES aren't analysed: they can run at any READ or WRITE".to_string()));
        } else if let Err(x) = e.program(prog, pd) {
            stopped = Some(x);
        }
    }
    if stopped.is_some() {
        for v in &mut e.verdicts {
            *v = Verdict::Open(String::new());
        }
    }
    Ok(Report { solver: e.s.version.clone(), queries: e.s.queries, verdicts: e.verdicts, stopped })
}

impl<'a> Exec<'a> {
    fn program(&mut self, prog: &Program, pd: &ProcedureDivision) -> R<()> {
        // what nothing ever changes keeps its VALUE
        let mut written = BTreeSet::new();
        for p in self.paras {
            all_writes(self.m, self.paras, &p.body, &mut HashSet::new(), &mut written);
        }
        let called = !pd.using.is_empty() && !prog.attributes.iter().any(|a| a == "INITIAL");
        let blank = St { pc: smt::yes(), v: Rc::new(vec![V::Unknown; self.m.items.len()]), exact: true };
        let mut any = blank.clone();
        any.exact = false;
        let mut first = blank;
        for i in 0..self.m.items.len() {
            if !self.m.items[i].children.is_empty() {
                continue;
            }
            let v = self.any(i, true);
            let start = self.first_value(i);
            let it = &self.m.items[i];
            // other types never have a known value: reading them says so by itself
            let index = matches!(&it.ty, Ty::Num(n) if n.index);
            let known = matches!(it.ty, Ty::Num(_) | Ty::Text) && !index;
            if known && !it.linkage && (start.is_none() || called) {
                first.exact = false;
            }
            let fixed = !written.contains(&i) && start.is_some();
            self.set(&mut any, i, if fixed { start.clone().unwrap() } else { v.clone() });
            self.set(&mut first, i, match start {
                Some(s) if fixed || !called => s,
                // compilers differ in where an index starts
                None if index && !called => V::Unknown,
                _ => v,
            });
        }
        let last = self.paras.len().saturating_sub(1);
        let program = self.ins.contracts.get(&0).filter(|_| self.paras[0].name.is_empty()).cloned();
        if let Some(c) = &program {
            for r in &c.requires {
                let bad = self.cond(&mut first, &r.bad);
                first = self.assume(&first, &smt::not(&bad));
                // whoever starts the program has to see to it; the check stays
                self.verdicts[r.check] = Verdict::Open("up to whoever starts the program".into());
            }
            self.olds(c, &mut first);
            self.program = program.clone();
        }
        if !self.paras.is_empty() {
            let end = self.range_run(0, last, first, pd.pos)?;
            if !end.dead() {
                self.leave(&end);
            }
        }
        let mut list: Vec<_> = self.ins.contracts.iter().filter(|(p, _)| !(program.is_some() && **p == 0)).collect();
        list.sort_by_key(|x| *x.0);
        for (&p, c) in list {
            self.from = format!("whenever {} is performed", self.paras[p].name);
            let mut st = any.clone();
            for r in &c.requires {
                let bad = self.cond(&mut st, &r.bad);
                st = self.assume(&st, &smt::not(&bad));
            }
            self.olds(c, &mut st);
            self.calls = vec![p];
            let mut ex = Exits::default();
            let paras = self.paras;
            let r = self.list(&paras[p].body, st.clone(), &mut ex)?;
            self.calls.clear();
            if let Some((n, _, pos)) = ex.gotos.iter().find(|g| !g.1.dead()) {
                return Err((*pos, format!("GO TO {} leaves {}, which has a contract", n, self.paras[p].name)));
            }
            ex.para.push(r);
            ex.para.append(&mut ex.section);
            let mut end = self.merge(ex.para, &st);
            for e in &c.ensures {
                self.claim(&mut end, e);
            }
        }
        Ok(())
    }

    /// The value an item has when the program starts, if that is certain.
    fn first_value(&mut self, i: usize) -> Option<V> {
        let it = self.m.items[i].clone();
        if it.linkage || it.external || self.m.items[self.m.root(i)].file.is_some() || it.redefines {
            return None;
        }
        let mut up = it.parent;
        while let Some(p) = up {
            if self.m.items[p].value.is_some() {
                return None;
            }
            up = self.m.items[p].parent;
        }
        let (t, text) = match (&it.ty, &it.value) {
            (Ty::Num(n), _) if n.index => return None,
            (Ty::Num(_), None) | (Ty::Num(_), Some(Value::Figurative { fig: Figurative::Zero, .. })) => (T::int(0), false),
            (Ty::Num(n), Some(Value::Literal { lit })) if lit.kind == LitKind::Numeric => {
                let (v, s) = number(&lit.value)?;
                if s > n.scale {
                    return None;
                }
                let v = v * pow10(n.scale - s);
                if v < n.lo || v > n.hi {
                    return None;
                }
                (T::int(v), false)
            }
            (Ty::Text, None) | (Ty::Text, Some(Value::Figurative { fig: Figurative::Space, .. })) => (T::int(0), true),
            (Ty::Text, Some(Value::Literal { lit })) if lit.kind == LitKind::Alphanumeric && lit.value.trim_end().len() as u64 <= it.size => {
                (self.text(&lit.value), true)
            }
            _ => return None,
        };
        Some(if it.dims.is_empty() {
            if text {
                V::Text(t)
            } else {
                V::Num(t, smt::yes())
            }
        } else {
            let ok = (!text && self.m.untrusted.contains(&i)).then(|| "((as const (Array Int Bool)) true)".into());
            V::Table(format!("((as const (Array Int Int)) {})", t.s).into(), ok)
        })
    }
}
