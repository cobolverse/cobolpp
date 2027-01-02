//! STRICT programs and contracts: where a program could go wrong quietly,
//! and what the output does about it.
//!
//! [`instrument`] puts `IF <something is wrong> CALL "CPP:FAIL:n"` before
//! each such statement (or a SIZE ERROR or OVERFLOW phrase holding the call
//! on it), and takes the contracts out of the paragraphs. Every check is a
//! COBOL condition, so what runs and what `cobolpp verify` proves are the
//! same thing: that no FAIL can be reached. [`weave`] then writes the checks
//! and the contracts out as COBOL, leaving out the ones that were proved.

use crate::desugar::{Desugared, FPart, MARK_PREFIX};
use crate::lower::{children, children_mut, handlers_mut, lit, marker, stmt};
use crate::model::*;
use cobfront::ast::*;
use cobfront::diag::Pos;
use cobfront::printer;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct Check {
    pub pos: Pos,
    /// size, sign, subscript, refmod, division, number, text, overflow, variant,
    /// match, or the claim's word in lower case.
    pub kind: &'static str,
    pub what: String,
    /// Items whose values the message shows.
    pub shown: Vec<Ident>,
}

/// One REQUIRES or ENSURES: the check, and the condition that breaks it.
#[derive(Debug, Clone)]
pub struct Claim {
    pub check: usize,
    pub bad: Cond,
    pub cond: Cond,
}

#[derive(Debug, Clone, Default)]
pub struct Contract {
    pub requires: Vec<Claim>,
    pub ensures: Vec<Claim>,
    /// (CPP-OLD-n, what it is the old value of)
    pub olds: Vec<(Ident, Ident)>,
    pub changes: Option<Vec<Ident>>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct Loop {
    /// The PERFORM as written, when its condition had to move into the body.
    pub was: Option<(Option<PerformTarget>, PerformKind)>,
    /// How many statements at the start of the body are its condition.
    pub lead: usize,
    pub invariants: Vec<Claim>,
    /// (check, expression, item that keeps the last value)
    pub decreases: Option<(usize, Expr, Ident)>,
}

#[derive(Debug, Default)]
pub struct Instrumented {
    /// Every statement is checked, not just what has claims.
    pub implicit: bool,
    pub checks: Vec<Check>,
    /// By paragraph index, as in [`paragraphs`].
    pub contracts: HashMap<usize, Contract>,
    pub loops: Vec<Loop>,
    /// What isn't checked, and why.
    pub notes: Vec<(Pos, String)>,
    pub errors: Vec<(Pos, String)>,
}

/// A condition that must not hold when a statement starts. `guard`: it only
/// matters when these hold (what stands before it in an AND, OR or EVALUATE).
struct Need {
    guard: Vec<Cond>,
    bad: Cond,
    kind: &'static str,
    what: String,
    shown: Vec<Ident>,
}

struct Ins<'a> {
    m: &'a Model,
    d: &'a Desugared,
    implicit: bool,
    /// Refuse what can't be checked, instead of a note.
    strict: bool,
    late: std::cell::RefCell<Vec<(Pos, String)>>,
    out: Instrumented,
    /// variant name -> (union, its tag)
    variants: HashMap<String, (String, String)>,
}

pub fn call(name: String, pos: Pos) -> Statement {
    stmt(
        pos,
        Stmt::Call {
            program: Operand::Literal { lit: lit(&format!("{}{}", MARK_PREFIX, name)) },
            using: vec![],
            returning: None,
            handlers: vec![],
        },
    )
}

fn if_then(pos: Pos, cond: Cond, body: Vec<Statement>) -> Statement {
    stmt(pos, Stmt::If { cond, then: Branch::Statements { body }, otherwise: None })
}

/// Stands for `NUMERIC`, or for being in the PICTURE's range where NUMERIC is always true (COMP).
pub const FITS: &str = "CPP-FITS";

fn ident_expr(i: &Ident) -> Expr {
    op_expr(&Operand::Ident { ident: i.clone() })
}

pub fn num_expr(n: i128) -> Expr {
    op_expr(&Operand::Literal {
        lit: Literal { text: n.to_string(), kind: LitKind::Numeric, value: n.to_string() },
    })
}

/// `n` whole numbers of 10^-scale, as a literal.
fn scaled(n: i128, scale: u32) -> Expr {
    let s = format!("{:0>w$}", n.unsigned_abs(), w = scale as usize + 1);
    let (a, b) = s.split_at(s.len() - scale as usize);
    let t = format!("{}{}{}{}", if n < 0 { "-" } else { "" }, a, if scale > 0 { "." } else { "" }, b);
    op_expr(&Operand::Literal { lit: Literal { text: t.clone(), kind: LitKind::Numeric, value: t } })
}

/// A whole-number literal's value (`-5` included).
pub fn const_int(e: &Expr) -> Option<i128> {
    match e {
        Expr::Operand { operand: Operand::Literal { lit } } if lit.kind == LitKind::Numeric => lit.value.parse().ok(),
        Expr::Operand { operand: Operand::Figurative { fig: Figurative::Zero } } => Some(0),
        Expr::Neg { expr } => const_int(expr).map(|n| -n),
        Expr::Plus { expr } => const_int(expr),
        _ => None,
    }
}

/// Several targets, where what one gets or which one it is depends on an earlier one.
pub fn unclear(s: &Stmt) -> bool {
    order_problem(s).is_some()
}

fn order_problem(s: &Stmt) -> Option<String> {
    let has = |text: &str, n: &str| text.split(|c: char| !(c.is_alphanumeric() || c == '-')).any(|w| w == n);
    let pick = |id: &Ident| {
        let mut x = id.clone();
        x.name = String::new();
        printer::ident(&x)
    };
    let mut done: Vec<&Ident> = vec![];
    let arith = arith(s);
    if let Some(a) = &arith {
        // COMPUTE and GIVING work the value out once, before they store it anywhere
        let once = a.sets.iter().all(|(_, e)| *e == a.sets[0].1);
        for (t, e) in &a.sets {
            // ADD A TO B C: the target's own value is its own business
            let e = match e {
                Expr::Binary { left, right, .. } if matches!(&**left, Expr::Operand { operand: Operand::Ident { ident } } if *ident == t.ident) => right,
                e => e,
            };
            for d in &done {
                // T (1) and T (2) are two items; T (1) and T (I) may be one
                let fixed = |i: &Ident| !i.subscripts.is_empty() && i.subscripts.iter().all(|s| matches!(s, Subscript::Expr { expr } if const_int(expr).is_some()));
                let apart = fixed(d) && fixed(&t.ident) && printer::ident(d) != printer::ident(&t.ident);
                if !once && d.name == t.ident.name && !apart {
                    return Some(format!("{} is changed twice by this statement: write two statements", d.name));
                }
                if has(&pick(&t.ident), &d.name) || !once && has(&printer::expr(e), &d.name) {
                    return Some(format!("{} is changed by this statement and used again for {}: which value counts is unclear, so write two statements", d.name, printer::ident(&t.ident)));
                }
            }
            done.push(&t.ident);
        }
        if let Some((r, ..)) = &a.remainder {
            for t in &done {
                if has(&pick(r), &t.name) || printer::ident(r) == printer::ident(t) {
                    return Some(format!("{} is changed by this statement and used again for its REMAINDER: which value counts is unclear, so write two statements", t.name));
                }
            }
        }
    } else if let Stmt::Move { to, .. } = s {
        for t in to {
            if let Some(d) = done.iter().find(|d| has(&pick(t), &d.name)) {
                return Some(format!("{} is changed by this statement and also picks {}: which value counts is unclear, so write two statements", d.name, printer::ident(t)));
            }
            done.push(t);
        }
    }
    None
}

fn nonzero(e: &Expr) -> bool {
    match e {
        Expr::Operand { operand: Operand::Literal { lit } } => lit.value.chars().any(|c| ('1'..='9').contains(&c)),
        Expr::Neg { expr } | Expr::Plus { expr } => nonzero(expr),
        _ => false,
    }
}

pub fn always() -> Cond {
    rel(num_expr(1), RelOp::Eq, num_expr(1))
}

pub fn never() -> Cond {
    rel(num_expr(1), RelOp::Eq, num_expr(0))
}

/// Text of a condition or expression without the outer parentheses.
fn bare(s: String) -> String {
    if s.starts_with('(') && s.ends_with(')') {
        let mut d = 0;
        for (i, c) in s.char_indices() {
            match c {
                '(' => d += 1,
                ')' => d -= 1,
                _ => {}
            }
            if d == 0 && i < s.len() - 1 {
                return s;
            }
        }
        return s[1..s.len() - 1].to_string();
    }
    s
}

pub fn cond_text(c: &Cond) -> String {
    bare(printer::cond(c))
}

fn is_self(s: &Subscript) -> bool {
    matches!(s, Subscript::Expr { expr: Expr::Operand { operand: Operand::Ident { ident } } } if ident.name == "CPP-SELF")
}

/// Decimals in a numeric literal that count: `1.50` has one.
fn lit_decimals(value: &str) -> u32 {
    value.split_once('.').map(|(_, d)| d.trim_end_matches('0').len() as u32).unwrap_or(0)
}

/// Functions whose value is always a whole number.
const WHOLE_FUNCTIONS: &[&str] = &[
    "BYTE-LENGTH", "DATE-OF-INTEGER", "DATE-TO-YYYYMMDD", "DAY-OF-INTEGER", "DAY-TO-YYYYDDD", "FACTORIAL", "INTEGER",
    "INTEGER-OF-DATE", "INTEGER-OF-DAY", "INTEGER-PART", "LENGTH", "ORD", "ORD-MAX", "ORD-MIN", "SIGN",
    "STORED-CHAR-LENGTH", "TEST-DATE-YYYYMMDD", "TEST-DAY-YYYYDDD", "TEST-NUMVAL", "YEAR-TO-YYYY",
];

/// `n` decimals, or any number of them.
fn say_decimals(n: Option<u32>) -> String {
    match n {
        None => "any number of decimals".into(),
        Some(0) => "no decimals".into(),
        Some(1) => "1 decimal".into(),
        Some(n) => format!("{} decimals", n),
    }
}

impl<'a> Ins<'a> {
    /// How many decimals a value can have, from PICTUREs and literals alone. None: any number.
    fn decimals(&self, e: &Expr) -> Option<u32> {
        match e {
            Expr::Operand { operand } => self.op_decimals(operand),
            Expr::Neg { expr } | Expr::Plus { expr } => self.decimals(expr),
            Expr::Binary { op, left, right } => {
                let l = self.decimals(left)?;
                match op {
                    BinOp::Add | BinOp::Sub => Some(l.max(self.decimals(right)?)),
                    BinOp::Mul => Some(l + self.decimals(right)?),
                    BinOp::Div => {
                        // a whole divisor made of 2s and 5s ends; any other may not
                        let mut d = const_int(right)?.unsigned_abs();
                        let (mut twos, mut fives) = (0, 0);
                        while d > 0 && d % 2 == 0 {
                            d /= 2;
                            twos += 1;
                        }
                        while d > 0 && d % 5 == 0 {
                            d /= 5;
                            fives += 1;
                        }
                        (d == 1).then(|| l + twos.max(fives))
                    }
                    BinOp::Pow => {
                        let k = u32::try_from(const_int(right)?).ok()?;
                        l.checked_mul(k)
                    }
                }
            }
        }
    }

    fn op_decimals(&self, o: &Operand) -> Option<u32> {
        match o {
            Operand::Ident { ident } => match self.m.find(ident).map(|i| &self.m.items[i].ty) {
                Some(Ty::Num(n)) => Some(n.scale),
                Some(Ty::Edited { scale, .. }) => Some(*scale),
                Some(Ty::Other) => None,
                Some(_) => Some(0),
                None => match self.m.constants.get(&ident.name) {
                    Some(e) => self.decimals(e),
                    None => Some(0),
                },
            },
            Operand::Literal { lit } if lit.kind == LitKind::Numeric => Some(lit_decimals(&lit.value)),
            Operand::Literal { lit } if lit.kind == LitKind::Float => None,
            Operand::Literal { .. } | Operand::Figurative { .. } | Operand::LengthOf { .. } => Some(0),
            Operand::Function { call } => {
                let name = call.name.as_str();
                if WHOLE_FUNCTIONS.contains(&name) {
                    return Some(0);
                }
                let args = || call.args.iter().map(|a| self.decimals(a)).try_fold(0, |m, d| d.map(|d| m.max(d)));
                match name {
                    "ABS" | "MAX" | "MIN" | "MIDRANGE" | "RANGE" | "SUM" | "FRACTION-PART" | "MOD" => args(),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The decimals a numeric target keeps, if it is one that the program named.
    fn kept_decimals(&self, id: &Ident) -> Option<(usize, u32)> {
        if id.name.contains("CPP-") || id.refmod.is_some() {
            return None;
        }
        let t = self.m.find(id)?;
        match &self.m.items[t].ty {
            Ty::Num(n) if !n.index => Some((t, n.scale)),
            Ty::Edited { scale, .. } => Some((t, *scale)),
            _ => None,
        }
    }

    /// A strict program says what happens to the decimals its targets can't keep.
    fn lost_decimals(&mut self, st: &Statement) {
        if !self.strict {
            return;
        }
        let pos = st.pos;
        let verb = match &st.stmt {
            Stmt::Add { .. } => "ADD",
            Stmt::Subtract { .. } => "SUBTRACT",
            Stmt::Multiply { .. } => "MULTIPLY",
            Stmt::Divide { .. } => "DIVIDE",
            _ => "COMPUTE",
        };
        if let Some(a) = arith(&st.stmt) {
            if let Some((r, n, d)) = &a.remainder {
                // the remainder keeps what the quotient drops
                let Some((i, keep)) = self.kept_decimals(r) else { return };
                let q = a.sets.first().and_then(|(t, _)| self.kept_decimals(&t.ident)).map(|(_, k)| k);
                let need = match (self.decimals(n), q, self.decimals(d)) {
                    (Some(n), Some(q), Some(d)) => Some(n.max(q + d)),
                    _ => None,
                };
                if need.map(|n| n > keep).unwrap_or(true) {
                    self.err(
                        pos,
                        format!(
                            "DIVIDE ... REMAINDER {0}: the remainder can have {1}, and {2} keeps {3}; give {0} more decimals",
                            r.name,
                            say_decimals(need),
                            self.m.show(i),
                            say_decimals(Some(keep))
                        ),
                    );
                }
                return;
            }
            for (t, e) in &a.sets {
                if t.rounded.is_some() {
                    continue;
                }
                let Some((i, keep)) = self.kept_decimals(&t.ident) else { continue };
                let has = self.decimals(e);
                if has.map(|h| h > keep).unwrap_or(true) {
                    let name = printer::ident(&t.ident);
                    self.err(
                        pos,
                        format!(
                            "{}: the result can have {}, and {} keeps {}; write {} ROUNDED, or {} ROUNDED MODE IS TRUNCATION to cut them off as COBOL does",
                            verb,
                            say_decimals(has),
                            self.m.show(i),
                            say_decimals(Some(keep)),
                            name,
                            name
                        ),
                    );
                }
            }
            return;
        }
        if let Stmt::Move { from, to, corresponding: false } = &st.stmt {
            if !self.m.is_number(from) {
                return;
            }
            let has = self.op_decimals(from);
            for t in to {
                let Some((i, keep)) = self.kept_decimals(t) else { continue };
                if has.map(|h| h > keep).unwrap_or(true) {
                    let (f, name) = (printer::operand(from), printer::ident(t));
                    let can = if matches!(from, Operand::Literal { .. }) { "has" } else { "can have" };
                    self.err(
                        pos,
                        format!(
                            "MOVE {f} TO {name}: {f} {can} {}, and {} keeps {}; write COMPUTE {name} ROUNDED = {f}, or COMPUTE {name} ROUNDED MODE IS TRUNCATION = {f} to cut them off as MOVE does",
                            say_decimals(has),
                            self.m.show(i),
                            say_decimals(Some(keep)),
                        ),
                    );
                }
            }
        }
    }

    /// PERFORM VARYING: FROM and BY have to fit the item's decimals.
    fn lost_steps(&mut self, pos: Pos, clauses: &[VaryingClause]) {
        if !self.strict {
            return;
        }
        for c in clauses {
            let Some((i, keep)) = self.kept_decimals(&c.var) else { continue };
            for (word, e) in [("FROM", &c.from), ("BY", &c.by)] {
                let has = self.decimals(e);
                if has.map(|h| h > keep).unwrap_or(true) {
                    self.err(
                        pos,
                        format!(
                            "PERFORM VARYING {} {} {}: that can have {}, and {} keeps {}; give {} more decimals",
                            c.var.name,
                            word,
                            printer::expr(e),
                            say_decimals(has),
                            self.m.show(i),
                            say_decimals(Some(keep)),
                            c.var.name
                        ),
                    );
                }
            }
        }
    }
}

impl<'a> Ins<'a> {
    fn err(&mut self, pos: Pos, m: impl Into<String>) {
        self.out.errors.push((pos, m.into()));
    }

    fn note(&mut self, pos: Pos, m: impl Into<String>) {
        let m = m.into();
        if self.implicit && !self.out.notes.iter().any(|(p, x)| *p == pos && *x == m) {
            self.out.notes.push((pos, m));
        }
    }

    fn check(&mut self, pos: Pos, kind: &'static str, what: String, shown: Vec<Ident>) -> usize {
        self.out.checks.push(Check { pos, kind, what, shown });
        self.out.checks.len() - 1
    }

    // ---- what an expression needs

    fn need(&self, v: &mut Vec<Need>, guard: &[Cond], bad: Cond, kind: &'static str, what: String, shown: Vec<Ident>) {
        let same = |a: &Cond, b: &Cond| printer::cond(a) == printer::cond(b);
        if !v.iter().any(|n| {
            same(&n.bad, &bad) && n.guard.len() == guard.len() && n.guard.iter().zip(guard).all(|(a, b)| same(a, b))
        }) {
            v.push(Need { guard: guard.to_vec(), bad, kind, what, shown });
        }
    }

    /// `number`: it is used as a number, so its bytes have to be one.
    fn ident(&self, id: &Ident, number: bool, skip: &[String], g: &[Cond], v: &mut Vec<Need>) {
        for s in &id.subscripts {
            if let Subscript::Expr { expr } = s {
                self.expr(expr, skip, g, v);
            }
        }
        let owner;
        let (id, item) = match self.m.find(id) {
            Some(i) => (id, i),
            None => match self.m.find_cond(id) {
                Some((c, p)) => {
                    owner = p;
                    (&owner, c.parent)
                }
                None => return,
            },
        };
        let it = &self.m.items[item];
        let subs: Vec<&Subscript> = id.subscripts.iter().filter(|s| !is_self(s)).collect();
        for ((max, odo), s) in it.dims.iter().zip(&subs) {
            let Subscript::Expr { expr } = s else { continue };
            let shown = match expr {
                Expr::Operand { operand: Operand::Ident { ident } } => {
                    if let Some(Ty::Num(n)) = self.m.find(ident).map(|i| &self.m.items[i].ty) {
                        if n.scale > 0 {
                            let text = format!("subscript {} of {} has decimals", printer::ident(ident), id.name);
                            self.late.borrow_mut().push((id.pos, text));
                        }
                    }
                    if skip.contains(&ident.name) {
                        continue;
                    }
                    vec![ident.clone()]
                }
                _ => vec![],
            };
            let upper = match odo {
                Some(n) => rel(expr.clone(), RelOp::Gt, ident_expr(n)),
                None => rel(expr.clone(), RelOp::Gt, num_expr(*max as i128)),
            };
            let text = bare(printer::expr(expr));
            let what = match odo {
                Some(n) => format!("subscript {} of {} is outside 1 to {}", text, id.name, printer::ident(n)),
                None => format!("subscript {} of {} is outside 1 to {}", text, id.name, max),
            };
            match (const_int(expr), odo) {
                (Some(n), None) if n >= 1 && n <= *max as i128 => {}
                (Some(_), None) => self.need(v, g, always(), "subscript", what, vec![]),
                _ => self.need(v, g, or(rel(expr.clone(), RelOp::Lt, num_expr(1)), upper), "subscript", what, shown),
            }
        }
        if let Some(r) = &id.refmod {
            self.expr(&r.start, skip, g, v);
            let size = it.size as i128;
            let what = format!("{} is outside the {} characters of {}", printer::ident(id).replace(&id.name, "").trim(), size, id.name);
            let start_bad = rel((*r.start).clone(), RelOp::Lt, num_expr(1));
            match &r.length {
                None => {
                    if !matches!(const_int(&r.start), Some(n) if n >= 1 && n <= size) {
                        self.need(v, g, or(start_bad, rel((*r.start).clone(), RelOp::Gt, num_expr(size))), "refmod", what, vec![]);
                    }
                }
                Some(l) => {
                    self.expr(l, skip, g, v);
                    let ok = matches!((const_int(&r.start), const_int(l)), (Some(s), Some(l)) if s >= 1 && l >= 1 && s + l - 1 <= size);
                    if !ok {
                        let end = bin(BinOp::Sub, bin(BinOp::Add, (*r.start).clone(), (**l).clone()), num_expr(1));
                        let bad = or(
                            or(start_bad, rel((**l).clone(), RelOp::Lt, num_expr(1))),
                            rel(end, RelOp::Gt, num_expr(size)),
                        );
                        self.need(v, g, bad, "refmod", what, vec![]);
                    }
                }
            }
        }
        // a variant's field needs its variant
        let mut at = Some(item);
        while let Some(i) = at {
            let n = self.m.items[i].name.clone().unwrap_or_default();
            if let Some((u, tag)) = self.variants.get(&n) {
                if self.m.items[i].parent.and_then(|p| self.m.items[p].name.as_ref()) == Some(u) {
                    let mut c = Ident::simple(&format!("CPP-V-{}-{}", u, n), id.pos);
                    let depth = self.m.find(&Ident::simple(tag, id.pos)).map(|t| self.m.items[t].dims.len()).unwrap_or(0);
                    c.subscripts = id.subscripts.iter().take(depth).cloned().collect();
                    let what = if id.name == n {
                        format!("{} isn't what {} holds now", n, u)
                    } else {
                        format!("{} belongs to {}, which {} isn't now", id.name, n, u)
                    };
                    self.need(v, g, not(Cond::Name { ident: c }), "variant", what, vec![Ident::simple(tag, id.pos)]);
                }
            }
            at = self.m.items[i].parent;
        }
        if number && id.refmod.is_none() && self.m.untrusted.contains(&item) {
            let bad = Cond::Class { operand: ident_expr(id), class: ClassTest::Named { name: FITS.into() }, not: true };
            self.need(v, g, bad, "number", format!("{} doesn't hold a number", self.m.show(item)), vec![]);
        }
    }

    fn operand(&self, o: &Operand, number: bool, skip: &[String], g: &[Cond], v: &mut Vec<Need>) {
        match o {
            Operand::Ident { ident } => self.ident(ident, number, skip, g, v),
            Operand::Function { call } => {
                let num = call.name != "LENGTH" && call.name != "BYTE-LENGTH";
                for a in &call.args {
                    match a {
                        Expr::Operand { operand } => self.operand(operand, num, skip, g, v),
                        e => self.expr(e, skip, g, v),
                    }
                }
            }
            Operand::Literal { lit } => {
                for id in self.holes(&lit.value) {
                    self.ident(&id, true, skip, g, v);
                }
            }
            _ => {}
        }
    }

    /// The items an f-string marker stands for.
    fn holes(&self, s: &str) -> Vec<Ident> {
        let Some(n) = s.strip_prefix("@CPPF").and_then(|r| r.strip_suffix('@')).and_then(|n| n.parse::<usize>().ok()) else {
            return vec![];
        };
        let Some(f) = self.d.fstrings.iter().find(|f| f.n == n) else { return vec![] };
        f.parts
            .iter()
            .filter_map(|p| match p {
                FPart::Hole { toks, .. } => cobfront::parser::Parser::new(toks).ident().ok(),
                _ => None,
            })
            .collect()
    }

    fn expr(&self, e: &Expr, skip: &[String], g: &[Cond], v: &mut Vec<Need>) {
        match e {
            Expr::Operand { operand } => self.operand(operand, true, skip, g, v),
            Expr::Neg { expr } | Expr::Plus { expr } => self.expr(expr, skip, g, v),
            Expr::Binary { op, left, right } => {
                self.expr(left, skip, g, v);
                self.expr(right, skip, g, v);
                if *op == BinOp::Div && !nonzero(right) {
                    let what = format!("division by {}, which is zero", bare(printer::expr(right)));
                    self.need(v, g, rel((**right).clone(), RelOp::Eq, num_expr(0)), "division", what, vec![]);
                }
            }
        }
    }

    fn cond(&self, c: &Cond, skip: &[String], g: &[Cond], v: &mut Vec<Need>) {
        match c {
            Cond::Relation { left, right, .. } => {
                let texty = |e: &Expr| match e {
                    Expr::Operand { operand: Operand::Ident { ident } } => {
                        ident.refmod.is_some() || !self.m.is_number(&Operand::Ident { ident: ident.clone() })
                    }
                    Expr::Operand { operand } => !self.m.is_number(operand),
                    _ => false,
                };
                for (e, other) in [(left, right), (right, left)] {
                    match e {
                        Expr::Operand { operand } => self.operand(operand, !texty(other), skip, g, v),
                        e => self.expr(e, skip, g, v),
                    }
                }
            }
            Cond::Class { operand: Expr::Operand { operand }, .. } => self.operand(operand, false, skip, g, v),
            Cond::Class { operand, .. } | Cond::Sign { operand, .. } => self.expr(operand, skip, g, v),
            Cond::Name { ident } => self.ident(ident, true, skip, g, v),
            Cond::Omitted { .. } => {}
            Cond::Not { cond } => self.cond(cond, skip, g, v),
            Cond::And { left, right } => {
                self.cond(left, skip, g, v);
                let mut g = g.to_vec();
                g.push((**left).clone());
                self.cond(right, skip, &g, v);
            }
            Cond::Or { left, right } => {
                self.cond(left, skip, g, v);
                let mut g = g.to_vec();
                g.push(not((**left).clone()));
                self.cond(right, skip, &g, v);
            }
        }
    }

    // ---- statements

    fn may_be_negative(&self, e: &Expr) -> bool {
        match e {
            Expr::Operand { operand } => match operand {
                Operand::Ident { ident } => match self.m.find(ident).map(|i| &self.m.items[i].ty) {
                    Some(Ty::Num(n)) => n.lo < 0,
                    _ => true,
                },
                Operand::Literal { lit } => lit.value.starts_with('-'),
                Operand::Function { call } => !["LENGTH", "ABS", "SQRT", "ORD", "RANDOM", "FACTORIAL", "BYTE-LENGTH", "EXP", "PI", "E"]
                    .contains(&call.name.as_str()),
                Operand::LengthOf { .. } | Operand::Figurative { .. } => false,
                _ => true,
            },
            Expr::Neg { .. } => true,
            Expr::Plus { expr } => self.may_be_negative(expr),
            Expr::Binary { op: BinOp::Sub, .. } => true,
            Expr::Binary { left, right, .. } => self.may_be_negative(left) || self.may_be_negative(right),
        }
    }

    fn unsigned(&self, id: &Ident) -> bool {
        match self.m.find(id).map(|i| &self.m.items[i].ty) {
            Some(Ty::Num(n)) => n.lo == 0,
            Some(Ty::Edited { signed, .. }) => !signed,
            _ => false,
        }
    }

    fn sign_need(&self, target: &Ident, e: &Expr, v: &mut Vec<Need>) {
        if self.unsigned(target) && self.may_be_negative(e) {
            let i = self.m.find(target).unwrap();
            let what = format!("{} has no sign, and the value is negative", self.m.show(i));
            let bad = if const_int(e).is_some() { always() } else { rel(e.clone(), RelOp::Lt, num_expr(0)) };
            self.need(v, &[], bad, "sign", what, vec![]);
        }
    }

    /// `e` stored into `target` without a SIZE ERROR phrase (MOVE, a PERFORM's FROM).
    fn move_needs(&mut self, pos: Pos, from: &Operand, target: &Ident, v: &mut Vec<Need>) {
        let Some(t) = self.m.find(target).filter(|_| target.refmod.is_none()) else { return };
        let e = op_expr(from);
        let src = match from {
            Operand::Ident { ident } => self.m.find(ident),
            _ => None,
        };
        let (dst_ty, show) = (self.m.items[t].ty.clone(), self.m.show(t));
        let said = match from {
            Operand::Literal { lit } => lit.text.clone(),
            o => printer::operand(o),
        };
        // the value a target can't reach, as a condition on the source
        let limits = match &dst_ty {
            Ty::Num(n) if n.native => Some((n.lo, n.hi, n.scale)),
            Ty::Num(n) => Some((n.lo.min(-n.hi), n.hi, n.scale)),
            Ty::Edited { int, scale, .. } => Some((-(pow10(int + scale) - 1), pow10(int + scale) - 1, *scale)),
            _ => None,
        };
        if let Some((lo, hi, scale)) = limits {
            if !self.m.is_number(from) {
                if matches!(src.map(|i| &self.m.items[i].ty), Some(Ty::Text)) {
                    self.note(pos, format!("MOVE {} TO {}: text to a number isn't checked for lost digits", said, target.name));
                }
                return;
            }
            self.sign_need(target, &e, v);
            // |value| must stay below hi + one unit
            let unit = |n: i128| {
                // drop decimals the number doesn't need
                let (mut n, mut s) = (n, scale);
                while s > 0 && n % 10 == 0 {
                    n /= 10;
                    s -= 1;
                }
                scaled(n, s)
            };
            let what = format!("{} can't hold {}", show, said);
            match (from, src.map(|i| self.m.items[i].ty.clone())) {
                (Operand::Literal { lit }, _) => {
                    let digits = lit.value.trim_start_matches(['-', '+']).split('.').next().unwrap_or("").trim_start_matches('0').len() as u32;
                    if lit.kind == LitKind::Numeric && digits <= 30 {
                        let int: i128 = format!("0{}", lit.value.trim_start_matches(['-', '+']).split('.').next().unwrap_or("")).parse().unwrap_or(0);
                        if int > hi / pow10(scale) {
                            self.need(v, &[], always(), "size", what, vec![]);
                        }
                    }
                }
                (_, Some(Ty::Num(s))) => {
                    // compare in the finer of the two scales
                    let up = |x: i128, from: u32| x.saturating_mul(pow10(s.scale.max(scale) - from));
                    let mut bad: Option<Cond> = None;
                    let cut = |x: i128| up(x, scale);
                    if up(s.hi, s.scale) >= cut(hi.saturating_add(1)) {
                        bad = Some(rel(e.clone(), RelOp::Ge, unit(hi + 1)));
                    }
                    if s.lo < 0 && !self.unsigned(target) && up(s.lo, s.scale) <= cut(lo - 1) {
                        let b = rel(e.clone(), RelOp::Le, unit(lo - 1));
                        bad = Some(match bad {
                            Some(a) => or(a, b),
                            None => b,
                        });
                    }
                    if let Some(bad) = bad {
                        let shown = match from {
                            Operand::Ident { ident } => vec![ident.clone()],
                            _ => vec![],
                        };
                        self.need(v, &[], bad, "size", what, shown);
                    }
                }
                (Operand::Function { .. }, _) | (_, Some(Ty::Other)) => {
                    let bad = or(rel(e.clone(), RelOp::Ge, unit(hi + 1)), rel(e.clone(), RelOp::Le, unit(-hi - 1)));
                    self.need(v, &[], bad, "size", what, vec![]);
                }
                _ => {}
            }
            return;
        }
        // text that would be cut off
        let dst = &self.m.items[t];
        if !matches!(dst.ty, Ty::Text | Ty::Group) {
            return;
        }
        let what = format!("{} would cut off the end of {}", if dst.pic.is_empty() { format!("{} ({} characters)", show, dst.size) } else { show }, said);
        match (from, src) {
            (Operand::Literal { lit }, _) if lit.kind == LitKind::Alphanumeric && !lit.value.starts_with("@CPPF") => {
                if lit.value.trim_end().chars().count() as u64 > dst.size {
                    self.need(v, &[], always(), "text", what, vec![]);
                }
            }
            (Operand::Literal { lit }, _) if lit.value.starts_with("@CPPF") => {
                self.note(pos, format!("MOVE F\"...\" TO {}: text that is too long is cut off", target.name));
            }
            (Operand::Ident { ident }, Some(s)) if ident.refmod.is_none() => {
                let it = &self.m.items[s];
                if matches!(it.ty, Ty::Text | Ty::Group) && it.size > dst.size {
                    let mut tail = ident.clone();
                    tail.refmod = Some(RefMod { start: Box::new(num_expr(dst.size as i128 + 1)), length: None });
                    let bad = rel(ident_expr(&tail), RelOp::Ne, op_expr(&Operand::Figurative { fig: Figurative::Space }));
                    self.need(v, &[], bad, "text", what, vec![]);
                }
            }
            (Operand::Function { call }, _) if !NUMERIC_FUNCTIONS.contains(&call.name.as_str()) => {
                self.note(pos, format!("MOVE FUNCTION {} TO {}: text that is too long is cut off", call.name, target.name));
            }
            _ => {}
        }
    }

    fn target(&self, id: &Ident, v: &mut Vec<Need>) {
        self.ident(id, false, &[], &[], v);
    }

    /// Several targets have to be independent of each other.
    fn order(&mut self, st: &Statement) {
        if let Some(m) = order_problem(&st.stmt) {
            if self.strict {
                self.err(st.pos, m);
            } else {
                self.note(st.pos, m);
            }
        }
    }

    /// Everything one statement needs before it runs.
    fn needs(&mut self, st: &Statement) -> Vec<Need> {
        let mut v = vec![];
        let v_ = &mut v;
        let pos = st.pos;
        let op = |s: &Self, o: &Operand, n: bool, v: &mut Vec<Need>| s.operand(o, n, &[], &[], v);
        if let Some(a) = arith(&st.stmt) {
            self.order(st);
            for (t, e) in &a.sets {
                self.target(&t.ident, v_);
                self.expr(e, &[], &[], v_);
            }
            for (t, e) in &a.sets {
                self.sign_need(&t.ident, e, v_);
            }
            if let Some((r, n, _)) = &a.remainder {
                self.target(r, v_);
                self.sign_need(r, n, v_);
            }
            return v;
        }
        match &st.stmt {
            Stmt::Accept { target, .. } => self.target(target, v_),
            Stmt::Display { items, .. } => {
                for o in items {
                    // printing bytes as they are is fine
                    match o {
                        Operand::Ident { ident } => self.target(ident, v_),
                        o => op(self, o, false, v_),
                    }
                }
            }
            Stmt::Move { from, to, corresponding } => {
                self.order(st);
                for t in to {
                    self.target(t, v_);
                }
                let to_number = to.iter().any(|t| {
                    matches!(self.m.find(t).map(|i| &self.m.items[i].ty), Some(Ty::Num(_)) | Some(Ty::Edited { .. }))
                });
                op(self, from, to_number, v_);
                if *corresponding {
                    self.note(pos, "MOVE CORRESPONDING isn't checked for lost digits; write the MOVEs out");
                } else {
                    for t in to {
                        self.move_needs(pos, from, t, v_);
                    }
                }
            }
            Stmt::Add { .. } | Stmt::Subtract { .. } => {
                self.note(pos, "ADD and SUBTRACT CORRESPONDING are only checked by their size");
            }
            Stmt::Initialize { targets, .. } => targets.iter().for_each(|t| self.target(t, v_)),
            Stmt::If { cond, .. } => self.cond(cond, &[], &[], v_),
            Stmt::Evaluate { subjects, whens, .. } => {
                for s in subjects {
                    match s {
                        EvalSubject::Expr { expr } => {
                            let text = whens.iter().flat_map(|w| &w.conditions).flatten().any(|o| {
                                matches!(o, EvalObject::Value { from: Expr::Operand { operand }, .. } if !self.m.is_number(operand))
                            });
                            match expr {
                                Expr::Operand { operand } => op(self, operand, !text, v_),
                                e => self.expr(e, &[], &[], v_),
                            }
                        }
                        EvalSubject::Cond { cond } => self.cond(cond, &[], &[], v_),
                        _ => {}
                    }
                }
                let first = v_.len();
                let mut guard = vec![];
                for objs in whens.iter().flat_map(|w| &w.conditions) {
                    if let Some(c) = when_cond(subjects, objs) {
                        let mut w = vec![];
                        self.cond(&c, &[], &guard, &mut w);
                        for n in w {
                            if !v_[..first].iter().any(|x| x.bad == n.bad) {
                                v_.push(n);
                            }
                        }
                        guard.push(not(c));
                    }
                }
            }
            Stmt::Perform { kind: PerformKind::Times { count }, .. } => op(self, count, true, v_),
            Stmt::GoTo { depending: Some(d), .. } => self.ident(d, true, &[], &[], v_),
            Stmt::Call { program, using, returning, .. } => {
                if marker(&st.stmt).is_none() {
                    op(self, program, false, v_);
                }
                for a in using {
                    if let Some(o) = &a.value {
                        op(self, o, false, v_);
                    }
                }
                returning.iter().for_each(|t| self.target(t, v_));
            }
            Stmt::String { sources, into, pointer, .. } => {
                for s in sources {
                    s.items.iter().chain(&s.delimiter).for_each(|o| op(self, o, false, v_));
                }
                self.target(into, v_);
                pointer.iter().for_each(|p| self.ident(p, true, &[], &[], v_));
            }
            Stmt::Unstring { source, delimiters, into, pointer, tallying, counts, .. } => {
                op(self, source, false, v_);
                delimiters.iter().filter_map(|d| d.value.as_ref()).for_each(|o| op(self, o, false, v_));
                for t in into {
                    self.target(&t.target, v_);
                    t.delimiter_in.iter().chain(&t.count_in).for_each(|t| self.target(t, v_));
                }
                pointer.iter().chain(tallying).chain(counts).for_each(|p| self.ident(p, true, &[], &[], v_));
            }
            Stmt::Inspect { target, tallying, .. } => {
                op(self, target, false, v_);
                tallying.iter().for_each(|t| self.ident(&t.counter, true, &[], &[], v_));
            }
            Stmt::Set { targets, action } => {
                for t in targets {
                    if let Operand::Ident { ident } = t {
                        self.target(ident, v_);
                    }
                }
                if let SetAction::To { value } | SetAction::UpBy { value } | SetAction::DownBy { value } = action {
                    op(self, value, true, v_);
                }
            }
            Stmt::Search { table, varying, whens, all, .. } => {
                let mut own: Vec<String> = self.m.find(table).map(|t| self.m.items[t].indexes.clone()).unwrap_or_default();
                if let (false, Some(ix)) = (*all, own.first()) {
                    let ix = Ident::simple(ix, pos);
                    let what = format!("SEARCH {} starts at an index below 1", table.name);
                    self.need(v_, &[], rel(ident_expr(&ix), RelOp::Lt, num_expr(1)), "subscript", what, vec![]);
                }
                own.extend(varying.iter().map(|x| x.name.clone()));
                for w in whens {
                    self.cond(&w.cond, &own, &[], v_);
                }
            }
            Stmt::Read { into, .. } | Stmt::Return { into, .. } => into.iter().for_each(|t| self.target(t, v_)),
            Stmt::Write { from, .. } | Stmt::Rewrite { from, .. } | Stmt::Release { from, .. } => {
                from.iter().for_each(|o| op(self, o, false, v_))
            }
            _ => {}
        }
        v
    }

    fn place(&mut self, pos: Pos, needs: Vec<Need>) -> Vec<Statement> {
        if !self.implicit {
            return vec![];
        }
        needs
            .into_iter()
            .map(|n| {
                let c = self.check(pos, n.kind, n.what, n.shown);
                let bad = n.guard.into_iter().rev().fold(n.bad, |b, g| and(g, b));
                let fail = call(format!("FAIL:{}", c), pos);
                if bad == always() {
                    fail
                } else {
                    if_then(pos, bad, vec![fail])
                }
            })
            .collect()
    }

    /// A claim's condition, with what reading it needs.
    fn claim(&mut self, n: usize, cond: &Cond, whose: &str) -> Claim {
        let (word, pos, text) = self.d.claims[n].clone();
        let kind = match word.as_str() {
            "REQUIRES" => "requires",
            "ENSURES" => "ensures",
            "INVARIANT" => "invariant",
            _ => "assert",
        };
        let mut v = vec![];
        self.cond(cond, &[], &[], &mut v);
        let mut bad = not(cond.clone());
        for n in v.into_iter().rev() {
            let b = n.guard.into_iter().rev().fold(n.bad, |b, g| and(g, b));
            bad = or(b, bad);
        }
        let what = format!("{}{} {} doesn't hold", if whose.is_empty() { String::new() } else { format!("{}: ", whose) }, word, text);
        let check = self.check(pos, kind, what, vec![]);
        Claim { check, bad, cond: cond.clone() }
    }

    fn body(&mut self, v: &mut Vec<Statement>) {
        let old = std::mem::take(v);
        for mut st in old {
            let pos = st.pos;
            // a file operation that nothing looks at
            if let Stmt::If { cond, then: Branch::Statements { body }, .. } = &st.stmt {
                if let Some((_, what)) = body.first().and_then(|b| marker(&b.stmt)).filter(|m| m.0 == "IO") {
                    let shown = crate::io::status(cond).into_iter().collect();
                    let c = self.check(pos, "io", format!("{} failed, and nothing handles it", what), shown);
                    v.push(if_then(pos, cond.clone(), vec![call(format!("FAIL:{}", c), pos)]));
                    continue;
                }
            }
            // claims and MATCH
            if let Some((n, c)) = as_claim(&st) {
                let word = self.d.claims[n].0.clone();
                if word == "ASSERT" {
                    let c = self.claim(n, &c, "");
                    v.push(if_then(pos, c.bad, vec![call(format!("FAIL:{}", c.check), pos)]));
                } else {
                    let place = match word.as_str() {
                        "REQUIRES" | "ENSURES" => "at the start of a paragraph",
                        _ => "at the start of a PERFORM loop's body",
                    };
                    self.err(pos, format!("{} goes {}", word, place));
                }
                continue;
            }
            match marker(&st.stmt) {
                Some((k, _)) if k == "CHANGES" => {
                    self.err(pos, "CHANGES goes at the start of a paragraph");
                    continue;
                }
                Some((k, n)) if k == "NOCASE" => {
                    let name = &self.d.nocase[n.parse::<usize>().unwrap()];
                    let Stmt::Call { using, .. } = &st.stmt else { unreachable!() };
                    let shown = using.iter().filter_map(|a| match &a.value {
                        Some(Operand::Ident { ident }) => Some(ident.clone()),
                        _ => None,
                    });
                    let c = self.check(pos, "match", format!("MATCH {}: no case for", name), shown.collect());
                    v.push(call(format!("FAIL:{}", c), pos));
                    continue;
                }
                _ => {}
            }
            self.lost_decimals(&st);
            let needs = if self.implicit { self.needs(&st) } else { vec![] };
            let pre = self.place(pos, needs);
            v.extend(pre);
            let mut claims = vec![];
            if let Stmt::Perform { kind, body: Some(b), .. } = &mut st.stmt {
                while let (false, Some(c)) = (matches!(kind, PerformKind::Once), b.first().and_then(as_claim)) {
                    if self.d.claims[c.0].0 != "INVARIANT" && self.d.claims[c.0].0 != "DECREASES" {
                        break;
                    }
                    claims.push(c);
                    b.remove(0);
                }
            }
            for b in children_mut(&mut st.stmt) {
                self.body(b);
            }
            if self.implicit {
                self.handlers(&mut st);
            }
            if let Stmt::Perform { kind, .. } = &st.stmt {
                if !matches!(kind, PerformKind::Once) {
                    v.extend(self.perform(&mut st, claims));
                }
            }
            v.push(st);
        }
    }

    /// SIZE ERROR and OVERFLOW phrases for the statements without one.
    fn handlers(&mut self, st: &mut Statement) {
        let pos = st.pos;
        let what = match &st.stmt {
            Stmt::Add { .. } | Stmt::Subtract { .. } | Stmt::Multiply { .. } | Stmt::Divide { .. } | Stmt::Compute { .. } => {
                let names: Vec<String> = self
                    .m
                    .writes(&st.stmt)
                    .iter()
                    .filter_map(|(id, _)| self.m.find(id))
                    .map(|i| self.m.show(i))
                    .collect();
                Some((HandlerKind::SizeError, "size", format!("{} can't hold the result", names.join(" or "))))
            }
            Stmt::String { into, .. } => Some((HandlerKind::Overflow, "overflow", format!("STRING doesn't fit in {}", into.name))),
            Stmt::Unstring { .. } => Some((HandlerKind::Overflow, "overflow", "UNSTRING has text left over".to_string())),
            _ => None,
        };
        let Some((kind, k, what)) = what else { return };
        let hs = handlers_mut(&mut st.stmt).unwrap();
        if hs.iter().any(|h| h.kind == kind && !h.not) {
            return;
        }
        let c = self.out.checks.len();
        hs.insert(0, Handler { kind, not: false, body: vec![call(format!("FAIL:{}", c), pos)] });
        self.check(pos, k, what, vec![]);
    }

    /// A loop: its invariants, and checks on its condition and its counter.
    fn perform(&mut self, st: &mut Statement, claims: Vec<(usize, Cond)>) -> Vec<Statement> {
        let pos = st.pos;
        let strict = self.strict;
        let Stmt::Perform { target, kind, body } = &mut st.stmt else { unreachable!() };
        if matches!(kind, PerformKind::Varying { clauses, .. } if clauses.len() > 1) && !claims.is_empty() {
            self.err(pos, "INVARIANT and DECREASES don't work in PERFORM VARYING ... AFTER; write nested PERFORMs");
        }
        let mut pre = vec![];
        let mut info = Loop { was: None, lead: 0, invariants: vec![], decreases: None };
        {
            for (n, c) in claims {
                if self.d.claims[n].0 == "DECREASES" {
                    let Cond::Relation { left, right: Expr::Operand { operand: Operand::Ident { ident } }, .. } = c else { continue };
                    let what = format!("DECREASES {}: it went below zero or didn't get smaller", self.d.claims[n].2);
                    let k = self.check(self.d.claims[n].1, "decreases", what, vec![]);
                    info.decreases = Some((k, left, ident));
                } else {
                    let c = self.claim(n, &c, "");
                    info.invariants.push(c);
                }
            }
        }
        let mut lead: Vec<Statement> = vec![];
        let mut tail: Vec<Statement> = vec![];
        if self.implicit {
            let (test_after, until) = match kind {
                PerformKind::Until { test_after, cond } => (*test_after, Some(cond.clone())),
                PerformKind::Varying { test_after, clauses } => {
                    self.lost_steps(pos, clauses);
                    let mut needs = vec![];
                    for c in clauses.iter() {
                        self.target(&c.var, &mut needs);
                        self.expr(&c.from, &[], &[], &mut needs);
                        self.expr(&c.by, &[], &[], &mut needs);
                        if let Expr::Operand { operand } = &c.from {
                            self.move_needs(pos, operand, &c.var, &mut needs);
                        }
                    }
                    pre = self.place(pos, needs);
                    if clauses.len() == 1 {
                        (*test_after, Some(clauses[0].until.clone()))
                    } else {
                        let mut needs = vec![];
                        for c in clauses.iter() {
                            self.cond(&c.until, &[], &[], &mut needs);
                        }
                        if !needs.is_empty() {
                            let m = "the conditions of a PERFORM VARYING ... AFTER can't be checked when they use subscripts, division or unchecked data; write nested PERFORMs";
                            if strict {
                                self.err(pos, m);
                            } else {
                                self.note(pos, m);
                            }
                        }
                        for c in clauses.iter() {
                            if let Some(t) = self.m.find(&c.var) {
                                if matches!(&self.m.items[t].ty, Ty::Num(n) if !n.index) && !self.stays_in(&c.until, &c.var, t, &c.by) {
                                    self.note(pos, format!("PERFORM VARYING ... AFTER: that {} can hold the step past its last value isn't checked", self.m.show(t)));
                                }
                            }
                        }
                        (*test_after, None)
                    }
                }
                _ => (false, None),
            };
            if let Some(until) = until {
                let mut needs = vec![];
                self.cond(&until, &[], &[], &mut needs);
                let moved = !needs.is_empty();
                if moved {
                    let mut c = self.place(pos, needs);
                    c.push(if_then(pos, until.clone(), vec![stmt(pos, Stmt::Exit { kind: ExitKind::Perform { cycle: false } })]));
                    if test_after {
                        tail = c;
                    } else {
                        lead = c;
                    }
                }
                if let PerformKind::Varying { clauses, .. } = &*kind {
                    let mut needs = vec![];
                    let c = &clauses[0];
                    if let Some(t) = self.m.find(&c.var) {
                        self.step_need(c, t, &mut needs);
                    }
                    if test_after && !moved {
                        needs.iter_mut().for_each(|n| n.guard.insert(0, not(until.clone())));
                    }
                    tail.extend(self.place(pos, needs));
                }
                if moved {
                    info.was = Some((target.clone(), kind.clone()));
                    match kind {
                        PerformKind::Varying { clauses, .. } => clauses[0].until = never(),
                        k => *k = PerformKind::Until { test_after: false, cond: never() },
                    }
                } else if !tail.is_empty() && target.is_some() {
                    info.was = Some((target.clone(), kind.clone()));
                }
            }
        }
        if info.was.is_none() && lead.is_empty() && tail.is_empty() && info.invariants.is_empty() && info.decreases.is_none() {
            return pre;
        }
        if let Some(t) = target.take() {
            *body = Some(vec![stmt(pos, Stmt::Perform { target: Some(t), kind: PerformKind::Once, body: None })]);
        }
        let b = body.get_or_insert_with(Vec::new);
        if !tail.is_empty() {
            before_cycle(b, &tail);
            b.extend(tail);
        }
        info.lead = lead.len();
        lead.append(b);
        *b = lead;
        b.insert(0, call(format!("LOOP:{}", self.out.loops.len()), pos));
        self.out.loops.push(info);
        pre
    }

    /// `VAR + BY` has to fit VAR.
    fn step_need(&self, c: &VaryingClause, t: usize, v: &mut Vec<Need>) {
        let Ty::Num(n) = &self.m.items[t].ty else { return };
        if n.index {
            return;
        }
        let next = bin(BinOp::Add, ident_expr(&c.var), c.by.clone());
        let hi = rel(next.clone(), RelOp::Gt, scaled(n.hi, n.scale));
        let lo = rel(next, RelOp::Lt, scaled(n.lo, n.scale));
        let bad = match const_int(&c.by) {
            Some(b) if b >= 0 => hi,
            Some(_) => lo,
            None => or(hi, lo),
        };
        let what = format!("{} can't hold its next value in this PERFORM VARYING", self.m.show(t));
        self.need(v, &[], bad, "size", what, vec![c.var.clone()]);
    }

    /// `UNTIL VAR > limit` where the limit and a step fit VAR.
    fn stays_in(&self, until: &Cond, var: &Ident, t: usize, by: &Expr) -> bool {
        let Ty::Num(n) = &self.m.items[t].ty else { return false };
        let (Some(by), Cond::Relation { left, op: RelOp::Gt | RelOp::Ge, right }) = (const_int(by), until) else { return false };
        let limit = match right {
            Expr::Operand { operand: Operand::Ident { ident } } => match self.m.find(ident).map(|i| &self.m.items[i].ty) {
                Some(Ty::Num(m)) if m.scale == 0 => m.hi,
                _ => return false,
            },
            e => match const_int(e) {
                Some(k) => k,
                None => return false,
            },
        };
        *left == ident_expr(var) && n.scale == 0 && by > 0 && limit + by <= n.hi
    }
}

/// `IF cond CALL "CPP:CLAIM:n" END-IF`: (n, cond).
fn as_claim(st: &Statement) -> Option<(usize, Cond)> {
    let Stmt::If { cond, then: Branch::Statements { body }, otherwise: None } = &st.stmt else { return None };
    let (k, n) = marker(&body.first()?.stmt)?;
    (k == "CLAIM").then(|| (n.parse().unwrap(), cond.clone()))
}

/// Put `ins` before every EXIT PERFORM CYCLE that belongs to this loop.
fn before_cycle(v: &mut Vec<Statement>, ins: &[Statement]) {
    let old = std::mem::take(v);
    for mut st in old {
        if matches!(st.stmt, Stmt::Exit { kind: ExitKind::Perform { cycle: true } }) {
            v.extend(ins.iter().cloned());
        } else if !matches!(&st.stmt, Stmt::Perform { .. }) {
            for b in children_mut(&mut st.stmt) {
                before_cycle(b, ins);
            }
        }
        v.push(st);
    }
}

fn each_para(prog: &mut Program, f: &mut dyn FnMut(usize, &str, &mut Paragraph)) {
    let mut n = 0;
    if let Some(pd) = &mut prog.procedure {
        for s in &mut pd.sections {
            for p in &mut s.paragraphs {
                f(n, &s.name, p);
                n += 1;
            }
        }
    }
}

pub fn instrument(prog: &mut Program, m: &Model, d: &Desugared, implicit: bool, strict: bool) -> Instrumented {
    let mut variants = HashMap::new();
    for u in &d.unions {
        for (v, _) in &u.variants {
            variants.insert(v.clone(), (u.name.clone(), u.tag.clone()));
        }
    }
    let mut ins = Ins { m, d, implicit, strict, late: Default::default(), out: Instrumented { implicit, ..Default::default() }, variants };
    each_para(prog, &mut |ix, _, p| {
        let label = if p.name.is_empty() { "the program".to_string() } else { p.name.clone() };
        let mut c = Contract { pos: p.pos, ..Default::default() };
        let mut any = false;
        // the contract: what stands before the first other statement
        'head: for se in &mut p.sentences {
            while let Some(st) = se.statements.first() {
                let pos = st.pos;
                if let Some((n, cond)) = as_claim(st) {
                    match d.claims[n].0.as_str() {
                        "REQUIRES" => c.requires.push(ins.claim(n, &cond, &label)),
                        "ENSURES" => c.ensures.push(ins.claim(n, &cond, &label)),
                        _ => break 'head,
                    }
                } else if let Stmt::Move { from: Operand::Ident { ident }, to, .. } = &st.stmt {
                    if !to[0].name.contains("CPP-OLD-") {
                        break 'head;
                    }
                    c.olds.push((to[0].clone(), ident.clone()));
                } else if marker(&st.stmt).map(|k| k.0 == "CHANGES").unwrap_or(false) {
                    let Stmt::Call { using, .. } = &st.stmt else { unreachable!() };
                    let l = c.changes.get_or_insert_with(Vec::new);
                    for a in using {
                        match &a.value {
                            Some(Operand::Ident { ident }) if ins.m.find(ident).is_some() => l.push(ident.clone()),
                            _ => ins.err(pos, "CHANGES names data items"),
                        }
                    }
                } else {
                    break 'head;
                }
                any = true;
                se.statements.remove(0);
            }
        }
        p.sentences.retain(|s| !s.statements.is_empty());
        for se in &mut p.sentences {
            ins.body(&mut se.statements);
        }
        if any {
            ins.out.contracts.insert(ix, c);
        }
    });
    let mut out = ins.out;
    out.errors.extend(ins.late.into_inner());
    if let Some(pd) = &prog.procedure {
        let paras = paragraphs(pd);
        for (&ix, c) in &out.contracts {
            let p = &paras[ix];
            if !c.ensures.is_empty() {
                each(&p.body, &mut |s| {
                    if matches!(s.stmt, Stmt::GoTo { .. }) {
                        out.errors.push((s.pos, format!("{} has ENSURES, so it can't leave by GO TO", p.name)));
                    }
                });
            }
            let Some(ch) = &c.changes else { continue };
            let mut allowed = BTreeSet::new();
            for id in ch {
                allowed.extend(m.touched(m.find(id).unwrap()));
            }
            let mut seen = HashSet::from([ix]);
            let mut w = BTreeSet::new();
            all_writes(m, &paras, &p.body, &mut seen, &mut w);
            let extra: Vec<String> = w
                .difference(&allowed)
                .filter_map(|&i| m.items[i].name.clone())
                .filter(|n| !n.contains("CPP-") && !d.owned(n) && !m.statuses.contains(n))
                .collect();
            if !extra.is_empty() {
                let who = if p.name.is_empty() { "the program" } else { &p.name };
                out.errors.push((c.pos, format!("{} also changes {}, which its CHANGES doesn't list", who, extra.join(", "))));
            }
        }
    }
    if let Some(pd) = &prog.procedure {
        routines(m, &paragraphs(pd), d, &mut out);
    }
    for c in &mut out.checks {
        c.what = plain(&c.what);
    }
    for (_, m) in out.notes.iter_mut().chain(&mut out.errors) {
        *m = plain(m);
    }
    out.errors.sort_by_key(|(p, _)| (p.file, p.line, p.col));
    out.errors.dedup();
    out
}

/// A PERFORMed ROUTINE changes its own items and what its CHANGES lists, comes back by itself, and
/// isn't performed again before it has: its items are there once.
fn routines(m: &Model, paras: &[Para], d: &Desugared, out: &mut Instrumented) {
    for (ix, p) in paras.iter().enumerate() {
        let Some(name) = d.performed.iter().find(|r| p.name == **r) else { continue };
        let inner = format!("{}--", name);
        for q in paras.iter().filter(|q| q.name == *name || q.name.starts_with(&inner)) {
            each(&q.body, &mut |s| {
                if matches!(s.stmt, Stmt::GoTo { .. }) {
                    out.errors.push((s.pos, format!("GO TO doesn't work in ROUTINE {}, which is PERFORMed", name)));
                }
            });
        }
        let mut todo = vec![ix];
        let mut seen = HashSet::new();
        while let Some(k) = todo.pop() {
            each(&paras[k].body, &mut |s| {
                if let Stmt::Perform { target: Some(t), .. } = &s.stmt {
                    let Some(a) = paras.iter().position(|q| q.name == t.from) else { return };
                    let b = t.thru.as_ref().and_then(|t| paras.iter().position(|q| q.name == *t)).unwrap_or(a);
                    for n in a..=b.max(a) {
                        if n == ix {
                            out.errors.push((s.pos, format!("ROUTINE {} performs itself here; its data is there only once", name)));
                        }
                        if seen.insert(n) {
                            todo.push(n);
                        }
                    }
                }
            });
        }
        if out.contracts.get(&ix).map(|c| c.changes.is_some()).unwrap_or(false) {
            continue;
        }
        let mut w = BTreeSet::new();
        all_writes(m, paras, &p.body, &mut HashSet::from([ix]), &mut w);
        let extra: Vec<String> =
            w.iter().filter_map(|&i| m.items[i].name.clone()).filter(|n| !n.contains("CPP-") && !d.owned(n) && !m.statuses.contains(n)).collect();
        if !extra.is_empty() {
            out.errors.push((p.pos, format!("ROUTINE {} changes {}, which isn't its own: say so with CHANGES", name, extra.join(", "))));
        }
    }
}

/// `R--X`, a ROUTINE's or MODULE's own item, as people know it: `X IN R`.
pub fn plain(s: &str) -> String {
    let mut out = String::new();
    let word = |c: char| c.is_ascii_alphanumeric() || c == '-' || c == '_';
    let mut rest = s;
    while let Some(a) = rest.find(word) {
        let b = rest[a..].find(|c| !word(c)).map_or(rest.len(), |n| a + n);
        out += &rest[..a];
        match rest[a..b].split_once("--") {
            Some((r, x)) if !r.is_empty() && !x.is_empty() => out += &format!("{} IN {}", x, r),
            _ => out += &rest[a..b],
        }
        rest = &rest[b..];
    }
    out + rest
}

/// Every statement, nested ones included.
pub fn each<'s>(v: &'s [Statement], f: &mut dyn FnMut(&'s Statement)) {
    for s in v {
        f(s);
        for b in children(&s.stmt) {
            each(b, f);
        }
    }
}

// ---------------------------------------------------------------- weaving

struct Weaver<'a> {
    m: &'a Model,
    ins: &'a Instrumented,
    proved: &'a HashSet<usize>,
    files: &'a [String],
    program_ensures: Vec<Claim>,
}

impl Weaver<'_> {
    fn panic(&self, n: usize, pos: Pos) -> Vec<Statement> {
        let c = &self.ins.checks[n];
        let mut items = vec![];
        let text = |s: String| Operand::Literal { lit: lit(&s) };
        if c.kind == "match" {
            items.push(text(format!("panic: {} ", c.what)));
            items.extend(c.shown.iter().map(|i| Operand::Ident { ident: i.clone() }));
        } else {
            let f = self.files.get(c.pos.file as usize).map(|s| s.as_str()).unwrap_or("?");
            let f = f.rsplit(['/', '\\']).next().unwrap_or(f);
            let mut s = format!("panic: {}:{}: {}", f, c.pos.line, c.what);
            for i in &c.shown {
                items.push(text(format!("{} ({} is ", s, plain(&printer::ident(i)))));
                items.push(Operand::Ident { ident: i.clone() });
                s = ")".into();
            }
            items.push(text(s));
        }
        vec![
            stmt(pos, Stmt::Display { items, upon: Some("SYSERR".into()), no_advancing: false, handlers: vec![] }),
            stmt(
                pos,
                Stmt::Move {
                    corresponding: false,
                    from: Operand::Literal { lit: Literal { text: "2".into(), kind: LitKind::Numeric, value: "2".into() } },
                    to: vec![Ident::simple("RETURN-CODE", pos)],
                },
            ),
            stmt(pos, Stmt::Stop { kind: StopKind::Run { returning: None } }),
        ]
    }

    fn claim(&self, c: &Claim, pos: Pos) -> Option<Statement> {
        (!self.proved.contains(&c.check)).then(|| {
            let mut bad = c.bad.clone();
            self.spell(&mut bad);
            if_then(pos, bad, self.panic(c.check, pos))
        })
    }

    fn fails(&self, st: &Statement) -> Option<usize> {
        marker(&st.stmt).filter(|(k, _)| k == "FAIL").map(|(_, n)| n.parse().unwrap())
    }

    /// A check whose failure is proved impossible.
    fn is_dropped(&self, st: &Statement) -> bool {
        match &st.stmt {
            Stmt::If { then: Branch::Statements { body }, otherwise: None, .. } => {
                body.len() == 1 && self.fails(&body[0]).map(|n| self.proved.contains(&n)).unwrap_or(false)
            }
            _ => false,
        }
    }

    /// `CPP-FITS` as COBOL.
    fn spell(&self, c: &mut Cond) {
        let new = match c {
            Cond::And { left, right } | Cond::Or { left, right } => {
                self.spell(left);
                self.spell(right);
                return;
            }
            Cond::Not { cond } => return self.spell(cond),
            Cond::Class { operand: Expr::Operand { operand: Operand::Ident { ident } }, class: ClassTest::Named { name }, .. } if name == FITS => {
                let ty = self.m.find(ident).map(|i| &self.m.items[i].ty);
                match ty {
                    Some(Ty::Num(n)) if n.binary => {
                        let x = ident_expr(ident);
                        or(rel(x.clone(), RelOp::Lt, scaled(n.lo, n.scale)), rel(x, RelOp::Gt, scaled(n.hi, n.scale)))
                    }
                    _ => Cond::Class { operand: ident_expr(ident), class: ClassTest::Numeric, not: true },
                }
            }
            _ => return,
        };
        *c = new;
    }

    fn body(&self, v: &mut Vec<Statement>, exits: &[Claim]) {
        let old = std::mem::take(v);
        for mut st in old {
            let pos = st.pos;
            if self.is_dropped(&st) {
                continue;
            }
            if let Stmt::If { cond, then: Branch::Statements { body }, .. } = &mut st.stmt {
                if body.first().and_then(|s| self.fails(s)).is_some() {
                    self.spell(cond);
                }
            }
            if let Some(n) = self.fails(&st) {
                if self.proved.contains(&n) {
                    // unreachable; leaves its WHEN or phrase with nothing to do
                    v.push(stmt(pos, Stmt::Continue));
                } else {
                    v.extend(self.panic(n, pos));
                }
                continue;
            }
            match &st.stmt {
                Stmt::Exit { kind: ExitKind::Paragraph | ExitKind::Section } => {
                    v.extend(exits.iter().filter_map(|c| self.claim(c, pos)))
                }
                Stmt::Exit { kind: ExitKind::Program { .. } } | Stmt::GoBack { .. } | Stmt::Stop { kind: StopKind::Run { .. } } => {
                    v.extend(self.program_ensures.iter().filter_map(|c| self.claim(c, pos)))
                }
                _ => {}
            }
            // SIZE ERROR phrases that can't happen
            if let Some(hs) = handlers_mut(&mut st.stmt) {
                hs.retain(|h| !(h.body.len() == 1 && self.fails(&h.body[0]).map(|n| self.proved.contains(&n)).unwrap_or(false)));
            }
            if let Stmt::Perform { target, kind, body: Some(b) } = &mut st.stmt {
                if let Some(("LOOP", n)) = b.first().and_then(|s| marker(&s.stmt)).as_ref().map(|(k, n)| (k.as_str(), n)) {
                    let l = &self.ins.loops[n.parse::<usize>().unwrap()];
                    b.remove(0);
                    let mut lead: Vec<Statement> = b.drain(..l.lead).collect();
                    let live = |v: &[Statement]| {
                        let mut any = false;
                        each(v, &mut |s| any |= self.fails(s).map(|n| !self.proved.contains(&n)).unwrap_or(false));
                        any
                    };
                    let after = match &l.was {
                        Some((_, PerformKind::Until { test_after, .. })) | Some((_, PerformKind::Varying { test_after, .. })) => *test_after,
                        _ => false,
                    };
                    let moved = l.was.is_some() && matches!(kind, PerformKind::Until { cond, .. } if *cond == never())
                        || matches!(kind, PerformKind::Varying { clauses, .. } if clauses[0].until == never());
                    let mut claims: Vec<Statement> = vec![];
                    for c in &l.invariants {
                        claims.extend(self.claim(c, self.ins.checks[c.check].pos));
                    }
                    if let Some((k, e, keep)) = l.decreases.as_ref().filter(|d| !self.proved.contains(&d.0)) {
                        let p = self.ins.checks[*k].pos;
                        let bad = or(rel(e.clone(), RelOp::Lt, num_expr(0)), rel(e.clone(), RelOp::Ge, ident_expr(keep)));
                        claims.push(if_then(p, bad, self.panic(*k, p)));
                        claims.push(stmt(
                            p,
                            Stmt::Compute {
                                targets: vec![Target { ident: keep.clone(), rounded: None }],
                                expr: e.clone(),
                                handlers: vec![],
                            },
                        ));
                        v.push(stmt(
                            p,
                            Stmt::Move {
                                corresponding: false,
                                from: Operand::Literal { lit: Literal { text: "999999999999999999".into(), kind: LitKind::Numeric, value: "999999999999999999".into() } },
                                to: vec![keep.clone()],
                            },
                        ));
                    }
                    if let Some((t, k)) = &l.was {
                        let still = if after { live(b) } else { live(&lead) };
                        if moved && !still && !after {
                            // every check on the condition is proved: as it was written
                            lead.clear();
                            *kind = k.clone();
                        }
                        if claims.is_empty() && lead.is_empty() && !live(b) && t.is_some() && (!moved || !after) {
                            *target = t.clone();
                            *kind = k.clone();
                            st = stmt(pos, Stmt::Perform { target: t.clone(), kind: k.clone(), body: None });
                            v.push(st);
                            continue;
                        }
                    }
                    lead.append(&mut claims);
                    lead.append(b);
                    *b = lead;
                }
            }
            for b in children_mut(&mut st.stmt) {
                self.body(b, exits);
                if b.is_empty() {
                    b.push(stmt(pos, Stmt::Continue));
                }
            }
            v.push(st);
        }
    }
}

/// Give items without a VALUE the one that the proofs count on, whatever the compiler's options say.
fn first_values(v: &mut [DataItem]) {
    for it in v {
        if it.redefines.is_some() || it.external || it.based || it.value.is_some() || it.constant.is_some() || matches!(it.level, 66 | 78 | 88) {
            continue;
        }
        if it.children.iter().any(|c| !matches!(c.level, 66 | 88)) {
            first_values(&mut it.children);
            continue;
        }
        let fig = match crate::model::ty_of(it) {
            Ty::Num(n) if !n.index => Figurative::Zero,
            Ty::Text => Figurative::Space,
            _ => continue,
        };
        it.value = Some(Value::Figurative { fig, all: false });
    }
}

/// The program with its checks and contracts as plain COBOL; checks in `proved` are left out.
pub fn weave(prog: &mut Program, m: &Model, ins: &Instrumented, proved: &HashSet<usize>, files: &[String]) {
    let mut w = Weaver { m, ins, proved, files, program_ensures: vec![] };
    if ins.implicit {
        first_values(&mut prog.data.working_storage);
        first_values(&mut prog.data.local_storage);
    }
    if let Some(c) = ins.contracts.get(&0) {
        let first = prog.procedure.as_ref().and_then(|p| p.sections.first()).and_then(|s| s.paragraphs.first());
        if first.map(|p| p.name.is_empty()).unwrap_or(false) {
            w.program_ensures = c.ensures.clone();
        }
    }
    each_para(prog, &mut |ix, _, p| {
        let c = ins.contracts.get(&ix);
        let whole = p.name.is_empty() && ix == 0;
        let exits: Vec<Claim> = c.filter(|_| !whole).map(|c| c.ensures.clone()).unwrap_or_default();
        for se in &mut p.sentences {
            w.body(&mut se.statements, &exits);
        }
        let Some(c) = c else { return };
        let mut head: Vec<Statement> = c.requires.iter().filter_map(|r| w.claim(r, c.pos)).collect();
        let used: String = c.ensures.iter().filter(|e| !proved.contains(&e.check)).map(|e| cond_text(&e.bad)).collect::<Vec<_>>().join(" ");
        for (o, x) in &c.olds {
            if used.contains(&o.name) {
                head.push(stmt(c.pos, Stmt::Move { corresponding: false, from: Operand::Ident { ident: x.clone() }, to: vec![o.clone()] }));
            }
        }
        if !head.is_empty() {
            p.sentences.insert(0, Sentence { statements: head, pos: c.pos });
        }
        let tail: Vec<Statement> = exits.iter().filter_map(|e| w.claim(e, c.pos)).collect();
        if !tail.is_empty() {
            p.sentences.push(Sentence { statements: tail, pos: c.pos });
        }
    });
    if !w.program_ensures.is_empty() {
        // running off the end of the program is leaving it too
        let pos = prog.pos;
        if let Some(pd) = &mut prog.procedure {
            let mut body: Vec<Statement> = w.program_ensures.iter().filter_map(|c| w.claim(c, pos)).collect();
            if !body.is_empty() {
                body.push(stmt(pos, Stmt::GoBack { returning: None }));
                let p = Paragraph { name: "CPP-END".into(), sentences: vec![Sentence { statements: body, pos }], pos };
                let at = pd.sections.iter().position(|s| s.paragraphs.iter().any(|p| p.name == "CPP-GUARD"));
                match at {
                    Some(s) => {
                        let k = pd.sections[s].paragraphs.iter().position(|p| p.name == "CPP-GUARD").unwrap();
                        pd.sections[s].paragraphs.insert(k, p);
                    }
                    None => pd.sections.last_mut().unwrap().paragraphs.push(p),
                }
            }
        }
    }
}
