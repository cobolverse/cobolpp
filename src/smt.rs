//! Terms for the solver, and the solver: Z3 as a separate process that reads
//! SMT-LIB. Numbers are whole numbers; each term carries bounds that hold
//! wherever the path condition it was made under holds.

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;

/// A whole number.
#[derive(Debug, Clone, PartialEq)]
pub struct T {
    pub s: Rc<str>,
    pub lo: Option<i128>,
    pub hi: Option<i128>,
}

/// A truth value: "true", "false" or a term.
pub type B = Rc<str>;

pub fn yes() -> B {
    "true".into()
}
pub fn no() -> B {
    "false".into()
}

impl T {
    pub fn int(n: i128) -> T {
        let s = if n < 0 { format!("(- {})", n.unsigned_abs()) } else { n.to_string() };
        T { s: s.into(), lo: Some(n), hi: Some(n) }
    }
    pub fn constant(&self) -> Option<i128> {
        (self.lo.is_some() && self.lo == self.hi).then(|| self.lo.unwrap())
    }
}

fn mk(s: String, lo: Option<i128>, hi: Option<i128>) -> T {
    if let (Some(a), Some(b)) = (lo, hi) {
        if a == b {
            return T::int(a);
        }
    }
    T { s: s.into(), lo, hi }
}

fn both(a: Option<i128>, b: Option<i128>, f: impl Fn(i128, i128) -> Option<i128>) -> Option<i128> {
    f(a?, b?)
}

pub fn add(a: &T, b: &T) -> T {
    if a.constant() == Some(0) {
        return b.clone();
    }
    if b.constant() == Some(0) {
        return a.clone();
    }
    mk(format!("(+ {} {})", a.s, b.s), both(a.lo, b.lo, i128::checked_add), both(a.hi, b.hi, i128::checked_add))
}

pub fn neg(a: &T) -> T {
    mk(format!("(- {})", a.s), a.hi.and_then(i128::checked_neg), a.lo.and_then(i128::checked_neg))
}

pub fn sub(a: &T, b: &T) -> T {
    if b.constant() == Some(0) {
        return a.clone();
    }
    if a.s == b.s {
        return T::int(0);
    }
    mk(format!("(- {} {})", a.s, b.s), both(a.lo, b.hi, i128::checked_sub), both(a.hi, b.lo, i128::checked_sub))
}

fn corners(a: &T, b: &T) -> Option<(i128, i128)> {
    let (al, ah, bl, bh) = (a.lo?, a.hi?, b.lo?, b.hi?);
    let c = [al.checked_mul(bl)?, al.checked_mul(bh)?, ah.checked_mul(bl)?, ah.checked_mul(bh)?];
    Some((*c.iter().min().unwrap(), *c.iter().max().unwrap()))
}

pub fn not(a: &B) -> B {
    match &**a {
        "true" => no(),
        "false" => yes(),
        s => match s.strip_prefix("(not ").and_then(|r| r.strip_suffix(')')) {
            Some(x) if !x.contains(' ') => x.into(),
            _ => format!("(not {})", s).into(),
        },
    }
}

pub fn and(a: &B, b: &B) -> B {
    match (&**a, &**b) {
        ("false", _) | (_, "false") => no(),
        ("true", _) => b.clone(),
        (_, "true") => a.clone(),
        (x, y) if x == y => a.clone(),
        (x, y) => format!("(and {} {})", x, y).into(),
    }
}

pub fn or(a: &B, b: &B) -> B {
    match (&**a, &**b) {
        ("true", _) | (_, "true") => yes(),
        ("false", _) => b.clone(),
        (_, "false") => a.clone(),
        (x, y) if x == y => a.clone(),
        (x, y) => format!("(or {} {})", x, y).into(),
    }
}

pub fn le(a: &T, b: &T) -> B {
    if matches!((a.hi, b.lo), (Some(x), Some(y)) if x <= y) || a.s == b.s {
        return yes();
    }
    if matches!((a.lo, b.hi), (Some(x), Some(y)) if x > y) {
        return no();
    }
    format!("(<= {} {})", a.s, b.s).into()
}

pub fn lt(a: &T, b: &T) -> B {
    not(&le(b, a))
}

pub fn eq(a: &T, b: &T) -> B {
    if a.s == b.s {
        return yes();
    }
    if matches!((a.hi, b.lo), (Some(x), Some(y)) if x < y) || matches!((a.lo, b.hi), (Some(x), Some(y)) if x > y) {
        return no();
    }
    format!("(= {} {})", a.s, b.s).into()
}

pub fn ite(c: &B, a: &T, b: &T) -> T {
    match &**c {
        "true" => return a.clone(),
        "false" => return b.clone(),
        _ => {}
    }
    if a.s == b.s {
        return a.clone();
    }
    mk(
        format!("(ite {} {} {})", c, a.s, b.s),
        both(a.lo, b.lo, |x, y| Some(x.min(y))),
        both(a.hi, b.hi, |x, y| Some(x.max(y))),
    )
}

#[derive(Debug, Clone, PartialEq)]
pub enum Answer {
    /// Nothing satisfies it.
    Never,
    /// These values do.
    Yes(Vec<String>),
    Unknown,
}

pub struct Solver {
    child: Child,
    to: ChildStdin,
    from: BufReader<ChildStdout>,
    n: usize,
    products: HashMap<(Rc<str>, Rc<str>), T>,
    /// Products made in each open scope, to forget when it closes.
    scopes: Vec<Vec<(Rc<str>, Rc<str>)>>,
    pub queries: usize,
    pub version: String,
    log: Option<std::fs::File>,
    /// Z3 said something else than an answer: nothing it says counts from here on.
    broken: bool,
}

impl Solver {
    /// `z3` on PATH, or what COBOLPP_Z3 names.
    pub fn start(effort: u64) -> Result<Solver, String> {
        let exe = std::env::var("COBOLPP_Z3").unwrap_or_else(|_| "z3".into());
        let missing = |e: std::io::Error| format!("cobolpp verify needs the Z3 solver: {}: {} (apt install z3, brew install z3, or set COBOLPP_Z3)", exe, e);
        let v = Command::new(&exe).arg("--version").output().map_err(missing)?;
        let mut child = Command::new(&exe)
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(missing)?;
        let to = child.stdin.take().unwrap();
        let from = BufReader::new(child.stdout.take().unwrap());
        let version = String::from_utf8_lossy(&v.stdout).trim().to_string();
        let log = std::env::var("COBOLPP_SMT_LOG").ok().and_then(|p| std::fs::File::create(p).ok());
        let mut s = Solver { child, to, from, n: 0, products: HashMap::new(), scopes: vec![vec![]], queries: 0, version, log, broken: false };
        // rlimit counts the solver's steps, so an answer doesn't depend on how fast the machine is;
        // the time limit is only there for the rare query that rlimit doesn't stop
        s.send(&format!("(set-option :rlimit {})\n(set-option :timeout 20000)", effort * 1_000_000));
        // nl: products mean what they say. Without it only their bounds are known.
        s.send("(declare-const nl Bool)");
        Ok(s)
    }

    pub fn send(&mut self, s: &str) {
        if let Some(l) = &mut self.log {
            let _ = writeln!(l, "{}", s);
        }
        let _ = writeln!(self.to, "{}", s);
    }

    fn line(&mut self) -> String {
        let mut l = String::new();
        let _ = self.to.flush();
        if self.from.read_line(&mut l).unwrap_or(0) == 0 {
            return "unknown".into();
        }
        l.trim().to_string()
    }

    /// One whole answer in parentheses.
    fn sexp(&mut self) -> String {
        let mut all = String::new();
        loop {
            let mut l = String::new();
            let _ = self.to.flush();
            if self.from.read_line(&mut l).unwrap_or(0) == 0 {
                return all;
            }
            all.push_str(&l);
            if all.matches('(').count() == all.matches(')').count() {
                return all;
            }
        }
    }

    pub fn name(&mut self, p: &str) -> String {
        self.n += 1;
        format!("{}!{}", p, self.n)
    }

    pub fn declare(&mut self, p: &str, sort: &str) -> Rc<str> {
        let n = self.name(p);
        self.send(&format!("(declare-const {} {})", n, sort));
        n.into()
    }

    /// A name for a long term, so that terms stay small.
    pub fn define(&mut self, p: &str, sort: &str, term: &str) -> Rc<str> {
        if !term.contains(' ') {
            return term.into();
        }
        let n = self.name(p);
        self.send(&format!("(define-fun {} () {} {})", n, sort, term));
        n.into()
    }

    pub fn keep(&mut self, p: &str, t: T) -> T {
        if t.constant().is_some() || t.s.len() < 24 {
            return t;
        }
        T { s: self.define(p, "Int", &t.s), ..t }
    }

    pub fn keep_b(&mut self, b: B) -> B {
        if b.len() < 24 {
            return b;
        }
        self.define("c", "Bool", &b)
    }

    /// A number between `lo` and `hi`.
    pub fn fresh(&mut self, p: &str, lo: i128, hi: i128) -> T {
        let s = self.declare(p, "Int");
        let t = T { s, lo: Some(lo), hi: Some(hi) };
        self.send(&format!("(assert (and (<= {} {}) (<= {} {})))", T::int(lo).s, t.s, t.s, T::int(hi).s));
        t
    }

    pub fn mul(&mut self, a: &T, b: &T) -> T {
        if let (Some(x), Some(y)) = (a.constant(), b.constant()) {
            if let Some(z) = x.checked_mul(y) {
                return T::int(z);
            }
        }
        let bounds = corners(a, b);
        let (lo, hi) = (bounds.map(|b| b.0), bounds.map(|b| b.1));
        if a.constant().is_some() || b.constant().is_some() {
            for (x, y) in [(a, b), (b, a)] {
                if x.constant() == Some(1) {
                    return y.clone();
                }
            }
            return mk(format!("(* {} {})", a.s, b.s), lo, hi);
        }
        let key = if a.s <= b.s { (a.s.clone(), b.s.clone()) } else { (b.s.clone(), a.s.clone()) };
        if let Some(t) = self.products.get(&key) {
            return T { s: t.s.clone(), lo, hi };
        }
        let p = self.declare("p", "Int");
        self.send(&format!("(assert (=> nl (= {} (* {} {}))))", p, a.s, b.s));
        // McCormick's bounds: (a - al)(b - bl) >= 0 and its three relatives, wherever a and b have those bounds
        if let (Some(al), Some(ah), Some(bl), Some(bh)) = (a.lo, a.hi, b.lo, b.hi) {
            let c = |x: i128| T::int(x).s;
            let within = format!("(and (<= {} {} {}) (<= {} {} {}))", c(al), a.s, c(ah), c(bl), b.s, c(bh));
            let mut facts = vec![];
            for (x, y, op) in [(al, bl, ">="), (ah, bh, ">="), (al, bh, "<="), (ah, bl, "<=")] {
                if x.checked_mul(y).is_some() {
                    facts.push(format!("({} (+ {} (* {} {})) (+ (* {} {}) (* {} {})))", op, p, c(x), c(y), c(x), b.s, c(y), a.s));
                }
            }
            if !facts.is_empty() {
                self.send(&format!("(assert (=> {} (and {})))", within, facts.join(" ")));
            }
        }
        let t = T { s: p, lo, hi };
        self.products.insert(key.clone(), t.clone());
        self.scopes.last_mut().unwrap().push(key);
        t
    }

    pub fn push(&mut self) {
        self.send("(push)");
        self.scopes.push(vec![]);
    }

    pub fn pop(&mut self) {
        self.send("(pop)");
        for k in self.scopes.pop().unwrap() {
            self.products.remove(&k);
        }
    }

    /// Can `b` be true? `show`: terms whose values to give if so.
    pub fn can(&mut self, b: &B, show: &[Rc<str>]) -> Answer {
        if &**b == "false" {
            return Answer::Never;
        }
        if self.broken {
            return Answer::Unknown;
        }
        self.queries += 1;
        self.send(&format!("(push)\n(assert {})", b));
        let mut r = Answer::Unknown;
        // most proofs don't need to know what a product is, only how big it can get
        let has_products = !self.products.is_empty();
        for step in if has_products { &["(check-sat-assuming ((not nl)))", "(check-sat-assuming (nl))"][..] } else { &["(check-sat-assuming (nl))"][..] } {
            self.send(step);
            match self.line().as_str() {
                "unsat" => {
                    r = Answer::Never;
                    break;
                }
                "sat" if step.contains("(nl)") => {
                    let mut vals = vec![];
                    for s in show {
                        self.send(&format!("(get-value ({}))", s));
                        vals.push(value(&self.sexp()));
                    }
                    r = Answer::Yes(vals);
                }
                "sat" | "unknown" => {}
                other => {
                    eprintln!("cobolpp: z3 answered {:?}; nothing after this is proved", other);
                    self.broken = true;
                    return Answer::Unknown;
                }
            }
        }
        self.send("(pop)");
        r
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// `((x (- 5)))` to `-5`.
fn value(s: &str) -> String {
    let t = s.trim().trim_start_matches("((").trim_end_matches("))");
    let v = t.split_once(' ').map(|x| x.1).unwrap_or("").trim();
    // the term itself may hold spaces: take what follows its last closing part
    let v = if v.ends_with(')') || t.contains("(- ") {
        t.rfind("(- ").map(|i| &t[i..]).unwrap_or(v)
    } else {
        v.rsplit(' ').next().unwrap_or(v)
    };
    v.replace("(- ", "-").replace(')', "")
}
