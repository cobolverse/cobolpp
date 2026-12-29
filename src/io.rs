//! What happens when a file operation fails.
//!
//! `OR RAISE` and `ON ERROR` leave a marker and an IF behind the statement;
//! here the IF gets its condition, from the file's FILE STATUS. A strict
//! program also stops at a failure that nothing looks at, which COBOL would
//! let pass: a file without FILE STATUS gets one for that.

use crate::desugar::Desugared;
use crate::lower::{children_mut, handlers_mut, marker, parse_items, stmt};
use crate::strict::call;
use cobfront::ast::*;
use cobfront::diag::Pos;
use cobfront::printer;
use std::collections::{HashMap, HashSet};

struct File {
    status: Option<Ident>,
    /// The status item's names: itself, its parts and their conditions.
    names: HashSet<String>,
}

struct Io<'a> {
    files: HashMap<String, File>,
    records: HashMap<String, String>,
    /// Files whose unhandled failures stop the program.
    guarded: HashSet<String>,
    errors: &'a mut Vec<(Pos, String)>,
}

/// The files a statement uses, and what it is called in messages.
fn uses(s: &Stmt, records: &HashMap<String, String>) -> Option<(&'static str, Vec<String>)> {
    let of = |r: &Ident| r.qualifiers.last().filter(|q| records.values().any(|f| f == *q)).or(records.get(&r.name)).cloned();
    Some(match s {
        Stmt::Open { entries } => ("OPEN", entries.iter().flat_map(|e| e.files.clone()).collect()),
        Stmt::Close { files } => ("CLOSE", files.clone()),
        Stmt::Read { file, .. } => ("READ", vec![file.clone()]),
        Stmt::Delete { file, .. } => ("DELETE", vec![file.clone()]),
        Stmt::Start { file, .. } => ("START", vec![file.clone()]),
        Stmt::Write { record, .. } => ("WRITE", vec![of(record)?]),
        Stmt::Rewrite { record, .. } => ("REWRITE", vec![of(record)?]),
        _ => return None,
    })
}

fn text(s: &str) -> Operand {
    Operand::Literal { lit: Literal { text: format!("\"{}\"", s), kind: LitKind::Alphanumeric, value: s.into() } }
}

fn is_try(s: &Statement) -> bool {
    marker(&s.stmt).map(|m| m.0 == "TRY").unwrap_or(false)
}

/// `status` says that the statement failed, in a way none of its own phrases is for.
fn failed(status: &Ident, s: &mut Stmt) -> Cond {
    let hs = handlers_mut(s).map(|h| h.iter().filter(|h| !h.not).map(|h| h.kind).collect::<Vec<_>>()).unwrap_or_default();
    let one = || Box::new(crate::strict::num_expr(1));
    let mut first = status.clone();
    first.refmod = Some(RefMod { start: one(), length: Some(one()) });
    let isnt = |c: &str| Cond::Relation {
        left: Expr::Operand { operand: Operand::Ident { ident: first.clone() } },
        op: RelOp::Ne,
        right: Expr::Operand { operand: text(c) },
    };
    let mut c = isnt("0");
    for (k, class) in [(HandlerKind::AtEnd, "1"), (HandlerKind::InvalidKey, "2")] {
        if hs.contains(&k) {
            c = Cond::And { left: Box::new(c), right: Box::new(isnt(class)) };
        }
    }
    c
}

/// The status item that a condition made by `failed` looks at.
pub fn status(c: &Cond) -> Option<Ident> {
    match c {
        Cond::And { left, .. } => status(left),
        Cond::Relation { left: Expr::Operand { operand: Operand::Ident { ident } }, .. } => Some(Ident { refmod: None, ..ident.clone() }),
        _ => None,
    }
}

fn mentions(text: &str, names: &HashSet<String>) -> bool {
    text.to_ascii_uppercase().split(|c: char| !c.is_ascii_alphanumeric() && c != '-' && c != '_').any(|w| names.contains(w))
}

/// Does the statement decide something by the file's status?
fn looks_at(s: Option<&Statement>, names: &HashSet<String>) -> bool {
    let Some(s) = s.filter(|s| matches!(s.stmt, Stmt::If { .. } | Stmt::Evaluate { .. })) else { return false };
    let mut s = s.clone();
    children_mut(&mut s.stmt).into_iter().for_each(|b| b.clear());
    mentions(&printer::statement(&s, 0), names)
}

fn names(items: &[DataItem], n: &str, inside: bool, out: &mut HashSet<String>) {
    for it in items {
        let me = inside || it.name.as_deref() == Some(n);
        if me {
            out.extend(it.name.clone());
        }
        names(&it.children, n, me, out);
    }
}

fn each_list(v: &mut Vec<Statement>, f: &mut dyn FnMut(&mut Vec<Statement>)) {
    for s in v.iter_mut() {
        for b in children_mut(&mut s.stmt) {
            each_list(b, f);
        }
    }
    f(v);
}

impl Io<'_> {
    /// `after`: the statement that runs next. `until`: the condition that is
    /// looked at next, for the last statement of a loop.
    fn list(&mut self, v: &mut Vec<Statement>, after: Option<&Statement>, until: Option<&str>) {
        let mut old: Vec<Statement> = std::mem::take(v);
        for k in 0..old.len() {
            let next = old.get(k + 1).cloned().or(after.filter(|_| k + 1 == old.len()).cloned());
            let last = k + 1 == old.len();
            let mut st = old[k].clone();
            let pos = st.pos;
            if is_try(&st) {
                let prev = v.last_mut();
                let used = prev.as_ref().and_then(|p| uses(&p.stmt, &self.records));
                let problem = match &used {
                    None => Some("OR RAISE and ON ERROR go after OPEN, CLOSE, READ, WRITE, REWRITE, DELETE, START or the PERFORM of a ROUTINE; end a READ that has AT END with END-READ first"),
                    Some((_, f)) if f.len() != 1 => Some("OR RAISE and ON ERROR need one file for each OPEN and CLOSE"),
                    _ => None,
                };
                if let Some(p) = problem {
                    self.errors.push((pos, p.into()));
                    continue;
                }
                let ((verb, f), prev) = (used.unwrap(), prev.unwrap());
                let Some(status) = self.files.get(&f[0]).and_then(|x| x.status.clone()) else { continue };
                let line = prev.pos.line;
                let c = failed(&status, &mut prev.stmt);
                if let Some(Statement { stmt: Stmt::If { cond, then: Branch::Statements { body }, .. }, .. }) = old.get_mut(k + 1) {
                    *cond = c;
                    let set = |from: Operand, to: &str| {
                        stmt(pos, Stmt::Move { corresponding: false, from, to: vec![Ident::simple(to, pos)] })
                    };
                    body.insert(0, set(Operand::Ident { ident: status }, "ERROR-STATUS"));
                    body.insert(1, set(text(&format!("{} {} failed at line {}", verb, f[0], line)), "ERROR-TEXT"));
                }
                continue;
            }
            let loop_cond = match &st.stmt {
                Stmt::Perform { kind: PerformKind::Until { cond, .. }, .. } => Some(printer::cond(cond)),
                Stmt::Perform { kind: PerformKind::Varying { clauses, .. }, .. } => clauses.last().map(|c| printer::cond(&c.until)),
                _ => None,
            };
            for b in children_mut(&mut st.stmt) {
                self.list(b, None, loop_cond.as_deref());
            }
            let mut checks = vec![];
            if let Some((verb, files)) = uses(&st.stmt, &self.records) {
                for f in files.iter().filter(|f| self.guarded.contains(*f)) {
                    let Some(File { status: Some(status), names }) = self.files.get(f) else { continue };
                    let handled = next.as_ref().is_some_and(is_try)
                        || looks_at(next.as_ref(), names)
                        || last && until.is_some_and(|u| mentions(u, names));
                    if !handled {
                        let cond = failed(status, &mut st.stmt);
                        let body = vec![call(format!("IO:{} {}", verb, f), pos)];
                        checks.push(stmt(pos, Stmt::If { cond, then: Branch::Statements { body }, otherwise: None }));
                    }
                }
            }
            v.push(st);
            v.extend(checks);
        }
    }
}

/// Fill in what OR RAISE and ON ERROR look at, and add `IF failed CALL "CPP:IO:..."` where nothing does.
pub fn run(prog: &mut Program, d: &Desugared, strict: bool, errors: &mut Vec<(Pos, String)>) {
    let Some(pd) = &mut prog.procedure else { return };
    let mut records = HashMap::new();
    let mut sorts = HashSet::new();
    for f in &prog.data.files {
        if f.sort {
            sorts.insert(f.name.clone());
        }
        records.extend(f.records.iter().filter_map(|r| r.name.clone()).map(|r| (r, f.name.clone())));
    }
    let mut tried = HashSet::new();
    if d.errors {
        for p in pd.sections.iter_mut().flat_map(|s| &mut s.paragraphs) {
            for s in &mut p.sentences {
                each_list(&mut s.statements, &mut |v| {
                    for w in v.windows(2).filter(|w| is_try(&w[1])) {
                        tried.extend(uses(&w[0].stmt, &records).into_iter().flat_map(|u| u.1));
                    }
                });
            }
        }
    }
    // DECLARATIVES are the program's own way to handle errors
    let strict = strict && pd.declaratives.is_empty();
    let mut files = HashMap::new();
    let mut guarded = HashSet::new();
    for f in prog.environment.files.iter_mut().filter(|f| !sorts.contains(&f.name)) {
        if strict {
            guarded.insert(f.name.clone());
        }
        if f.file_status.is_none() && (strict || tried.contains(&f.name)) {
            // without FILE STATUS the runtime stops at an error; with one, that is up to us
            if pd.declaratives.is_empty() {
                guarded.insert(f.name.clone());
            }
            let n = crate::desugar::scoped(&f.name, "STATUS");
            prog.data.working_storage.extend(parse_items(&format!("01 {} PIC XX.", n)).unwrap_or_default());
            f.file_status = Some(Ident::simple(&n, f.pos));
        }
        let mut all = HashSet::new();
        if let Some(s) = &f.file_status {
            all.insert(s.name.clone());
            names(&prog.data.working_storage, &s.name, false, &mut all);
            names(&prog.data.local_storage, &s.name, false, &mut all);
            names(&prog.data.linkage, &s.name, false, &mut all);
        }
        files.insert(f.name.clone(), File { status: f.file_status.clone(), names: all });
    }
    if guarded.is_empty() && !d.errors {
        return;
    }
    let mut io = Io { files, records, guarded, errors };
    for p in pd.sections.iter_mut().flat_map(|s| &mut s.paragraphs) {
        for k in 0..p.sentences.len() {
            let after = p.sentences.get(k + 1).and_then(|s| s.statements.first()).cloned();
            io.list(&mut p.sentences[k].statements, after.as_ref(), None);
        }
    }
}
