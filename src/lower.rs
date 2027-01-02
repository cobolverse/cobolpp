//! From the masked AST to plain COBOL.
//!
//! A program without goroutines is printed as it is, after its f-strings,
//! unions and markers are lowered. A program with goroutines is compiled
//! into a cooperative scheduler: every task (MAIN and each GO ROUTINE) runs
//! as a state machine inside one PROCEDURE DIVISION.
//!
//! - Code that can block (SEND, RECEIVE, SELECT, YIELD, WAIT, or a PERFORM
//!   of a paragraph that can) is flattened into numbered paragraphs joined by
//!   GO TO. Each task keeps its resume point in `CPP-T-PC`, and a return stack
//!   (`CPP-T-RPC`/`CPP-T-REND`) stands in for the PERFORM stack.
//! - Code that can't block is left alone: those paragraphs are printed once
//!   more, untouched, and the state machine PERFORMs them.
//! - A routine's LOCAL-STORAGE becomes a table with one row per task slot;
//!   the desugaring already rewrote every reference to `X (CPP-SELF)`.
//! - A blocked task records the scheduler's epoch, which every real change
//!   (a send, a receive, a close, a spawn, an exit, a yield) advances. The
//!   scheduler only retries a blocked task once the epoch has moved, and when
//!   every live task is blocked on the current epoch it reports Go's
//!   "all goroutines are asleep - deadlock!" and stops with code 2.

use crate::desugar::{Channel, Desugared, FPart, Routine, MARK_PREFIX};
use crate::model::Model;
use crate::strict::{self, Instrumented};
use cobfront::ast::*;
use cobfront::diag::Pos;
use cobfront::printer;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct Opts {
    /// Every program is STRICT, whether its PROGRAM-ID says so or not.
    pub strict: bool,
    /// Checks not to write out, because `cobolpp verify` proved them.
    pub proved: HashSet<usize>,
    /// Task slots, MAIN included.
    pub max_routines: u32,
    /// Nested PERFORMs of blocking paragraphs, per task.
    pub stack_depth: u32,
    /// Optimize signed scalar native integer self-updates.
    pub native_arithmetic: bool,
    /// Inline small, non-blocking leaf paragraph calls.
    pub inline_leaves: bool,
}

impl Default for Opts {
    fn default() -> Self {
        Opts {
            strict: false,
            proved: HashSet::new(),
            max_routines: 64,
            stack_depth: 32,
            native_arithmetic: false,
            inline_leaves: false,
        }
    }
}

pub struct Lowered {
    pub text: String,
    pub errors: Vec<(Pos, String)>,
}

// ---------------------------------------------------------------- AST helpers

pub(crate) fn handlers_mut(s: &mut Stmt) -> Option<&mut Vec<Handler>> {
    match s {
        Stmt::Accept { handlers, .. }
        | Stmt::Display { handlers, .. }
        | Stmt::Add { handlers, .. }
        | Stmt::Subtract { handlers, .. }
        | Stmt::Multiply { handlers, .. }
        | Stmt::Divide { handlers, .. }
        | Stmt::Compute { handlers, .. }
        | Stmt::Call { handlers, .. }
        | Stmt::String { handlers, .. }
        | Stmt::Unstring { handlers, .. }
        | Stmt::Read { handlers, .. }
        | Stmt::Write { handlers, .. }
        | Stmt::Rewrite { handlers, .. }
        | Stmt::Delete { handlers, .. }
        | Stmt::Start { handlers, .. }
        | Stmt::Return { handlers, .. } => Some(handlers),
        _ => None,
    }
}

/// cobfront prints no END-ADD for an ADD without phrases, so a `NOT ON SIZE ERROR` or an END-ADD
/// after it, meant for the ADD around it, would become its own (cobolverse/cobfront#14).
/// A CONTINUE between them keeps them apart.
fn close_phrases(v: &mut [Statement]) {
    for st in v {
        if let Some(hs) = handlers_mut(&mut st.stmt) {
            for h in hs {
                let io = matches!(h.kind, HandlerKind::Exception);
                let open = h.body.last_mut().filter(|s| io || !matches!(s.stmt, Stmt::Display { .. } | Stmt::Accept { .. }));
                let open = open.and_then(|s| handlers_mut(&mut s.stmt).filter(|own| own.is_empty()).is_some().then_some(s.pos));
                h.body.extend(open.map(|pos| stmt(pos, Stmt::Continue)));
            }
        }
        for b in children_mut(&mut st.stmt) {
            close_phrases(b);
        }
    }
}

fn handlers_of(s: &Stmt) -> &[Handler] {
    match s {
        Stmt::Accept { handlers, .. }
        | Stmt::Display { handlers, .. }
        | Stmt::Add { handlers, .. }
        | Stmt::Subtract { handlers, .. }
        | Stmt::Multiply { handlers, .. }
        | Stmt::Divide { handlers, .. }
        | Stmt::Compute { handlers, .. }
        | Stmt::Call { handlers, .. }
        | Stmt::String { handlers, .. }
        | Stmt::Unstring { handlers, .. }
        | Stmt::Read { handlers, .. }
        | Stmt::Write { handlers, .. }
        | Stmt::Rewrite { handlers, .. }
        | Stmt::Delete { handlers, .. }
        | Stmt::Start { handlers, .. }
        | Stmt::Return { handlers, .. } => handlers,
        _ => &[],
    }
}

/// Every nested statement list of a statement.
pub(crate) fn children(s: &Stmt) -> Vec<&Vec<Statement>> {
    let mut v = vec![];
    match s {
        Stmt::If {
            then, otherwise, ..
        } => {
            if let Branch::Statements { body } = then {
                v.push(body);
            }
            if let Some(Branch::Statements { body }) = otherwise {
                v.push(body);
            }
        }
        Stmt::Evaluate { whens, other, .. } => {
            for w in whens {
                v.push(&w.body);
            }
            if let Some(o) = other {
                v.push(o);
            }
        }
        Stmt::Perform { body: Some(b), .. } => v.push(b),
        Stmt::Search { at_end, whens, .. } => {
            if let Some(a) = at_end {
                v.push(a);
            }
            for w in whens {
                if let Some(b) = &w.body {
                    v.push(b);
                }
            }
        }
        _ => {}
    }
    for h in handlers_of(s) {
        v.push(&h.body);
    }
    v
}

pub(crate) fn children_mut(s: &mut Stmt) -> Vec<&mut Vec<Statement>> {
    let mut v: Vec<&mut Vec<Statement>> = vec![];
    if handlers_mut(s).is_some() {
        // statements with handlers have no other nested bodies
        return handlers_mut(s)
            .unwrap()
            .iter_mut()
            .map(|h| &mut h.body)
            .collect();
    }
    match s {
        Stmt::If {
            then, otherwise, ..
        } => {
            if let Branch::Statements { body } = then {
                v.push(body);
            }
            if let Some(Branch::Statements { body }) = otherwise {
                v.push(body);
            }
        }
        Stmt::Evaluate { whens, other, .. } => {
            for w in whens.iter_mut() {
                v.push(&mut w.body);
            }
            if let Some(o) = other {
                v.push(o);
            }
        }
        Stmt::Perform { body: Some(b), .. } => v.push(b),
        Stmt::Search { at_end, whens, .. } => {
            if let Some(a) = at_end {
                v.push(a);
            }
            for w in whens.iter_mut() {
                if let Some(b) = &mut w.body {
                    v.push(b);
                }
            }
        }
        _ => {}
    }
    v
}

/// The statement with its nested statement lists emptied: what it says itself.
pub(crate) fn shallow(st: &Statement) -> Statement {
    let mut s = st.clone();
    for b in children_mut(&mut s.stmt) {
        b.clear();
    }
    s
}

/// Rewrite every statement list bottom up; `f` turns one statement into several.
fn rewrite(v: &mut Vec<Statement>, f: &mut dyn FnMut(Statement) -> Vec<Statement>) {
    let old = std::mem::take(v);
    for mut st in old {
        for b in children_mut(&mut st.stmt) {
            rewrite(b, f);
        }
        v.extend(f(st));
    }
}

fn rewrite_program(p: &mut Program, f: &mut dyn FnMut(Statement) -> Vec<Statement>) {
    if let Some(pd) = &mut p.procedure {
        for s in pd.declaratives.iter_mut().chain(pd.sections.iter_mut()) {
            for para in &mut s.paragraphs {
                for se in &mut para.sentences {
                    rewrite(&mut se.statements, f);
                }
            }
        }
    }
}

fn any_stmt(st: &Statement, f: &dyn Fn(&Statement) -> bool) -> bool {
    f(st)
        || children(&st.stmt)
            .iter()
            .any(|b| b.iter().any(|s| any_stmt(s, f)))
}

/// `CALL "CPP:KIND:ARG"`: (kind, arg).
pub(crate) fn marker(s: &Stmt) -> Option<(String, String)> {
    if let Stmt::Call {
        program: Operand::Literal { lit },
        ..
    } = s
    {
        if let Some(rest) = lit.value.strip_prefix(MARK_PREFIX) {
            let mut it = rest.splitn(2, ':');
            let k = it.next().unwrap_or("").to_string();
            let a = it.next().unwrap_or("").to_string();
            return Some((k, a));
        }
    }
    None
}

fn is_select(s: &Stmt) -> bool {
    matches!(s, Stmt::Evaluate { subjects, .. }
        if matches!(subjects.as_slice(), [EvalSubject::Expr { expr: Expr::Operand { operand: Operand::Ident { ident } } }] if ident.name == "CPP-SELECT"))
}

pub(crate) fn stmt(pos: Pos, s: Stmt) -> Statement {
    Statement {
        pos,
        end: pos,
        stmt: s,
    }
}

pub(crate) fn lit(text: &str) -> Literal {
    Literal {
        text: format!("\"{}\"", text.replace('"', "\"\"")),
        kind: LitKind::Alphanumeric,
        value: text.to_string(),
    }
}

fn raw_marker(n: usize, pos: Pos) -> Statement {
    stmt(
        pos,
        Stmt::Display {
            items: vec![Operand::Literal {
                lit: lit(&format!("@CPPRAW{}@", n)),
            }],
            upon: None,
            no_advancing: false,
            handlers: vec![],
        },
    )
}

fn find_item<'a>(items: &'a [DataItem], name: &str) -> Option<&'a DataItem> {
    for it in items {
        if it.name.as_deref() == Some(name) {
            return Some(it);
        }
        if let Some(x) = find_item(&it.children, name) {
            return Some(x);
        }
    }
    None
}

fn find_data<'a>(d: &'a DataDivision, name: &str) -> Option<&'a DataItem> {
    find_item(&d.working_storage, name)
        .or_else(|| find_item(&d.local_storage, name))
        .or_else(|| find_item(&d.linkage, name))
        .or_else(|| d.files.iter().find_map(|f| find_item(&f.records, name)))
}

fn index_names(d: &DataDivision) -> HashSet<String> {
    let mut s = HashSet::new();
    let mut add = |it: &DataItem| {
        if let Some(o) = &it.occurs {
            s.extend(o.indexed_by.iter().cloned());
        }
        if matches!(it.usage, Some(Usage::Index)) {
            if let Some(n) = &it.name {
                s.insert(n.clone());
            }
        }
    };
    for it in d
        .working_storage
        .iter()
        .chain(&d.local_storage)
        .chain(&d.linkage)
    {
        it.walk(&mut add);
    }
    s
}

/// Storage size, the way GnuCOBOL lays items out by default (for ordering union variants).
pub(crate) fn size_of(it: &DataItem) -> u64 {
    if it.level == 88 || it.level == 66 {
        return 0;
    }
    // level 88s have no storage: an item with only those is elementary
    let one: u64 = if it.children.iter().any(|c| !matches!(c.level, 66 | 88)) {
        it.children
            .iter()
            .filter(|c| c.redefines.is_none())
            .map(size_of)
            .sum()
    } else {
        let p = it.picture.as_ref();
        let digits = p.map(|p| p.digits as u64).unwrap_or(0);
        match &it.usage {
            Some(Usage::Binary) | Some(Usage::NativeBinary { .. }) => match digits {
                0..=2 => 1,
                3..=4 => 2,
                5..=9 => 4,
                _ => 8,
            },
            Some(Usage::Packed) => digits / 2 + 1,
            Some(Usage::PackedUnsigned) => (digits + 1) / 2,
            Some(Usage::Float { word }) => {
                if word.contains('1') || word.contains("SHORT") {
                    4
                } else {
                    8
                }
            }
            Some(Usage::FixedBinary { word, .. }) => {
                if word.contains("CHAR") {
                    1
                } else if word.contains("SHORT") {
                    2
                } else if word.contains("LONG") {
                    4
                } else {
                    8
                }
            }
            Some(Usage::Index) => 4,
            Some(Usage::Pointer { .. }) => 8,
            _ => p.map(|p| p.size as u64).unwrap_or(0),
        }
    };
    one * it.occurs.as_ref().map(|o| o.max as u64).unwrap_or(1)
}

fn is_numeric(it: &DataItem) -> bool {
    if !it.children.is_empty() {
        return false;
    }
    match &it.picture {
        Some(p) => p.category == PicCategory::Numeric,
        None => matches!(
            it.usage,
            Some(Usage::Binary)
                | Some(Usage::NativeBinary { .. })
                | Some(Usage::Float { .. })
                | Some(Usage::FixedBinary { .. })
                | Some(Usage::Index)
        ),
    }
}

/// An edited PICTURE that shows a numeric item without leading zeros.
fn edit_picture(it: &DataItem) -> String {
    match &it.picture {
        Some(p) => {
            let scale = p.scale.max(0) as u32;
            let int = p.digits.saturating_sub(scale).max(1);
            let mut s = if p.signed {
                format!("-({})9", int)
            } else if int > 1 {
                format!("Z({})9", int - 1)
            } else {
                "9".into()
            };
            if scale > 0 {
                s.push_str(&format!(".9({})", scale));
            }
            s
        }
        None => match &it.usage {
            Some(Usage::Float { .. }) => "-(18)9.9(6)".into(),
            _ => "-(19)9".into(),
        },
    }
}

fn cobol_lit(s: &str) -> String {
    format!("\"{}\"", s.replace('"', "\"\""))
}

// ---------------------------------------------------------------- the pass

struct Global<'a> {
    d: &'a Desugared,
    opts: Opts,
    errors: Vec<(Pos, String)>,
    raw: Vec<Vec<String>>,
    fsubst: HashMap<usize, String>,
    extra_ws: Vec<String>,
    channels: HashMap<String, &'a Channel>,
    kind_of: HashMap<String, (usize, &'a Routine)>,
    indexes: HashSet<String>,
    tmps: usize,
}

impl<'a> Global<'a> {
    fn new(d: &'a Desugared) -> Self {
        Global {
        d,
        opts: Opts::default(),
        errors: vec![],
        raw: vec![],
        fsubst: HashMap::new(),
        extra_ws: vec![],
        channels: d.channels.iter().map(|c| (c.name.clone(), c)).collect(),
        kind_of: d
            .routines
            .iter()
            .enumerate()
            .map(|(i, r)| (r.name.clone(), (i + 2, r)))
            .collect(),
        indexes: HashSet::new(),
        tmps: 0,
        }
    }
    fn err(&mut self, pos: Pos, m: impl Into<String>) {
        self.errors.push((pos, m.into()));
    }
}

/// The program with its checks in it as markers, ready to verify or to weave.
pub fn prepare(prog: &mut Program, d: &Desugared, implicit: bool, strict: bool) -> (Model, Instrumented) {
    let mut g = Global::new(d);
    unions(prog, &mut g);
    crate::io::run(prog, d, strict, &mut g.errors);
    let m = Model::new(prog);
    let mut ins = strict::instrument(prog, &m, d, implicit, strict);
    ins.errors.splice(0..0, g.errors);
    (m, ins)
}

pub fn lower(prog: &mut Program, d: &Desugared, opts: &Opts, files: &[String]) -> Lowered {
    let (m, ins) = {
        let on = d.strict || opts.strict;
        prepare(prog, d, on, on)
    };
    if !ins.errors.is_empty() {
        return Lowered {
            text: String::new(),
            errors: ins.errors,
        };
    }
    strict::weave(prog, &m, &ins, &opts.proved, files);
    // The optimization pass is for plain COBOL, outside the strict verifier
    // and coroutine scheduler. Do not rewrite synthesized markers/routine state.
    if (opts.native_arithmetic || opts.inline_leaves)
        && !d.concurrent && !d.strict && !opts.strict && !d.errors
        && d.claims.is_empty() && d.performed.is_empty() && d.fstrings.is_empty()
        && d.unions.is_empty() && d.interfaces.is_empty() && d.iface_calls.is_empty()
    {
        crate::optimize::run(prog, &m, opts.native_arithmetic, opts.inline_leaves);
    }
    let mut g = Global::new(d);
    g.opts = opts.clone();
    interfaces(prog, &mut g);
    fstrings(prog, &mut g);
    raw_markers(prog, &mut g);
    g.indexes = index_names(&prog.data);

    if let Some(pd) = &mut prog.procedure {
        for p in pd.sections.iter_mut().flat_map(|s| &mut s.paragraphs) {
            p.sentences.iter_mut().for_each(|s| close_phrases(&mut s.statements));
        }
    }
    let mut procedure = String::new();
    if let Some(pd) = prog.procedure.clone() {
        if d.concurrent {
            procedure = concurrent(prog, &pd, &mut g);
        } else {
            procedure = printer::procedure_division(&pd);
        }
    }
    if !g.extra_ws.is_empty() {
        let text = g.extra_ws.join("\n");
        match parse_items(&text) {
            Ok(items) => prog.data.working_storage.extend(items),
            Err(e) => g.err(
                prog.pos,
                format!("internal: generated data does not parse: {}\n{}", e, text),
            ),
        }
    }

    let mut s = String::from("       >>SOURCE FORMAT FREE\n");
    s.push_str("*> Generated by cobolpp (COBOL++) from ");
    s.push_str(&prog.name);
    s.push_str(". Edit the .cobpp source, not this file.\n");
    s.push_str("IDENTIFICATION DIVISION.\n");
    let mut id = format!("PROGRAM-ID. {}", prog.name);
    if let Some(e) = &prog.external_name {
        id.push_str(&format!(" AS {}", cobol_lit(e)));
    }
    if !prog.attributes.is_empty() {
        id.push_str(&format!(" IS {}", prog.attributes.join(" ")));
    }
    s.push_str(&id);
    s.push_str(".\n");
    s.push_str(&printer::environment_division(&prog.environment));
    s.push_str(&printer::data_division(&prog.data));
    s.push_str(&procedure);
    s.push_str(&format!("END PROGRAM {}.\n", prog.name));
    let text = substitute(&s, &g);
    Lowered {
        text,
        errors: g.errors,
    }
}

pub(crate) fn parse_items(text: &str) -> Result<Vec<DataItem>, String> {
    let src = format!(
        "       >>SOURCE FORMAT FREE\nIDENTIFICATION DIVISION.\nPROGRAM-ID. CPPGEN.\nDATA DIVISION.\nWORKING-STORAGE SECTION.\n{}\n",
        text
    );
    let opts = cobfront::Options {
        resolve_names: false,
        ..Default::default()
    };
    let p = cobfront::parse_source(
        &src,
        "<generated>",
        &mut cobfront::MemLoader::default(),
        &opts,
    );
    if p.has_errors() {
        return Err(p.render_diagnostics().join("; "));
    }
    Ok(p.unit
        .programs
        .into_iter()
        .next()
        .map(|p| p.data.working_storage)
        .unwrap_or_default())
}

/// Raw markers and f-string markers back to COBOL text.
fn substitute(s: &str, g: &Global) -> String {
    let mut out = String::new();
    for line in s.lines() {
        let t = line.trim();
        if let Some(n) = t
            .strip_prefix("DISPLAY \"@CPPRAW")
            .and_then(|r| r.strip_suffix("@\""))
            .and_then(|n| n.parse::<usize>().ok())
        {
            let ind = &line[..line.len() - line.trim_start().len()];
            for r in &g.raw[n] {
                out.push_str(ind);
                out.push_str(r);
                out.push('\n');
            }
            continue;
        }
        let mut l = line.to_string();
        while let Some(a) = l.find("\"@CPPF") {
            let rest = &l[a + 6..];
            let Some(e) = rest.find("@\"") else { break };
            let n: usize = rest[..e].parse().unwrap_or(0);
            let rep = g.fsubst.get(&n).cloned().unwrap_or_else(|| "\" \"".into());
            l = format!("{}{}{}", &l[..a], rep, &rest[e + 2..]);
        }
        out.push_str(&l);
        out.push('\n');
    }
    out
}

// ---------------------------------------------------------------- unions

fn unions(prog: &mut Program, g: &mut Global) {
    for u in &g.d.unions {
        fn find_mut<'b>(items: &'b mut [DataItem], name: &str) -> Option<&'b mut DataItem> {
            for it in items {
                if it.name.as_deref() == Some(name) {
                    return Some(it);
                }
                if let Some(x) = find_mut(&mut it.children, name) {
                    return Some(x);
                }
            }
            None
        }
        let Some(item) = find_mut(&mut prog.data.working_storage, &u.name) else {
            g.err(
                u.pos,
                format!(
                    "UNION {}: only WORKING-STORAGE unions are supported",
                    u.name
                ),
            );
            continue;
        };
        if item
            .children
            .iter()
            .any(|c| c.level != 88 && c.redefines.is_some())
        {
            g.err(
                u.pos,
                format!(
                    "UNION {}: variants overlay each other already; leave out REDEFINES",
                    u.name
                ),
            );
            continue;
        }
        // largest variant first; the others REDEFINE it
        let mut kids = std::mem::take(&mut item.children);
        kids.sort_by_key(|c| std::cmp::Reverse(size_of(c)));
        let first = kids.first().and_then(|c| c.name.clone());
        for (i, c) in kids.iter_mut().enumerate() {
            if i > 0 {
                c.redefines = first.clone();
            }
        }
        item.children = kids;
    }
}

// ---------------------------------------------------------------- interfaces

/// What an item's storage looks like, names and VALUEs left out: two items
/// with the same fingerprint can be passed for each other.
fn fingerprint(it: &DataItem) -> String {
    let occ = it
        .occurs
        .as_ref()
        .map(|o| format!("*{}", o.max))
        .unwrap_or_default();
    if !it.children.is_empty() {
        let kids: Vec<String> = it
            .children
            .iter()
            .filter(|c| !matches!(c.level, 66 | 88))
            .map(fingerprint)
            .collect();
        return format!("({}){}", kids.join(","), occ);
    }
    let usage = match &it.usage {
        None => "Display".to_string(),
        Some(u) => format!("{:?}", u),
    };
    match &it.picture {
        Some(p) => format!(
            "{:?}/{}/{}/{}/{}/{}{}",
            p.category, p.size, p.digits, p.scale, p.signed, usage, occ
        ),
        None => format!("{}{}", usage, occ),
    }
}

fn describe(it: &DataItem) -> String {
    let occ = it
        .occurs
        .as_ref()
        .map(|o| format!(" OCCURS {}", o.max))
        .unwrap_or_default();
    if !it.children.is_empty() {
        return format!(
            "a group of {} bytes{}",
            size_of(it) / it.occurs.as_ref().map(|o| o.max.max(1) as u64).unwrap_or(1),
            occ
        );
    }
    let u = match &it.usage {
        None | Some(Usage::Display) => String::new(),
        Some(Usage::Binary) => " COMP".into(),
        Some(Usage::Packed) => " COMP-3".into(),
        Some(u) => format!(" {:?}", u)
            .split([' ', '{'])
            .take(2)
            .collect::<Vec<_>>()
            .join(" ")
            .to_uppercase(),
    };
    match &it.picture {
        Some(p) => format!("PIC {}{}{}", p.text, u, occ),
        None => format!("{}{}", u.trim(), occ),
    }
}

fn interfaces(prog: &mut Program, g: &mut Global) {
    if g.d.interfaces.is_empty() {
        return;
    }
    let data = prog.data.clone();
    let sig = |name: &str| -> Option<Vec<(String, Option<DataItem>)>> {
        let i = g.d.interfaces.iter().find(|i| i.name == name)?;
        Some(
            i.records
                .iter()
                .map(|r| (r.clone(), find_data(&data, r).cloned()))
                .collect(),
        )
    };
    let mut errs = vec![];
    for (iname, pos) in &g.d.implements {
        let Some(params) = sig(iname) else { continue };
        let using: Vec<Ident> = prog
            .procedure
            .as_ref()
            .map(|pd| pd.using.iter().map(|u| u.name.clone()).collect())
            .unwrap_or_default();
        if using.len() != params.len() {
            errs.push((*pos, format!("{} IMPLEMENTS {}: PROCEDURE DIVISION USING takes {}, the interface has {} ({})", prog.name, iname, items(using.len()), params.len(), params.iter().map(|p| p.0.as_str()).collect::<Vec<_>>().join(", "))));
            continue;
        }
        for (k, (u, (pname, pit))) in using.iter().zip(&params).enumerate() {
            let (Some(a), Some(b)) = (find_data(&data, &u.name), pit) else {
                continue;
            };
            if fingerprint(a) != fingerprint(b) {
                errs.push((
                    u.pos,
                    format!(
                        "{} IMPLEMENTS {}: USING item {} ({}) is {}, the interface's {} is {}",
                        prog.name,
                        iname,
                        k + 1,
                        u.name,
                        describe(a),
                        pname,
                        describe(b)
                    ),
                ));
            }
        }
    }
    let calls: HashMap<Pos, String> = g.d.iface_calls.iter().cloned().collect();
    let mut check = |st: &Statement| {
        let Some(iname) = calls.get(&st.pos) else {
            return;
        };
        let Stmt::Call { using, .. } = &st.stmt else {
            return;
        };
        let Some(params) = sig(iname) else { return };
        if using.len() != params.len() {
            errs.push((
                st.pos,
                format!(
                    "CALL ... AS {} passes {}; the interface takes {} ({})",
                    iname,
                    items(using.len()),
                    params.len(),
                    params
                        .iter()
                        .map(|p| p.0.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
            return;
        }
        for (k, (arg, (pname, pit))) in using.iter().zip(&params).enumerate() {
            let Some(want) = pit else { continue };
            let n = k + 1;
            match &arg.value {
                Some(Operand::Ident { ident }) => {
                    if ident.refmod.is_some() {
                        errs.push((st.pos, format!("CALL ... AS {}: item {} is reference-modified, so its layout can't be checked; pass a data item", iname, n)));
                        continue;
                    }
                    let Some(have) = find_data(&data, &ident.name) else {
                        continue;
                    };
                    let mut have = have.clone();
                    if !ident.subscripts.is_empty() {
                        have.occurs = None;
                    }
                    if fingerprint(&have) != fingerprint(want) {
                        errs.push((
                            st.pos,
                            format!(
                                "CALL ... AS {}: item {} ({}) is {}, the interface's {} is {}",
                                iname,
                                n,
                                printer::ident(ident),
                                describe(&have),
                                pname,
                                describe(want)
                            ),
                        ));
                    }
                }
                Some(Operand::Literal { lit }) => {
                    let ok = match (&want.picture, lit.kind) {
                        (Some(p), LitKind::Numeric) => p.category == PicCategory::Numeric,
                        (Some(p), LitKind::Alphanumeric) => {
                            p.category != PicCategory::Numeric
                                && lit.value.chars().count() as u32 <= p.size
                        }
                        _ => want.children.is_empty(),
                    };
                    if !ok {
                        errs.push((st.pos, format!("CALL ... AS {}: item {} ({}) doesn't fit the interface's {}, which is {}", iname, n, lit.text, pname, describe(want))));
                    }
                }
                _ => {}
            }
        }
    };
    if let Some(pd) = &prog.procedure {
        for sec in pd.sections.iter().chain(&pd.declaratives) {
            for p in &sec.paragraphs {
                for se in &p.sentences {
                    for st in &se.statements {
                        walk(st, &mut check);
                    }
                }
            }
        }
    }
    for (p, m) in errs {
        g.err(p, m);
    }
}

fn items(n: usize) -> String {
    format!("{} item{}", n, if n == 1 { "" } else { "s" })
}

fn walk(st: &Statement, f: &mut dyn FnMut(&Statement)) {
    f(st);
    for b in children(&st.stmt) {
        for s in b {
            walk(s, f);
        }
    }
}

// ---------------------------------------------------------------- f-strings

fn fstrings(prog: &mut Program, g: &mut Global) {
    let data = prog.data.clone();
    let mut pre: HashMap<usize, Vec<Statement>> = HashMap::new();
    for f in &g.d.fstrings {
        let mut args: Vec<String> = vec![];
        let mut moves = vec![];
        for (k, p) in f.parts.iter().enumerate() {
            match p {
                FPart::Lit(s) => args.push(cobol_lit(s)),
                FPart::Hole { toks, text, fmt } => {
                    let mut ps = cobfront::parser::Parser::new(toks);
                    let id = match ps.ident() {
                        Ok(id) => id,
                        Err(_) => {
                            g.err(
                                f.pos,
                                format!(
                                    "{{{}}}: only a data name can go in an f-string hole",
                                    text
                                ),
                            );
                            continue;
                        }
                    };
                    let Some(item) = find_data(&data, &id.name) else {
                        g.err(f.pos, format!("{{{}}}: {} is not declared", text, id.name));
                        continue;
                    };
                    let temp =
                        |pic: String, moves: &mut Vec<Statement>, extra: &mut Vec<String>| {
                            let name = format!("CPP-F{}-{}", f.n, k + 1);
                            extra.push(format!("01 {} PIC {}.", name, pic));
                            moves.push(stmt(
                                f.pos,
                                Stmt::Move {
                                    corresponding: false,
                                    from: Operand::Ident { ident: id.clone() },
                                    to: vec![Ident::simple(&name, f.pos)],
                                },
                            ));
                            format!("FUNCTION TRIM({})", name)
                        };
                    let a = match fmt {
                        Some(pic) => temp(pic.clone(), &mut moves, &mut g.extra_ws),
                        None if is_numeric(item) => {
                            temp(edit_picture(item), &mut moves, &mut g.extra_ws)
                        }
                        None => format!("FUNCTION TRIM({} TRAILING)", printer::ident(&id)),
                    };
                    args.push(a);
                }
            }
        }
        let text = match args.len() {
            0 => "\" \"".to_string(),
            1 => args.pop().unwrap(),
            _ => format!(
                "FUNCTION CONCATENATE(\n            {})",
                args.join(",\n            ")
            ),
        };
        g.fsubst.insert(f.n, text);
        if !moves.is_empty() {
            pre.insert(f.n, moves);
        }
    }
    if pre.is_empty() {
        return;
    }
    let mut placed = HashSet::new();
    rewrite_program(prog, &mut |st| {
        let own = printer::statement(&shallow(&st), 0);
        let mut v = vec![];
        let mut rest = own.as_str();
        while let Some(a) = rest.find("\"@CPPF") {
            let r = &rest[a + 6..];
            let e = r.find('@').unwrap_or(0);
            if let Ok(n) = r[..e].parse::<usize>() {
                if let Some(m) = pre.get(&n) {
                    v.extend(m.iter().cloned());
                    placed.insert(n);
                }
            }
            rest = &r[e..];
        }
        v.push(st);
        v
    });
    for f in &g.d.fstrings {
        if pre.contains_key(&f.n) && !placed.contains(&f.n) {
            g.err(
                f.pos,
                "an f-string with numbers in it can only be used in a PROCEDURE DIVISION statement",
            );
        }
    }
}

// ---------------------------------------------------------------- spawn and close

fn raw_markers(prog: &mut Program, g: &mut Global) {
    let mut raws: Vec<Vec<String>> = vec![];
    let mut errs = vec![];
    let opts = g.opts.clone();
    let kind_of = g.kind_of.clone();
    let channels: HashSet<String> = g.channels.keys().cloned().collect();
    rewrite_program(prog, &mut |st| {
        let Some((k, arg)) = marker(&st.stmt) else {
            return vec![st];
        };
        let Stmt::Call { using, .. } = &st.stmt else {
            return vec![st];
        };
        let mut r = vec![];
        match k.as_str() {
            "GO" => {
                let Some((kind, rt)) = kind_of.get(&arg) else {
                    return vec![st];
                };
                if using.len() != rt.params.len() {
                    errs.push((
                        st.pos,
                        format!(
                            "GO ROUTINE {} passes {} values; it takes {}",
                            arg,
                            using.len(),
                            rt.params.len()
                        ),
                    ));
                }
                r.push("PERFORM CPP-SPAWN".to_string());
                r.push(format!("MOVE {} TO CPP-T-KIND (CPP-NEW)", kind));
                r.push("MOVE 1 TO CPP-T-PC (CPP-NEW)".to_string());
                if !rt.records.is_empty() {
                    r.push(format!(
                        "MOVE CPP-L-{}-TPL TO CPP-L-{}-E (CPP-NEW)",
                        rt.name, rt.name
                    ));
                }
                for (a, p) in using.iter().zip(&rt.params) {
                    if let Some(v) = &a.value {
                        r.push(format!("MOVE {} TO {} (CPP-NEW)", printer::operand(v), p));
                    }
                }
            }
            "CLOSE" if channels.contains(&arg) => {
                let c = format!("CPP-CH-{}", arg);
                r.push(format!("IF {}-CLOSED = 1", c));
                r.extend(
                    panic_lines("close of closed channel")
                        .into_iter()
                        .map(|l| format!("    {}", l)),
                );
                r.push("END-IF".into());
                r.push(format!("MOVE 1 TO {}-CLOSED", c));
                r.push("ADD 1 TO CPP-EPOCH".into());
            }
            _ => return vec![st],
        }
        raws.push(r);
        let _ = opts.max_routines;
        vec![raw_marker(raws.len() - 1, st.pos)]
    });
    g.raw = raws;
    for (p, m) in errs {
        g.err(p, m);
    }
}

fn panic_lines(msg: &str) -> Vec<String> {
    vec![
        format!(
            "DISPLAY {} UPON SYSERR",
            cobol_lit(&format!("panic: {}", msg))
        ),
        "MOVE 2 TO RETURN-CODE".into(),
        "STOP RUN".into(),
    ]
}

// ---------------------------------------------------------------- concurrent programs

struct ParaInfo<'p> {
    name: String,
    section: String,
    para: &'p Paragraph,
    native: String,
}

fn concurrent(prog: &mut Program, pd: &ProcedureDivision, g: &mut Global) -> String {
    if !pd.declaratives.is_empty() {
        g.err(
            pd.pos,
            "DECLARATIVES are not supported in a program with goroutines yet",
        );
    }
    // routine locals move into per-slot tables
    let mut tables = vec![];
    for r in &g.d.routines {
        let mut recs = vec![];
        prog.data.working_storage.retain(|it| {
            if it
                .name
                .as_ref()
                .map(|n| r.records.contains(n))
                .unwrap_or(false)
            {
                recs.push(it.clone());
                false
            } else {
                true
            }
        });
        if !recs.is_empty() {
            tables.push(locals_table(r, recs, g));
        }
    }
    let mut kinds: Vec<(usize, String, Option<&Routine>, Vec<ParaInfo>)> = vec![];
    let mut main = vec![];
    for (si, s) in pd.sections.iter().enumerate() {
        if s.name.starts_with("CPP-R-") {
            continue;
        }
        for (pi, p) in s.paragraphs.iter().enumerate() {
            let native = if p.name.is_empty() {
                format!("CPP-K1-P{}-{}", si, pi)
            } else {
                p.name.clone()
            };
            main.push(ParaInfo {
                name: p.name.clone(),
                section: s.name.clone(),
                para: p,
                native,
            });
        }
    }
    kinds.push((1, "MAIN".into(), None, main));
    for r in &g.d.routines {
        let (k, _) = g.kind_of[&r.name];
        let sec = format!("CPP-R-{}", r.name);
        let mut v = vec![];
        if let Some(s) = pd.sections.iter().find(|s| s.name == sec) {
            for (pi, p) in s.paragraphs.iter().enumerate() {
                let native = if p.name.is_empty() {
                    format!("CPP-K{}-P{}", k, pi)
                } else {
                    p.name.clone()
                };
                v.push(ParaInfo {
                    name: p.name.clone(),
                    section: sec.clone(),
                    para: p,
                    native,
                });
            }
        }
        kinds.push((k, r.name.clone(), Some(r), v));
    }

    let mut sm_text = String::new();
    let mut native_text = String::new();
    let mut dispatch = vec![];
    for (k, name, routine, paras) in &kinds {
        let mut sm = Sm::new(*k, name, routine.is_some(), paras, g);
        sm.compile();
        // what DEFER holds runs on the way out, where a task can't wait any more
        for (i, p) in paras.iter().enumerate() {
            if sm.sm.contains(&i) && (p.name == "CPP-DEFERS" || p.name.ends_with("--CPP-DEFERS")) {
                sm.g.err(p.para.pos, "a deferred statement can't wait, nor PERFORM a paragraph that does");
            }
        }
        dispatch.push(format!("CPP-K{}", k));
        sm_text.push_str(&sm.text());
        native_text.push_str(&sm.native_text());
    }

    let n = g.opts.max_routines;
    let depth = g.opts.stack_depth;
    let ntmp = g.tmps.max(1);
    let mut ws = vec![
        "01 CPP-NEW PIC 9(4) COMP-5.".to_string(),
        "01 CPP-I PIC 9(4) COMP-5.".into(),
        "01 CPP-FOUND PIC 9(4) COMP-5.".into(),
        "01 CPP-SPX PIC 9(4) COMP-5.".into(),
        "01 CPP-PCX PIC 9(4) COMP-5.".into(),
        "01 CPP-EPOCH PIC 9(18) COMP-5 VALUE 0.".into(),
        "01 CPP-TASKS.".into(),
        format!("   05 CPP-T OCCURS {}.", n),
        "      10 CPP-T-STATUS PIC 9 VALUE 0.".into(),
        "      10 CPP-T-KIND PIC 9(4) COMP-5 VALUE 0.".into(),
        "      10 CPP-T-PC PIC 9(4) COMP-5 VALUE 0.".into(),
        "      10 CPP-T-SEEN PIC 9(18) COMP-5 VALUE 0.".into(),
        "      10 CPP-T-SP PIC 9(4) COMP-5 VALUE 0.".into(),
        format!("      10 CPP-T-RS OCCURS {}.", depth),
        "         15 CPP-T-RPC PIC 9(4) COMP-5.".into(),
        "         15 CPP-T-REND PIC 9(4) COMP-5.".into(),
        format!("      10 CPP-T-TMP PIC S9(9) COMP-5 OCCURS {}.", ntmp),
    ];
    // RAISE and ON ERROR work on one ERROR-TEXT, ERROR-STATUS and CPP-FAILED.
    // Each task keeps its own copy here: the scheduler puts the running
    // task's away before it picks the next one and brings that one's back.
    let errors = g.d.errors;
    if errors {
        ws.push("      10 CPP-T-FAILED PIC 9 VALUE 0.".into());
        ws.push("      10 CPP-T-ESTATUS PIC XX VALUE SPACES.".into());
        ws.push("      10 CPP-T-ETEXT PIC X(80) VALUE SPACES.".into());
    }
    // SELECT FAIR n: the case this task took last time (0: none yet)
    for k in 1..=g.d.fair {
        ws.push(format!("      10 CPP-T-FAIR-{} PIC 9(4) COMP-5 VALUE 0.", k));
    }
    for c in &g.d.channels {
        let p = format!("CPP-CH-{}", c.name);
        ws.push(format!("01 {}.", p));
        ws.push(format!("   05 {}-N PIC 9(8) COMP-5 VALUE 0.", p));
        ws.push(format!("   05 {}-HEAD PIC 9(8) COMP-5 VALUE 1.", p));
        ws.push(format!("   05 {}-TAIL PIC 9(8) COMP-5 VALUE 1.", p));
        ws.push(format!("   05 {}-CLOSED PIC 9 VALUE 0.", p));
        ws.push(format!("   05 {}-WAIT PIC 9(8) COMP-5 VALUE 0.", p));
        ws.push(format!("   05 {}-BUF OCCURS {}.", p, c.cap.max(1)));
        ws.push(format!("      10 {}-V {}.", p, c.elem));
    }
    for t in &tables {
        ws.extend(t.iter().cloned());
    }
    g.extra_ws.extend(ws);

    let mut s = String::new();
    let mut hdr = pd.clone();
    hdr.sections.clear();
    hdr.declaratives.clear();
    s.push_str(&printer::procedure_division(&hdr));
    let l = |s: &mut String, t: &str| {
        s.push_str("    ");
        s.push_str(t);
        s.push('\n');
    };
    s.push_str("CPP-SCHEDULER SECTION.\nCPP-BOOT.\n");
    for t in [
        "MOVE 1 TO CPP-SELF",
        "MOVE 1 TO CPP-T-STATUS (1)",
        "MOVE 1 TO CPP-T-KIND (1)",
        "MOVE 1 TO CPP-T-PC (1)",
        "MOVE 0 TO CPP-T-SP (1)",
        "ADD 1 TO CPP-EPOCH",
        "GO TO CPP-RUN.",
    ] {
        l(&mut s, t);
    }
    s.push_str("CPP-BLOCK.\n");
    l(&mut s, "MOVE 2 TO CPP-T-STATUS (CPP-SELF)");
    l(&mut s, "MOVE CPP-EPOCH TO CPP-T-SEEN (CPP-SELF)");
    l(&mut s, "GO TO CPP-SCHED.");
    s.push_str("CPP-YIELD.\n");
    l(&mut s, "MOVE 1 TO CPP-T-STATUS (CPP-SELF)");
    l(&mut s, "GO TO CPP-SCHED.");
    s.push_str("CPP-EXIT.\n");
    l(&mut s, "MOVE 0 TO CPP-T-STATUS (CPP-SELF)");
    l(&mut s, "ADD 1 TO CPP-EPOCH");
    l(&mut s, "GO TO CPP-SCHED.");
    s.push_str("CPP-SCHED.\n");
    if errors {
        l(&mut s, "MOVE CPP-FAILED TO CPP-T-FAILED (CPP-SELF)");
        l(&mut s, "MOVE ERROR-STATUS TO CPP-T-ESTATUS (CPP-SELF)");
        l(&mut s, "MOVE ERROR-TEXT TO CPP-T-ETEXT (CPP-SELF)");
    }
    l(&mut s, "MOVE 0 TO CPP-FOUND");
    l(&mut s, "MOVE CPP-SELF TO CPP-I");
    l(&mut s, &format!("PERFORM {} TIMES", n));
    l(&mut s, "    ADD 1 TO CPP-I");
    l(
        &mut s,
        &format!("    IF CPP-I > {} MOVE 1 TO CPP-I END-IF", n),
    );
    l(&mut s, "    IF CPP-T-STATUS (CPP-I) = 1");
    l(
        &mut s,
        "       OR (CPP-T-STATUS (CPP-I) = 2 AND CPP-T-SEEN (CPP-I) NOT = CPP-EPOCH)",
    );
    l(&mut s, "        MOVE CPP-I TO CPP-FOUND");
    l(&mut s, "        EXIT PERFORM");
    l(&mut s, "    END-IF");
    l(&mut s, "END-PERFORM");
    l(&mut s, "IF CPP-FOUND = 0");
    l(
        &mut s,
        "    DISPLAY \"fatal error: all goroutines are asleep - deadlock!\" UPON SYSERR",
    );
    l(&mut s, "    MOVE 2 TO RETURN-CODE");
    l(&mut s, "    STOP RUN");
    l(&mut s, "END-IF");
    l(&mut s, "MOVE CPP-FOUND TO CPP-SELF");
    if errors {
        l(&mut s, "MOVE CPP-T-FAILED (CPP-SELF) TO CPP-FAILED");
        l(&mut s, "MOVE CPP-T-ESTATUS (CPP-SELF) TO ERROR-STATUS");
        l(&mut s, "MOVE CPP-T-ETEXT (CPP-SELF) TO ERROR-TEXT");
    }
    l(
        &mut s,
        "IF CPP-T-STATUS (CPP-SELF) = 1 ADD 1 TO CPP-EPOCH END-IF.",
    );
    s.push_str("CPP-RUN.\n");
    l(
        &mut s,
        &format!(
            "GO TO {} DEPENDING ON CPP-T-KIND (CPP-SELF).",
            dispatch.join(" ")
        ),
    );
    l(&mut s, "DISPLAY \"cobolpp: bad task kind\" UPON SYSERR");
    l(&mut s, "STOP RUN.");
    s.push_str(&sm_text);
    s.push_str(&native_text);
    s.push_str("CPP-HELPERS SECTION.\nCPP-SPAWN.\n");
    l(&mut s, "MOVE 0 TO CPP-NEW");
    l(
        &mut s,
        &format!("PERFORM VARYING CPP-I FROM 1 BY 1 UNTIL CPP-I > {}", n),
    );
    l(&mut s, "    IF CPP-T-STATUS (CPP-I) = 0");
    l(&mut s, "        MOVE CPP-I TO CPP-NEW");
    l(&mut s, "        EXIT PERFORM");
    l(&mut s, "    END-IF");
    l(&mut s, "END-PERFORM");
    l(&mut s, "IF CPP-NEW = 0");
    for p in panic_lines(&format!(
        "more than {} goroutines at once, main included (cobolpp --max-routines)",
        n
    )) {
        l(&mut s, &format!("    {}", p));
    }
    l(&mut s, "END-IF");
    l(&mut s, "MOVE 1 TO CPP-T-STATUS (CPP-NEW)");
    l(&mut s, "MOVE 0 TO CPP-T-SP (CPP-NEW)");
    if errors {
        // a slot used before starts with no error
        l(&mut s, "MOVE 0 TO CPP-T-FAILED (CPP-NEW)");
        l(&mut s, "MOVE SPACES TO CPP-T-ESTATUS (CPP-NEW)");
        l(&mut s, "MOVE SPACES TO CPP-T-ETEXT (CPP-NEW)");
    }
    for k in 1..=g.d.fair {
        // a slot used before starts each SELECT FAIR at its first case
        l(&mut s, &format!("MOVE 0 TO CPP-T-FAIR-{} (CPP-NEW)", k));
    }
    l(&mut s, "ADD 1 TO CPP-EPOCH.");
    s
}

fn relevel(it: &mut DataItem, depth: u8, g: &mut Global, template: bool) {
    if !matches!(it.level, 88 | 66 | 78) {
        it.level = 10 + 5 * depth;
    }
    if it.level > 49 && it.level != 88 {
        g.err(it.pos, "routine locals nest too deep (at most 7 levels)");
    }
    if template {
        it.name = None;
        if let Some(o) = &mut it.occurs {
            o.indexed_by.clear();
            o.keys.clear();
            if o.depending_on.is_some() {
                o.depending_on = None;
                o.min = o.max;
            }
        }
        it.children
            .retain(|c| c.level != 88 && c.level != 66 && c.redefines.is_none());
    }
    for c in &mut it.children {
        relevel(c, depth + 1, g, template);
    }
}

fn locals_table(r: &Routine, recs: Vec<DataItem>, g: &mut Global) -> Vec<String> {
    let mut v = vec![
        format!("01 CPP-L-{}.", r.name),
        format!("   05 CPP-L-{}-E OCCURS {}.", r.name, g.opts.max_routines),
    ];
    let mut tpl = vec![format!("01 CPP-L-{}-TPL.", r.name)];
    for rec in recs {
        let mut a = rec.clone();
        relevel(&mut a, 0, g, false);
        v.push(printer::data_item(&a));
        if rec.redefines.is_none() {
            let mut b = rec;
            relevel(&mut b, 0, g, true);
            tpl.push(printer::data_item(&b));
        }
    }
    v.extend(tpl);
    v
}

// ---------------------------------------------------------------- the state machine

#[derive(Clone)]
struct Ctx {
    sentence_end: String,
    para_end: String,
    section_end: String,
    /// (continue, end) of the innermost flattened loop
    lp: Option<(String, String)>,
}

enum Body<'b> {
    Stmts(&'b [Statement]),
    Call(&'b PerformTarget, Pos),
}

struct Sm<'a, 'g, 'p> {
    k: usize,
    name: String,
    routine: bool,
    paras: &'p [ParaInfo<'p>],
    g: &'g mut Global<'a>,
    out: Vec<String>,
    open: bool,
    labels: usize,
    pcs: Vec<String>,
    used: HashSet<String>,
    entry: HashMap<String, String>,
    sections: HashMap<String, Vec<usize>>,
    sm: HashSet<usize>,
}

impl<'a, 'g, 'p> Sm<'a, 'g, 'p> {
    fn new(
        k: usize,
        name: &str,
        routine: bool,
        paras: &'p [ParaInfo<'p>],
        g: &'g mut Global<'a>,
    ) -> Self {
        let mut sections: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, p) in paras.iter().enumerate() {
            if !p.section.is_empty() {
                sections.entry(p.section.clone()).or_default().push(i);
            }
        }
        Sm {
            k,
            name: name.to_string(),
            routine,
            paras,
            g,
            out: vec![],
            open: false,
            labels: 0,
            pcs: vec![],
            used: HashSet::new(),
            entry: HashMap::new(),
            sections,
            sm: HashSet::new(),
        }
    }

    fn label(&mut self) -> String {
        self.labels += 1;
        format!("CPP-K{}-{}", self.k, self.labels)
    }

    fn pc(&mut self, l: &str) -> usize {
        if let Some(i) = self.pcs.iter().position(|x| x == l) {
            return i + 1;
        }
        self.pcs.push(l.to_string());
        self.pcs.len()
    }

    fn line(&mut self, s: impl Into<String>) {
        let s = s.into();
        for l in s.lines() {
            self.out.push(format!("    {}", l));
        }
        self.open = true;
    }

    fn start(&mut self, l: &str) {
        if self.open {
            self.out.push("    .".into());
        }
        self.out.push(format!("{}.", l));
        self.open = false;
    }

    fn goto(&mut self, l: &str) {
        self.used.insert(l.to_string());
        self.line(format!("GO TO {}", l));
    }

    /// Paragraph indexes a PERFORM target covers.
    fn range(&self, t: &PerformTarget) -> Option<(usize, usize)> {
        let first = |n: &str| -> Option<usize> {
            self.paras
                .iter()
                .position(|p| p.name == n)
                .or_else(|| self.sections.get(n).and_then(|v| v.first().cloned()))
        };
        let last = |n: &str| -> Option<usize> {
            self.paras
                .iter()
                .position(|p| p.name == n)
                .or_else(|| self.sections.get(n).and_then(|v| v.last().cloned()))
        };
        let a = first(&t.from)?;
        let b = match &t.thru {
            Some(th) => last(th)?,
            None => last(&t.from)?,
        };
        Some((a, b.max(a)))
    }

    fn blocks(&self, st: &Statement) -> bool {
        any_stmt(st, &|s| match &s.stmt {
            Stmt::Call { .. } => {
                matches!(marker(&s.stmt), Some((k, _)) if k != "GO" && k != "CLOSE")
            }
            Stmt::Evaluate { .. } => is_select(&s.stmt),
            Stmt::GoTo { .. } => true,
            Stmt::GoBack { .. } => self.routine,
            Stmt::Exit {
                kind: ExitKind::Program { .. },
            } => self.routine,
            Stmt::Perform {
                target: Some(t), ..
            } => match self.range(t) {
                Some((a, b)) => (a..=b).any(|i| self.sm.contains(&i)),
                None => false,
            },
            _ => false,
        })
    }

    fn escapes(st: &Statement, in_loop: bool) -> bool {
        match &st.stmt {
            Stmt::Exit {
                kind: ExitKind::Paragraph | ExitKind::Section,
            }
            | Stmt::NextSentence => return true,
            Stmt::Exit {
                kind: ExitKind::Perform { .. },
            } => return !in_loop,
            Stmt::If {
                then: Branch::NextSentence,
                ..
            } => return true,
            Stmt::If {
                otherwise: Some(Branch::NextSentence),
                ..
            } => return true,
            _ => {}
        }
        let inner_loop = in_loop || matches!(&st.stmt, Stmt::Perform { body: Some(_), .. });
        children(&st.stmt)
            .iter()
            .any(|b| b.iter().any(|s| Self::escapes(s, inner_loop)))
    }

    fn flatten(&self, st: &Statement) -> bool {
        self.blocks(st) || Self::escapes(st, false)
    }

    fn compute_sm(&mut self) {
        loop {
            let mut changed = false;
            for (i, p) in self.paras.iter().enumerate() {
                if self.sm.contains(&i) {
                    continue;
                }
                let b = p
                    .para
                    .sentences
                    .iter()
                    .any(|se| se.statements.iter().any(|st| self.blocks(st)));
                if b {
                    self.sm.insert(i);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn compile(&mut self) {
        self.compute_sm();
        if self.paras.is_empty() {
            let e = self.label();
            self.pc(&e);
            self.start(&e);
            self.finish();
            return;
        }
        let entries: Vec<String> = (0..self.paras.len()).map(|_| self.label()).collect();
        for (i, p) in self.paras.iter().enumerate() {
            if !p.name.is_empty() {
                self.entry.insert(p.name.clone(), entries[i].clone());
            }
        }
        for (s, v) in self.sections.clone() {
            self.entry.insert(s, entries[v[0]].clone());
        }
        self.pc(&entries[0]);
        // which paragraphs end a perform range
        let mut ends = HashSet::new();
        for p in self.paras.iter() {
            for se in &p.para.sentences {
                for st in &se.statements {
                    collect_targets(st, &mut |t| {
                        if let Some((_, b)) = self.range(t) {
                            ends.insert(b);
                        }
                    });
                }
            }
        }
        let secs: Vec<String> = self.sections.keys().cloned().collect();
        let sec_end: HashMap<String, String> =
            secs.into_iter().map(|s| (s, self.label())).collect();
        for i in 0..self.paras.len() {
            let p = &self.paras[i];
            self.start(&entries[i]);
            let para_end = self.label();
            let section_end = sec_end
                .get(&p.section)
                .cloned()
                .unwrap_or_else(|| para_end.clone());
            if self.sm.contains(&i) {
                for se in &p.para.sentences {
                    let c = Ctx {
                        sentence_end: self.label(),
                        para_end: para_end.clone(),
                        section_end: section_end.clone(),
                        lp: None,
                    };
                    for st in &se.statements {
                        self.stmt(st, &c);
                    }
                    if self.used.contains(&c.sentence_end) {
                        self.start(&c.sentence_end);
                    }
                }
            } else {
                let n = p.native.clone();
                self.line(format!("PERFORM {}", n));
            }
            if self.used.contains(&para_end) {
                self.start(&para_end);
            }
            let last_of_section = self
                .sections
                .get(&p.section)
                .map(|v| *v.last().unwrap() == i)
                .unwrap_or(false);
            if last_of_section && self.used.contains(&section_end) {
                self.start(&section_end);
            }
            if ends.contains(&i) {
                self.line("MOVE CPP-T-SP (CPP-SELF) TO CPP-SPX");
                self.line(format!(
                    "IF CPP-SPX > 0 AND CPP-T-REND (CPP-SELF, CPP-SPX) = {}",
                    i + 1
                ));
                self.line("    MOVE CPP-T-RPC (CPP-SELF, CPP-SPX) TO CPP-T-PC (CPP-SELF)");
                self.line("    SUBTRACT 1 FROM CPP-T-SP (CPP-SELF)");
                self.line(format!("    GO TO CPP-K{}", self.k));
                self.line("END-IF");
            }
        }
        self.finish();
    }

    fn finish(&mut self) {
        if self.routine {
            self.line("GO TO CPP-EXIT");
        } else {
            self.line("STOP RUN");
        }
        self.line(".");
        self.open = false;
    }

    fn text(&self) -> String {
        let mut s = format!(
            "*> ---- {}\nCPP-K{}.\n    MOVE CPP-T-PC (CPP-SELF) TO CPP-PCX\n",
            self.name, self.k
        );
        s.push_str(&format!(
            "    GO TO {} DEPENDING ON CPP-PCX.\n",
            self.pcs.join("\n          ")
        ));
        s.push_str("    DISPLAY \"cobolpp: bad resume point\" UPON SYSERR\n    STOP RUN.\n");
        for l in &self.out {
            s.push_str(l);
            s.push('\n');
        }
        s
    }

    /// Paragraphs that never block, printed as written for the state machine to PERFORM.
    fn native_text(&self) -> String {
        let mut s = String::new();
        let mut cur: Option<String> = None;
        for (i, p) in self.paras.iter().enumerate() {
            if self.sm.contains(&i) {
                continue;
            }
            let sec = if p.section.is_empty() {
                format!("CPP-NATIVE-{}", self.k)
            } else {
                p.section.clone()
            };
            if cur.as_ref() != Some(&sec) {
                s.push_str(&format!("{} SECTION.\n", sec));
                cur = Some(sec);
            }
            s.push_str(&format!("{}.\n", p.native));
            for se in &p.para.sentences {
                for st in &se.statements {
                    s.push_str(&printer::statement(st, 4));
                }
                s.push_str("    .\n");
            }
        }
        s
    }

    fn native(&mut self, st: &Statement) {
        let t = printer::statement(st, 0);
        self.line(t);
    }

    fn print_with_gotos(&mut self, st: Stmt, pos: Pos) {
        let t = printer::statement(&stmt(pos, st), 0);
        self.line(t);
    }

    fn go(l: &str, pos: Pos) -> Vec<Statement> {
        vec![stmt(
            pos,
            Stmt::GoTo {
                targets: vec![l.to_string()],
                depending: None,
            },
        )]
    }

    fn stmts(&mut self, v: &[Statement], c: &Ctx) {
        for s in v {
            self.stmt(s, c);
        }
    }

    fn stmt(&mut self, st: &Statement, c: &Ctx) {
        if !self.flatten(st) {
            self.native(st);
            return;
        }
        let pos = st.pos;
        if let Some((k, a)) = marker(&st.stmt) {
            self.blocking(&k, &a, st, c);
            return;
        }
        if is_select(&st.stmt) {
            self.select(st, c);
            return;
        }
        match &st.stmt {
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let (lt, le, lend) = (self.label(), self.label(), self.label());
                self.used.insert(lt.clone());
                self.used.insert(le.clone());
                self.print_with_gotos(
                    Stmt::If {
                        cond: cond.clone(),
                        then: Branch::Statements {
                            body: Self::go(&lt, pos),
                        },
                        otherwise: Some(Branch::Statements {
                            body: Self::go(&le, pos),
                        }),
                    },
                    pos,
                );
                self.start(&lt);
                self.branch(then, c);
                self.goto(&lend);
                self.start(&le);
                if let Some(o) = otherwise {
                    self.branch(o, c);
                }
                self.start(&lend);
            }
            Stmt::Evaluate {
                subjects,
                whens,
                other,
            } => {
                let lend = self.label();
                let ls: Vec<String> = whens.iter().map(|_| self.label()).collect();
                let lo = self.label();
                let w2: Vec<WhenClause> = whens
                    .iter()
                    .zip(&ls)
                    .map(|(w, l)| WhenClause {
                        conditions: w.conditions.clone(),
                        body: Self::go(l, pos),
                    })
                    .collect();
                self.print_with_gotos(
                    Stmt::Evaluate {
                        subjects: subjects.clone(),
                        whens: w2,
                        other: Some(Self::go(&lo, pos)),
                    },
                    pos,
                );
                for (w, l) in whens.iter().zip(&ls) {
                    self.start(l);
                    self.stmts(&w.body, c);
                    self.goto(&lend);
                }
                self.start(&lo);
                if let Some(o) = other {
                    self.stmts(o, c);
                }
                self.start(&lend);
            }
            Stmt::Perform {
                target: None,
                kind,
                body: Some(b),
            } => self.looped(kind, Body::Stmts(b), c, pos),
            Stmt::Perform {
                target: Some(t),
                kind,
                body: None,
            } => self.looped(kind, Body::Call(t, pos), c, pos),
            Stmt::GoTo { targets, depending } => {
                let mut ls = vec![];
                for t in targets {
                    match self.entry.get(t) {
                        Some(l) => ls.push(l.clone()),
                        None => self.g.err(
                            pos,
                            format!("GO TO {}: no such paragraph in {}", t, self.name),
                        ),
                    }
                }
                match depending {
                    Some(d) => self.line(format!(
                        "GO TO {} DEPENDING ON {}",
                        ls.join(" "),
                        printer::ident(d)
                    )),
                    None => self.line(format!("GO TO {}", ls.join(" "))),
                }
            }
            Stmt::Exit { kind } => match kind {
                ExitKind::Paragraph => self.goto(&c.para_end),
                ExitKind::Section => self.goto(&c.section_end),
                ExitKind::Perform { cycle } => match &c.lp {
                    Some((cont, end)) => {
                        let l = if *cycle { cont.clone() } else { end.clone() };
                        self.goto(&l)
                    }
                    None => self.g.err(pos, "EXIT PERFORM outside an inline PERFORM"),
                },
                ExitKind::Program { .. } => self.line("GO TO CPP-EXIT"),
                _ => self.native(st),
            },
            Stmt::GoBack { .. } => self.line("GO TO CPP-EXIT"),
            Stmt::NextSentence => self.goto(&c.sentence_end),
            other => {
                let verb = format!("{:?}", other)
                    .split([' ', '{'])
                    .next()
                    .unwrap_or("")
                    .to_uppercase();
                self.g.err(
                    pos,
                    format!("a SEND, RECEIVE, SELECT, YIELD or WAIT inside {}'s AT END/ON SIZE ERROR/SEARCH phrases isn't supported yet; move it after the {}", verb, verb),
                );
                self.native(st);
            }
        }
    }

    fn branch(&mut self, b: &Branch, c: &Ctx) {
        match b {
            Branch::NextSentence => self.goto(&c.sentence_end),
            Branch::Statements { body } => self.stmts(body, c),
        }
    }

    fn body(&mut self, b: &Body, c: &Ctx) {
        match b {
            Body::Stmts(v) => self.stmts(v, c),
            Body::Call(t, pos) => self.call(t, *pos),
        }
    }

    fn call(&mut self, t: &PerformTarget, pos: Pos) {
        let Some((a, b)) = self.range(t) else {
            self.g.err(
                pos,
                format!(
                    "PERFORM {}: no such paragraph or section in {}",
                    t.from, self.name
                ),
            );
            return;
        };
        let ret = self.label();
        let pc = self.pc(&ret);
        let depth = self.g.opts.stack_depth;
        self.line("MOVE CPP-T-SP (CPP-SELF) TO CPP-SPX");
        self.line("ADD 1 TO CPP-SPX");
        self.line(format!("IF CPP-SPX > {}", depth));
        for l in panic_lines(&format!(
            "PERFORM nested deeper than {} in a goroutine (cobolpp --stack-depth)",
            depth
        )) {
            self.line(format!("    {}", l));
        }
        self.line("END-IF");
        self.line("MOVE CPP-SPX TO CPP-T-SP (CPP-SELF)");
        self.line(format!("MOVE {} TO CPP-T-RPC (CPP-SELF, CPP-SPX)", pc));
        self.line(format!("MOVE {} TO CPP-T-REND (CPP-SELF, CPP-SPX)", b + 1));
        let e = self
            .entry
            .get(&self.paras[a].name)
            .cloned()
            .or_else(|| self.entry.get(&t.from).cloned())
            .unwrap_or_default();
        self.goto(&e);
        self.start(&ret);
    }

    fn tmp(&mut self) -> String {
        self.g.tmps += 1;
        format!("CPP-T-TMP (CPP-SELF, {})", self.g.tmps)
    }

    fn assign(&self, var: &Ident, e: &Expr) -> String {
        let v = printer::ident(var);
        match e {
            Expr::Operand { operand } if self.g.indexes.contains(&var.name) => {
                format!("SET {} TO {}", v, printer::operand(operand))
            }
            Expr::Operand { operand } => format!("MOVE {} TO {}", printer::operand(operand), v),
            _ => format!("COMPUTE {} = {}", v, printer::expr(e)),
        }
    }

    fn increment(&self, var: &Ident, by: &Expr) -> String {
        let v = printer::ident(var);
        match by {
            Expr::Operand { operand } if self.g.indexes.contains(&var.name) => {
                format!("SET {} UP BY {}", v, printer::operand(operand))
            }
            Expr::Operand { operand } => format!("ADD {} TO {}", printer::operand(operand), v),
            _ => format!("COMPUTE {} = {} + ({})", v, v, printer::expr(by)),
        }
    }

    fn cond_goto(&mut self, cond: &Cond, l: &str, pos: Pos) {
        self.used.insert(l.to_string());
        self.print_with_gotos(
            Stmt::If {
                cond: cond.clone(),
                then: Branch::Statements {
                    body: Self::go(l, pos),
                },
                otherwise: None,
            },
            pos,
        );
    }

    fn looped(&mut self, kind: &PerformKind, body: Body, c: &Ctx, pos: Pos) {
        let mut inner = c.clone();
        match kind {
            PerformKind::Once => {
                let end = self.label();
                if matches!(body, Body::Stmts(_)) {
                    inner.lp = Some((end.clone(), end.clone()));
                }
                self.body(&body, &inner);
                self.start(&end);
            }
            PerformKind::Times { count } => {
                let t = self.tmp();
                let (top, end) = (self.label(), self.label());
                self.line(format!("MOVE {} TO {}", printer::operand(count), t));
                self.start(&top);
                self.line(format!("IF {} <= 0", t));
                self.goto(&end);
                self.line("END-IF");
                self.line(format!("SUBTRACT 1 FROM {}", t));
                if matches!(body, Body::Stmts(_)) {
                    inner.lp = Some((top.clone(), end.clone()));
                }
                self.body(&body, &inner);
                self.goto(&top);
                self.start(&end);
            }
            PerformKind::Until { test_after, cond } => {
                let (top, test, end) = (self.label(), self.label(), self.label());
                if matches!(body, Body::Stmts(_)) {
                    inner.lp = Some((
                        if *test_after {
                            test.clone()
                        } else {
                            top.clone()
                        },
                        end.clone(),
                    ));
                }
                self.start(&top);
                if !test_after {
                    self.cond_goto(cond, &end, pos);
                    self.body(&body, &inner);
                    self.goto(&top);
                } else {
                    self.body(&body, &inner);
                    self.start(&test);
                    self.cond_goto(cond, &end, pos);
                    self.goto(&top);
                }
                self.start(&end);
            }
            PerformKind::Forever => {
                let (top, end) = (self.label(), self.label());
                if matches!(body, Body::Stmts(_)) {
                    inner.lp = Some((top.clone(), end.clone()));
                }
                self.start(&top);
                self.body(&body, &inner);
                self.goto(&top);
                self.start(&end);
            }
            PerformKind::Varying {
                test_after,
                clauses,
            } => {
                let end = self.label();
                if *test_after {
                    if clauses.len() != 1 {
                        self.g.err(pos, "PERFORM VARYING ... AFTER WITH TEST AFTER around a channel operation isn't supported yet");
                        return;
                    }
                    let cl = &clauses[0];
                    let (top, test) = (self.label(), self.label());
                    let a = self.assign(&cl.var, &cl.from);
                    self.line(a);
                    self.start(&top);
                    if matches!(body, Body::Stmts(_)) {
                        inner.lp = Some((test.clone(), end.clone()));
                    }
                    self.body(&body, &inner);
                    self.start(&test);
                    self.cond_goto(&cl.until, &end, pos);
                    let inc = self.increment(&cl.var, &cl.by);
                    self.line(inc);
                    self.goto(&top);
                } else {
                    self.varying(clauses, 0, &end, &end, &body, c, pos);
                }
                self.start(&end);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn varying(
        &mut self,
        cl: &[VaryingClause],
        i: usize,
        out: &str,
        end: &str,
        body: &Body,
        c: &Ctx,
        pos: Pos,
    ) {
        let (top, inc) = (self.label(), self.label());
        let a = self.assign(&cl[i].var, &cl[i].from);
        self.line(a);
        self.start(&top);
        self.cond_goto(&cl[i].until, out, pos);
        if i + 1 < cl.len() {
            self.varying(cl, i + 1, &inc, end, body, c, pos);
        } else {
            let mut inner = c.clone();
            if matches!(body, Body::Stmts(_)) {
                inner.lp = Some((inc.clone(), end.to_string()));
            }
            self.body(body, &inner);
        }
        self.start(&inc);
        let n = self.increment(&cl[i].var, &cl[i].by);
        self.line(n);
        self.goto(&top);
    }

    // ---- channel operations

    fn chan(&mut self, name: &str, pos: Pos) -> Option<Channel> {
        match self.g.channels.get(name) {
            Some(c) => Some((*c).clone()),
            None => {
                self.g.err(pos, format!("{} is not a CHANNEL", name));
                None
            }
        }
    }

    fn pop_lines(c: &Channel, into: Option<&str>) -> Vec<String> {
        let p = format!("CPP-CH-{}", c.name);
        let mut v = vec![];
        if let Some(x) = into {
            v.push(format!("MOVE {}-V ({}-HEAD) TO {}", p, p, x));
        }
        v.push(format!("ADD 1 TO {}-HEAD", p));
        v.push(format!(
            "IF {}-HEAD > {} MOVE 1 TO {}-HEAD END-IF",
            p,
            c.cap.max(1),
            p
        ));
        v.push(format!("SUBTRACT 1 FROM {}-N", p));
        v.push("ADD 1 TO CPP-EPOCH".into());
        v
    }

    fn push_lines(c: &Channel, stage: &str) -> Vec<String> {
        let p = format!("CPP-CH-{}", c.name);
        vec![
            format!("MOVE {} TO {}-V ({}-TAIL)", stage, p, p),
            format!("ADD 1 TO {}-TAIL", p),
            format!(
                "IF {}-TAIL > {} MOVE 1 TO {}-TAIL END-IF",
                p,
                c.cap.max(1),
                p
            ),
            format!("ADD 1 TO {}-N", p),
            "ADD 1 TO CPP-EPOCH".into(),
        ]
    }

    fn send_ready(c: &Channel) -> String {
        let p = format!("CPP-CH-{}", c.name);
        if c.cap > 0 {
            format!("{}-N < {}", p, c.cap)
        } else {
            format!("{}-N = 0 AND {}-WAIT > 0", p, p)
        }
    }

    fn closed_panic(&mut self, c: &Channel) {
        self.line(format!("IF CPP-CH-{}-CLOSED = 1", c.name));
        for l in panic_lines("send on closed channel") {
            self.line(format!("    {}", l));
        }
        self.line("END-IF");
    }

    /// One SELECT case: take it if it can go now.
    fn probe(recv: bool, ch: &Channel, arg: Option<&str>, label: &str, dereg: &[String]) -> Vec<String> {
        let p = format!("CPP-CH-{}", ch.name);
        let mut v = vec![];
        if recv {
            v.push(format!("IF {}-N > 0", p));
            v.extend(dereg.iter().cloned());
            v.extend(Self::pop_lines(ch, arg).into_iter().map(|l| format!("    {}", l)));
            v.push(format!("    GO TO {}", label));
            v.push("END-IF".into());
            v.push(format!("IF {}-CLOSED = 1", p));
            v.extend(dereg.iter().cloned());
            if let Some(x) = arg {
                v.push(format!("    INITIALIZE {}", x));
            }
            v.push(format!("    GO TO {}", label));
            v.push("END-IF".into());
        } else {
            v.push(format!("IF {}-CLOSED = 1", p));
            v.extend(panic_lines("send on closed channel").into_iter().map(|l| format!("    {}", l)));
            v.push("END-IF".into());
            v.push(format!("IF {}", Self::send_ready(ch)));
            v.extend(dereg.iter().cloned());
            v.extend(Self::push_lines(ch, arg.unwrap_or("")).into_iter().map(|l| format!("    {}", l)));
            v.push(format!("    GO TO {}", label));
            v.push("END-IF".into());
        }
        v
    }

    fn block_at(&mut self, l: &str) {
        let pc = self.pc(l);
        self.line(format!("MOVE {} TO CPP-T-PC (CPP-SELF)", pc));
        self.line("GO TO CPP-BLOCK");
    }

    fn using0(st: &Statement) -> Option<String> {
        if let Stmt::Call { using, .. } = &st.stmt {
            if let Some(Some(v)) = using.first().map(|a| a.value.as_ref()) {
                return Some(printer::operand(v));
            }
        }
        None
    }

    fn blocking(&mut self, k: &str, a: &str, st: &Statement, cx: &Ctx) {
        let pos = st.pos;
        match k {
            "SEND" => {
                let Some(c) = self.chan(a, pos) else { return };
                let stage = Self::using0(st).unwrap_or_default();
                let (try_, next) = (self.label(), self.label());
                self.start(&try_);
                self.closed_panic(&c);
                self.line(format!("IF {}", Self::send_ready(&c)));
                for l in Self::push_lines(&c, &stage) {
                    self.line(format!("    {}", l));
                }
                self.line(format!("    GO TO {}", next));
                self.line("END-IF");
                self.block_at(&try_);
                self.start(&next);
            }
            "RECV" => {
                let Some(c) = self.chan(a, pos) else { return };
                let into = Self::using0(st);
                let hs = handlers_of(&st.stmt);
                let closed_body: Vec<Statement> = hs
                    .iter()
                    .filter(|h| !h.not)
                    .flat_map(|h| h.body.clone())
                    .collect();
                let ok_body: Vec<Statement> = hs
                    .iter()
                    .filter(|h| h.not)
                    .flat_map(|h| h.body.clone())
                    .collect();
                let (first, resume, lok, lclosed, next) = (
                    self.label(),
                    self.label(),
                    self.label(),
                    self.label(),
                    self.label(),
                );
                let p = format!("CPP-CH-{}", c.name);
                for (lab, registered) in [(first.clone(), false), (resume.clone(), true)] {
                    self.start(&lab);
                    self.line(format!("IF {}-N > 0", p));
                    if registered {
                        self.line(format!("    SUBTRACT 1 FROM {}-WAIT", p));
                    }
                    for l in Self::pop_lines(&c, into.as_deref()) {
                        self.line(format!("    {}", l));
                    }
                    self.line(format!("    GO TO {}", lok));
                    self.line("END-IF");
                    self.line(format!("IF {}-CLOSED = 1", p));
                    if registered {
                        self.line(format!("    SUBTRACT 1 FROM {}-WAIT", p));
                    }
                    if let Some(x) = &into {
                        self.line(format!("    INITIALIZE {}", x));
                    }
                    self.line(format!("    GO TO {}", lclosed));
                    self.line("END-IF");
                    if !registered {
                        self.line(format!("ADD 1 TO {}-WAIT", p));
                        self.line("ADD 1 TO CPP-EPOCH");
                    }
                    self.block_at(&resume);
                }
                self.start(&lok);
                self.stmts(&ok_body, cx);
                self.goto(&next);
                self.start(&lclosed);
                self.stmts(&closed_body, cx);
                self.start(&next);
            }
            "YIELD" => {
                let next = self.label();
                let pc = self.pc(&next);
                self.line(format!("MOVE {} TO CPP-T-PC (CPP-SELF)", pc));
                self.line("GO TO CPP-YIELD");
                self.start(&next);
            }
            "WAIT" => {
                let next = self.label();
                self.block_at(&next);
                self.start(&next);
            }
            _ => self
                .g
                .err(pos, format!("internal: unexpected marker {}", k)),
        }
    }

    fn select(&mut self, st: &Statement, c: &Ctx) {
        let pos = st.pos;
        let Stmt::Evaluate { whens, other, .. } = &st.stmt else {
            return;
        };
        struct Case {
            recv: bool,
            ch: Channel,
            arg: Option<String>,
            label: String,
            body: Vec<Statement>,
        }
        let mut cases = vec![];
        // SELECT FAIR: where this task took a case last time, 0 before the first
        let mut fair: Option<String> = None;
        for w in whens {
            let Some(first) = w.body.first() else {
                continue;
            };
            let Some((k, a)) = marker(&first.stmt) else {
                self.g.err(pos, "internal: SELECT case without its marker");
                continue;
            };
            if k == "FAIR" {
                fair = Some(format!("CPP-T-FAIR-{} (CPP-SELF)", a));
                continue;
            }
            let Some(ch) = self.chan(&a, pos) else {
                continue;
            };
            let label = self.label();
            cases.push(Case {
                recv: k == "CASE-RECV",
                ch,
                arg: Self::using0(first),
                label,
                body: w.body[1..].to_vec(),
            });
        }
        let (first, resume, lother, lend) =
            (self.label(), self.label(), self.label(), self.label());
        let recv_chans: Vec<String> = cases
            .iter()
            .filter(|c| c.recv)
            .map(|c| format!("CPP-CH-{}", c.ch.name))
            .collect();
        for (lab, registered) in [(first.clone(), false), (resume.clone(), true)] {
            self.start(&lab);
            let dereg: Vec<String> = if registered {
                recv_chans
                    .iter()
                    .map(|r| format!("    SUBTRACT 1 FROM {}-WAIT", r))
                    .collect()
            } else {
                vec![]
            };
            // Source order looks at every case once. SELECT FAIR looks at the
            // cases after the one it took last, then from the first up to it.
            let passes: Vec<(usize, Option<String>)> = match &fair {
                None => vec![(0, None)],
                Some(at) => vec![(0, Some(format!("{} <", at))), (1, Some(format!("{} >=", at)))],
            };
            for (_, guard) in &passes {
                for (i, cs) in cases.iter().enumerate() {
                    let lines = Self::probe(cs.recv, &cs.ch, cs.arg.as_deref(), &cs.label, &dereg);
                    match guard {
                        None => lines.into_iter().for_each(|l| self.line(l)),
                        Some(g) => {
                            self.line(format!("IF {} {}", g, i + 1));
                            lines.into_iter().for_each(|l| self.line(format!("    {}", l)));
                            self.line("END-IF");
                        }
                    }
                }
            }
            if other.is_some() {
                if registered {
                    for r in &recv_chans {
                        self.line(format!("SUBTRACT 1 FROM {}-WAIT", r));
                    }
                }
                self.goto(&lother);
            } else {
                if !registered && !recv_chans.is_empty() {
                    for r in &recv_chans {
                        self.line(format!("ADD 1 TO {}-WAIT", r));
                    }
                    self.line("ADD 1 TO CPP-EPOCH");
                }
                self.block_at(&resume);
            }
        }
        for (i, cs) in cases.iter().enumerate() {
            self.start(&cs.label);
            if let Some(at) = &fair {
                self.line(format!("MOVE {} TO {}", i + 1, at));
            }
            self.stmts(&cs.body, c);
            self.goto(&lend);
        }
        self.start(&lother);
        if let Some(o) = other {
            self.stmts(o, c);
        }
        self.start(&lend);
    }
}

fn collect_targets(st: &Statement, f: &mut dyn FnMut(&PerformTarget)) {
    if let Stmt::Perform {
        target: Some(t), ..
    } = &st.stmt
    {
        f(t);
    }
    for b in children(&st.stmt) {
        for s in b {
            collect_targets(s, f);
        }
    }
}
