//! Token-level desugaring: COBOL++ in, tokens cobfront's parser reads out.
//!
//! Each COBOL++ construct becomes standard syntax that cobfront parses into
//! its ordinary AST, with a marker the lowering pass recognises:
//!
//! | COBOL++                               | parsed as                                        |
//! |---------------------------------------|--------------------------------------------------|
//! | `01 C CHANNEL [CAPACITY n] PIC ...`   | removed; the lowering declares the buffer        |
//! | `01 W WAIT-GROUP`                     | `01 W PIC S9(9) COMP-5 VALUE 0`                  |
//! | `ROUTINE R. ... END ROUTINE R.`       | `CPP-R-R SECTION.`, locals renamed `R--X (CPP-SELF)` |
//! | `GO ROUTINE R USING a b`              | `CALL "CPP:GO:R" USING a b`                      |
//! | `SEND v TO C`                         | `MOVE v TO stage` + `CALL "CPP:SEND:C" USING stage` |
//! | `RECEIVE C INTO x ON CLOSED ...`      | `CALL "CPP:RECV:C" USING x ON EXCEPTION ...`     |
//! | `CLOSE C`                             | `CALL "CPP:CLOSE:C"`                             |
//! | `YIELD`                               | `CALL "CPP:YIELD"`                               |
//! | `WAIT UNTIL cond` / `WAIT W`          | `PERFORM UNTIL cond CALL "CPP:WAIT" END-PERFORM` |
//! | `SELECT WHEN RECEIVE ... END-SELECT`  | `EVALUATE CPP-SELECT WHEN 1 CALL "CPP:CASE-RECV:C" ...` |
//! | `05 U UNION TAGGED BY T` + `WHEN "x"` | plain group; `88 CPP-V-U-V VALUE "x"` under T    |
//! | `MATCH X WHEN v ... END-MATCH`        | `EVALUATE TRUE WHEN <88> ...`, checked exhaustive |
//! | `SET U TO V` (U a union)              | `SET CPP-V-U-V TO TRUE INITIALIZE V`             |
//! | `F"x = {X}"`                          | the literal `"@CPPF1@"`; lowering builds the text |

use cobfront::diag::{Diagnostic, Pos};
use cobfront::lexer::{lex_str, TokKind, Token};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct Channel {
    pub name: String,
    /// 0: unbuffered (a send waits for a receiver).
    pub cap: u32,
    /// The element's data description clauses, as written (`PIC 9(4) COMP`).
    pub elem: String,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct Routine {
    pub name: String,
    /// Renamed parameter names (`WORKER--ID`).
    pub params: Vec<String>,
    /// Renamed names of the routine's 01/77 local records.
    pub records: Vec<String>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct Union {
    pub name: String,
    pub tag: String,
    /// (variant name, tag literal as written)
    pub variants: Vec<(String, String)>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub enum FPart {
    Lit(String),
    /// A `{name}` hole: its tokens (renamed in a routine) and an optional
    /// PICTURE after a colon (`{AMOUNT:$$,$$9.99}`).
    Hole {
        toks: Vec<Token>,
        text: String,
        fmt: Option<String>,
    },
}

#[derive(Debug, Clone)]
pub struct FString {
    pub n: usize,
    pub parts: Vec<FPart>,
    pub pos: Pos,
}

#[derive(Debug, Default)]
pub struct Desugared {
    pub tokens: Vec<Token>,
    pub channels: Vec<Channel>,
    pub routines: Vec<Routine>,
    pub unions: Vec<Union>,
    pub fstrings: Vec<FString>,
    pub diagnostics: Vec<Diagnostic>,
    /// Routines, channels or a blocking statement: the program needs the scheduler.
    pub concurrent: bool,
}

pub const MARK_PREFIX: &str = "CPP:";

/// Words that start a statement (or end a condition): a WAIT UNTIL condition
/// runs up to the first of these.
const VERBS: &[&str] = &[
    "ACCEPT",
    "ADD",
    "ALTER",
    "CALL",
    "CANCEL",
    "CLOSE",
    "COMPUTE",
    "CONTINUE",
    "DELETE",
    "DISPLAY",
    "DIVIDE",
    "EVALUATE",
    "EXIT",
    "GO",
    "GOBACK",
    "IF",
    "INITIALIZE",
    "INSPECT",
    "MERGE",
    "MOVE",
    "MULTIPLY",
    "OPEN",
    "PERFORM",
    "READ",
    "RELEASE",
    "RETURN",
    "REWRITE",
    "SEARCH",
    "SET",
    "SORT",
    "START",
    "STOP",
    "STRING",
    "SUBTRACT",
    "UNSTRING",
    "WRITE",
    "ELSE",
    "WHEN",
    "SEND",
    "RECEIVE",
    "YIELD",
    "WAIT",
    "SELECT",
    "MATCH",
    "NOT",
    "ALLOCATE",
    "FREE",
    "ENTRY",
    "EXEC",
];

fn is_verb(t: &Token) -> bool {
    t.kind == TokKind::Word && (VERBS.contains(&t.up.as_str()) || t.up.starts_with("END-"))
}

fn w(t: &Token, s: &str) -> bool {
    t.is_word(s)
}

fn word_at(t: &[Token], i: usize, s: &str) -> bool {
    t.get(i).map(|x| w(x, s)).unwrap_or(false)
}

fn period_at(t: &[Token], i: usize) -> bool {
    t.get(i).map(|x| x.kind == TokKind::Period).unwrap_or(false)
}

/// Tokens for generated text, all at `pos`.
pub fn gen(s: &str, pos: Pos) -> Vec<Token> {
    let mut v = lex_str(s, pos);
    for t in &mut v {
        t.pos = pos;
        t.ws = true;
    }
    v
}

fn render(t: &[Token]) -> String {
    cobfront::preprocess::render(t)
}

/// Index of the RParen matching the LParen at `i`.
fn close_paren(t: &[Token], i: usize) -> usize {
    let mut d = 0;
    let mut j = i;
    while j < t.len() {
        match t[j].kind {
            TokKind::LParen => d += 1,
            TokKind::RParen => {
                d -= 1;
                if d == 0 {
                    return j;
                }
            }
            _ => {}
        }
        j += 1;
    }
    t.len() - 1
}

/// End (exclusive) of the identifier starting at `i`: a name, OF/IN qualifiers, subscripts, refmod.
fn ident_end(t: &[Token], i: usize) -> usize {
    let mut j = i + 1;
    loop {
        if j + 1 < t.len() && (w(&t[j], "OF") || w(&t[j], "IN")) && t[j + 1].kind == TokKind::Word {
            j += 2;
        } else if j < t.len() && t[j].kind == TokKind::LParen {
            j = close_paren(t, j) + 1;
        } else {
            return j;
        }
    }
}

const LEVEL_CLAUSES: &[&str] = &[
    "PIC",
    "PICTURE",
    "REDEFINES",
    "USAGE",
    "VALUE",
    "VALUES",
    "OCCURS",
    "COMP",
    "COMP-3",
    "COMP-5",
    "BINARY",
    "PACKED-DECIMAL",
    "SIGN",
    "JUSTIFIED",
    "JUST",
    "BLANK",
    "SYNC",
    "SYNCHRONIZED",
    "EXTERNAL",
    "GLOBAL",
    "INDEX",
    "POINTER",
    "CHANNEL",
    "WAIT-GROUP",
    "UNION",
    "WHEN",
    "DISPLAY",
    "IS",
];

fn entry_name(t: &[Token], start: usize) -> Option<String> {
    let n = t.get(start + 1)?;
    if n.kind == TokKind::Word && !LEVEL_CLAUSES.contains(&n.up.as_str()) && n.up != "FILLER" {
        Some(n.up.clone())
    } else {
        None
    }
}

fn is_level(t: &Token) -> Option<u8> {
    if t.kind != TokKind::Number {
        return None;
    }
    let n: u8 = t.text.parse().ok()?;
    if (1..=49).contains(&n) || matches!(n, 66 | 77 | 78 | 88) {
        Some(n)
    } else {
        None
    }
}

/// Data description entries in `t`: (start, period index).
fn entries(t: &[Token]) -> Vec<(usize, usize)> {
    let mut v = vec![];
    let mut i = 0;
    while i < t.len() {
        let at_start = i == 0 || t[i - 1].kind == TokKind::Period;
        if at_start && is_level(&t[i]).is_some() {
            let mut j = i;
            while j < t.len() && t[j].kind != TokKind::Period {
                j += 1;
            }
            v.push((i, j.min(t.len() - 1)));
            i = j + 1;
        } else {
            i += 1;
        }
    }
    v
}

struct RoutineSrc {
    name: String,
    pos: Pos,
    data: Vec<Token>,
    using: Vec<String>,
    body: Vec<Token>,
}

struct Ctx<'a> {
    channels: &'a HashMap<String, Channel>,
    routines: &'a HashSet<String>,
    unions: &'a HashMap<String, Union>,
    conds: &'a HashMap<String, Vec<String>>,
    waitgroups: &'a HashSet<String>,
    sites: usize,
    fcount: usize,
    diags: Vec<Diagnostic>,
    /// Declarations the masked code needs: global, or this routine's locals.
    decls: Vec<Token>,
    blocking: bool,
    fstrings: Vec<FString>,
}

impl<'a> Ctx<'a> {
    fn err(&mut self, pos: Pos, m: impl Into<String>) {
        self.diags.push(Diagnostic::error(pos, m));
    }
    fn stage(&mut self, ch: &Channel, pos: Pos) -> String {
        self.sites += 1;
        let name = format!("CPP-S{}", self.sites);
        self.decls
            .extend(gen(&format!("01 {} {}.", name, ch.elem), pos));
        name
    }
}

pub fn run(toks: Vec<Token>) -> Desugared {
    let mut out = Desugared::default();
    for t in &toks {
        if t.kind == TokKind::Word && t.up.starts_with("CPP-") {
            out.diagnostics.push(Diagnostic::error(
                t.pos,
                format!("{}: names starting CPP- are reserved for COBOL++", t.up),
            ));
        }
    }
    let pd = (0..toks.len().saturating_sub(1))
        .find(|&i| w(&toks[i], "PROCEDURE") && w(&toks[i + 1], "DIVISION"));
    let pd = match pd {
        Some(p) => p,
        None => {
            out.tokens = toks;
            return out;
        }
    };
    let hdr_end = (pd..toks.len())
        .find(|&i| toks[i].kind == TokKind::Period)
        .unwrap_or(toks.len() - 1);
    let prog_end = (hdr_end..toks.len().saturating_sub(1))
        .find(|&i| w(&toks[i], "END") && w(&toks[i + 1], "PROGRAM"))
        .unwrap_or(toks.len());

    // ---- routines out of the procedure division
    let mut main_body: Vec<Token> = vec![];
    let mut rsrc: Vec<RoutineSrc> = vec![];
    let mut i = hdr_end + 1;
    while i < prog_end {
        let sentence_start = toks[i - 1].kind == TokKind::Period;
        if sentence_start
            && w(&toks[i], "ROUTINE")
            && i + 2 < prog_end
            && toks[i + 1].kind == TokKind::Word
            && period_at(&toks, i + 2)
        {
            let name = toks[i + 1].up.clone();
            let pos = toks[i].pos;
            let mut j = i + 3;
            while j + 1 < prog_end && !(w(&toks[j], "END") && w(&toks[j + 1], "ROUTINE")) {
                j += 1;
            }
            if j + 1 >= prog_end {
                out.diagnostics.push(Diagnostic::error(
                    pos,
                    format!("ROUTINE {} has no END ROUTINE", name),
                ));
                break;
            }
            let inner = &toks[i + 3..j];
            let mut end = j + 2;
            if end < prog_end && toks[end].kind == TokKind::Word && toks[end].up == name {
                end += 1;
            } else if end < prog_end && toks[end].kind == TokKind::Word {
                out.diagnostics.push(Diagnostic::error(
                    toks[end].pos,
                    format!("END ROUTINE {} closes ROUTINE {}", toks[end].up, name),
                ));
                end += 1;
            }
            if period_at(&toks, end) {
                end += 1;
            }
            // split: [DATA DIVISION.] [xxx-STORAGE SECTION.] entries PROCEDURE DIVISION [USING ...]. body
            let pdi = (0..inner.len().saturating_sub(1))
                .find(|&k| w(&inner[k], "PROCEDURE") && w(&inner[k + 1], "DIVISION"));
            let (data, using, body) = match pdi {
                Some(k) => {
                    let hend = (k..inner.len())
                        .find(|&m| inner[m].kind == TokKind::Period)
                        .unwrap_or(inner.len() - 1);
                    let mut using = vec![];
                    let mut m = k + 2;
                    if word_at(inner, m, "USING") {
                        m += 1;
                        while m < hend {
                            let t = &inner[m];
                            if t.kind == TokKind::Word
                                && !matches!(
                                    t.up.as_str(),
                                    "BY" | "VALUE" | "REFERENCE" | "CONTENT"
                                )
                            {
                                using.push(t.up.clone());
                            }
                            m += 1;
                        }
                    }
                    let mut d: Vec<Token> = inner[..k].to_vec();
                    // drop the division and section headers
                    let mut cleaned = vec![];
                    let mut q = 0;
                    while q < d.len() {
                        if q + 2 < d.len() + 1
                            && q + 1 < d.len()
                            && (w(&d[q + 1], "DIVISION") || w(&d[q + 1], "SECTION"))
                            && d[q].kind == TokKind::Word
                        {
                            if !matches!(
                                d[q].up.as_str(),
                                "DATA" | "LOCAL-STORAGE" | "WORKING-STORAGE"
                            ) {
                                out.diagnostics.push(Diagnostic::error(
                                    d[q].pos,
                                    format!("a ROUTINE has only LOCAL-STORAGE, not {}", d[q].up),
                                ));
                            }
                            q += 2;
                            if period_at(&d, q) {
                                q += 1;
                            }
                            continue;
                        }
                        cleaned.push(d[q].clone());
                        q += 1;
                    }
                    d = cleaned;
                    (d, using, inner[hend + 1..].to_vec())
                }
                None => (vec![], vec![], inner.to_vec()),
            };
            rsrc.push(RoutineSrc {
                name,
                pos,
                data,
                using,
                body,
            });
            i = end;
            continue;
        }
        main_body.push(toks[i].clone());
        i += 1;
    }
    let tail: Vec<Token> = toks[prog_end..].to_vec();

    // ---- data division
    let data: Vec<Token> = toks[..pd].to_vec();
    let mut channels: HashMap<String, Channel> = HashMap::new();
    let mut chan_order = vec![];
    let mut waitgroups = HashSet::new();
    let mut unions: HashMap<String, Union> = HashMap::new();
    let mut union_order = vec![];
    let mut conds: HashMap<String, Vec<String>> = HashMap::new();
    let ents = entries(&data);
    let mut drop = HashSet::new(); // token indexes to leave out
    let mut replace: HashMap<usize, Vec<Token>> = HashMap::new(); // entry start -> replacement for the whole entry
    let mut last_named: Option<String> = None;
    let mut union_open: Option<(String, u8, Option<u8>)> = None;
    for &(s, e) in &ents {
        let lvl = is_level(&data[s]).unwrap();
        let name = entry_name(&data, s);
        if lvl == 88 {
            if let (Some(p), Some(n)) = (&last_named, &name) {
                conds.entry(p.clone()).or_default().push(n.clone());
            }
            continue;
        }
        if let Some((u, ul, cl)) = union_open.clone() {
            if lvl <= ul || lvl == 77 || lvl == 66 {
                union_open = None;
            } else {
                let cl = cl.unwrap_or(lvl);
                union_open = Some((u.clone(), ul, Some(cl)));
                if lvl == cl {
                    // a variant: NAME WHEN literal
                    let wpos = (s..e).find(|&k| w(&data[k], "WHEN"));
                    match (wpos, &name) {
                        (Some(k), Some(n)) if k + 1 < e => {
                            let lit = data[k + 1].text.clone();
                            drop.insert(k);
                            drop.insert(k + 1);
                            unions.get_mut(&u).unwrap().variants.push((n.clone(), lit));
                        }
                        _ => out.diagnostics.push(Diagnostic::error(
                            data[s].pos,
                            format!(
                                "each variant of UNION {} needs a name and WHEN <tag value>",
                                u
                            ),
                        )),
                    }
                }
            }
        }
        last_named = name.clone();
        let nm = name.clone().unwrap_or_default();
        if word_at(&data, s + 2, "CHANNEL") {
            let mut k = s + 3;
            let mut cap = 0u32;
            if word_at(&data, k, "CAPACITY") {
                k += 1;
                if word_at(&data, k, "IS") {
                    k += 1;
                }
                cap = data
                    .get(k)
                    .and_then(|t| t.text.parse().ok())
                    .unwrap_or_else(|| {
                        out.diagnostics.push(Diagnostic::error(
                            data[s].pos,
                            "CAPACITY needs a whole number",
                        ));
                        0
                    });
                k += 1;
            }
            if word_at(&data, k, "OF") {
                k += 1;
            }
            let elem = render(&data[k..e]);
            if elem.trim().is_empty() {
                out.diagnostics.push(Diagnostic::error(
                    data[s].pos,
                    format!("CHANNEL {} needs an element description, like PIC 9(4)", nm),
                ));
            }
            if lvl != 1 && lvl != 77 {
                out.diagnostics.push(Diagnostic::error(
                    data[s].pos,
                    "a CHANNEL is a level 01 or 77 entry",
                ));
            }
            channels.insert(
                nm.clone(),
                Channel {
                    name: nm.clone(),
                    cap,
                    elem,
                    pos: data[s].pos,
                },
            );
            chan_order.push(nm);
            replace.insert(s, vec![]);
            continue;
        }
        if word_at(&data, s + 2, "WAIT-GROUP") {
            waitgroups.insert(nm.clone());
            replace.insert(
                s,
                gen(
                    &format!("{:02} {} PIC S9(9) COMP-5 VALUE 0.", lvl, nm),
                    data[s].pos,
                ),
            );
            continue;
        }
        if let Some(k) = (s..e).find(|&k| w(&data[k], "UNION")) {
            let mut m = k + 1;
            if word_at(&data, m, "TAGGED") {
                m += 1;
            }
            if word_at(&data, m, "BY") {
                m += 1;
            }
            let tag = data
                .get(m)
                .filter(|t| t.kind == TokKind::Word)
                .map(|t| t.up.clone());
            match tag {
                Some(tag) if m < e => {
                    for q in k..=m {
                        drop.insert(q);
                    }
                    unions.insert(
                        nm.clone(),
                        Union {
                            name: nm.clone(),
                            tag,
                            variants: vec![],
                            pos: data[s].pos,
                        },
                    );
                    union_order.push(nm.clone());
                    union_open = Some((nm, lvl, None));
                }
                _ => out.diagnostics.push(Diagnostic::error(
                    data[s].pos,
                    "UNION needs TAGGED BY <data name>",
                )),
            }
        }
    }
    let mut data_out: Vec<Token> = vec![];
    {
        let starts: HashMap<usize, usize> = ents.iter().cloned().collect();
        let mut k = 0;
        while k < data.len() {
            if let Some(rep) = replace.get(&k) {
                data_out.extend(rep.iter().cloned());
                k = starts[&k] + 1;
                continue;
            }
            if !drop.contains(&k) {
                data_out.push(data[k].clone());
            }
            k += 1;
        }
    }
    // tag 88s for each union
    for u in union_order.iter().map(|n| &unions[n]) {
        if u.variants.is_empty() {
            out.diagnostics.push(Diagnostic::error(
                u.pos,
                format!("UNION {} has no variants", u.name),
            ));
        }
        let ents2 = entries(&data_out);
        let tag_entry = ents2
            .iter()
            .find(|&&(s, _)| entry_name(&data_out, s).as_deref() == Some(u.tag.as_str()));
        match tag_entry {
            Some(&(_, e)) => {
                let mut ins = vec![];
                for (v, lit) in &u.variants {
                    ins.extend(gen(
                        &format!("88 CPP-V-{}-{} VALUE {}.", u.name, v, lit),
                        u.pos,
                    ));
                    conds.entry(u.tag.clone()).or_default();
                }
                data_out.splice(e + 1..e + 1, ins);
            }
            None => out.diagnostics.push(Diagnostic::error(
                u.pos,
                format!(
                    "UNION {}: TAGGED BY {} is not a data item here",
                    u.name, u.tag
                ),
            )),
        }
    }

    let routine_names: HashSet<String> = rsrc.iter().map(|r| r.name.clone()).collect();
    let mut ctx = Ctx {
        channels: &channels,
        routines: &routine_names,
        unions: &unions,
        conds: &conds,
        waitgroups: &waitgroups,
        sites: 0,
        fcount: 0,
        diags: vec![],
        decls: vec![],
        blocking: false,
        fstrings: vec![],
    };
    let first_pos = toks.first().map(|t| t.pos).unwrap_or_default();
    let main_masked = mask(&main_body, &mut ctx);
    let mut global_decls = std::mem::take(&mut ctx.decls);
    global_decls.extend(gen(
        "01 CPP-SELF PIC 9(4) COMP-5 VALUE 1. 01 CPP-SELECT PIC 9(4) COMP-5.",
        first_pos,
    ));

    let mut routine_out: Vec<Routine> = vec![];
    let mut routine_toks: Vec<Token> = vec![];
    for r in &rsrc {
        let fbefore = ctx.fstrings.len();
        let body = mask(&r.body, &mut ctx);
        let mut locals = r.data.clone();
        locals.extend(std::mem::take(&mut ctx.decls));
        // local names, index names and paragraph names
        let mut names = HashSet::new();
        let mut indexes = HashSet::new();
        let mut records = vec![];
        for (s, e) in entries(&locals) {
            if let Some(n) = entry_name(&locals, s) {
                names.insert(n.clone());
                let l = is_level(&locals[s]).unwrap();
                if l == 1 || l == 77 {
                    records.push(n);
                }
                if l == 77 {
                    locals[s] = gen("01", locals[s].pos).remove(0);
                }
            }
            for k in s..e {
                if w(&locals[k], "INDEXED") {
                    let mut m = k + 1;
                    if word_at(&locals, m, "BY") {
                        m += 1;
                    }
                    while m < e && locals[m].kind == TokKind::Word {
                        indexes.insert(locals[m].up.clone());
                        m += 1;
                    }
                }
            }
        }
        let mut paras = HashSet::new();
        for k in 0..body.len() {
            let start = k == 0 || body[k - 1].kind == TokKind::Period;
            if start
                && body[k].kind == TokKind::Word
                && period_at(&body, k + 1)
                && !is_verb(&body[k])
            {
                paras.insert(body[k].up.clone());
            }
            if start && body[k].kind == TokKind::Word && word_at(&body, k + 1, "SECTION") {
                ctx.err(body[k].pos, "a ROUTINE has paragraphs, not sections");
            }
        }
        for u in &r.using {
            if !names.contains(u) {
                ctx.err(
                    r.pos,
                    format!(
                        "ROUTINE {}: parameter {} must be declared in its LOCAL-STORAGE",
                        r.name, u
                    ),
                );
            }
        }
        let rn = Renamer {
            routine: &r.name,
            names: &names,
            indexes: &indexes,
            paras: &paras,
        };
        let locals = rn.apply(&locals, false);
        let body = rn.apply(&body, true);
        for f in &mut ctx.fstrings[fbefore..] {
            for p in &mut f.parts {
                if let FPart::Hole { toks, .. } = p {
                    *toks = rn.apply(toks, true);
                }
            }
        }
        global_decls.extend(locals);
        routine_toks.extend(gen(&format!("CPP-R-{} SECTION.", r.name), r.pos));
        routine_toks.extend(body);
        routine_out.push(Routine {
            name: r.name.clone(),
            params: r.using.iter().map(|u| rn.name(u)).collect(),
            records: records.iter().map(|n| rn.name(n)).collect(),
            pos: r.pos,
        });
    }

    // ---- assemble
    let ws_insert = ws_insert_point(&data_out);
    let mut tokens = vec![];
    match ws_insert {
        Insert::At(k) => {
            tokens.extend(data_out[..k].iter().cloned());
            tokens.extend(global_decls);
            tokens.extend(data_out[k..].iter().cloned());
        }
        Insert::WithHeader(k) => {
            tokens.extend(data_out[..k].iter().cloned());
            tokens.extend(gen("WORKING-STORAGE SECTION.", first_pos));
            tokens.extend(global_decls);
            tokens.extend(data_out[k..].iter().cloned());
        }
        Insert::WithDivision => {
            tokens.extend(data_out.iter().cloned());
            tokens.extend(gen("DATA DIVISION. WORKING-STORAGE SECTION.", first_pos));
            tokens.extend(global_decls);
        }
    }
    tokens.extend(toks[pd..=hdr_end].iter().cloned());
    tokens.extend(main_masked);
    tokens.extend(routine_toks);
    tokens.extend(tail);

    out.concurrent = ctx.blocking || !rsrc.is_empty() || !channels.is_empty();
    out.diagnostics.extend(ctx.diags);
    out.fstrings = ctx.fstrings;
    out.tokens = tokens;
    out.channels = chan_order.iter().map(|n| channels[n].clone()).collect();
    out.unions = union_order.iter().map(|n| unions[n].clone()).collect();
    out.routines = routine_out;
    out
}

enum Insert {
    At(usize),
    WithHeader(usize),
    WithDivision,
}

fn ws_insert_point(d: &[Token]) -> Insert {
    let header = |k: usize, name: &str| w(&d[k], name) && word_at(d, k + 1, "SECTION");
    let later = [
        "LOCAL-STORAGE",
        "LINKAGE",
        "SCREEN",
        "REPORT",
        "COMMUNICATION",
    ];
    let has_data = (0..d.len()).any(|k| w(&d[k], "DATA") && word_at(d, k + 1, "DIVISION"));
    if !has_data {
        return Insert::WithDivision;
    }
    let next_later = (0..d.len()).find(|&k| later.iter().any(|n| header(k, n)));
    if (0..d.len()).any(|k| header(k, "WORKING-STORAGE")) {
        Insert::At(next_later.unwrap_or(d.len()))
    } else {
        Insert::WithHeader(next_later.unwrap_or(d.len()))
    }
}

struct Renamer<'a> {
    routine: &'a str,
    names: &'a HashSet<String>,
    indexes: &'a HashSet<String>,
    paras: &'a HashSet<String>,
}

impl<'a> Renamer<'a> {
    fn name(&self, n: &str) -> String {
        let s = format!("{}--{}", self.routine, n);
        if s.len() <= 60 {
            s
        } else {
            let h = n
                .bytes()
                .fold(0u32, |a, b| a.wrapping_mul(31).wrapping_add(b as u32))
                % 100000;
            format!(
                "{}--{}{}",
                &self.routine[..self.routine.len().min(20)],
                &n[..n.len().min(30)],
                h
            )
        }
    }

    fn word(&self, t: &Token, up: String) -> Token {
        let mut x = t.clone();
        x.text = up.clone();
        x.up = up;
        x
    }

    /// Rename locals, index names and paragraphs; with `subscript`, data
    /// references to locals also get `CPP-SELF` as their first subscript.
    fn apply(&self, t: &[Token], subscript: bool) -> Vec<Token> {
        let mut out: Vec<Token> = vec![];
        let mut i = 0;
        while i < t.len() {
            let x = &t[i];
            if x.kind != TokKind::Word {
                out.push(x.clone());
                i += 1;
                continue;
            }
            if self.indexes.contains(&x.up)
                || (self.paras.contains(&x.up) && !self.names.contains(&x.up))
            {
                out.push(self.word(x, self.name(&x.up)));
                i += 1;
                continue;
            }
            if !self.names.contains(&x.up) {
                out.push(x.clone());
                i += 1;
                continue;
            }
            let qualifier = i > 0 && (w(&t[i - 1], "OF") || w(&t[i - 1], "IN"));
            out.push(self.word(x, self.name(&x.up)));
            i += 1;
            if !subscript || qualifier {
                continue;
            }
            // qualifiers
            while i + 1 < t.len()
                && (w(&t[i], "OF") || w(&t[i], "IN"))
                && t[i + 1].kind == TokKind::Word
            {
                out.push(t[i].clone());
                let q = &t[i + 1];
                out.push(if self.names.contains(&q.up) {
                    self.word(q, self.name(&q.up))
                } else {
                    q.clone()
                });
                i += 2;
            }
            let pos = x.pos;
            let refmod = i < t.len() && t[i].kind == TokKind::LParen && {
                let e = close_paren(t, i);
                let mut d = 0;
                (i..e).any(|k| {
                    match t[k].kind {
                        TokKind::LParen => d += 1,
                        TokKind::RParen => d -= 1,
                        TokKind::Colon if d == 1 => return true,
                        _ => {}
                    }
                    false
                })
            };
            if i < t.len() && t[i].kind == TokKind::LParen && !refmod {
                out.push(t[i].clone());
                out.extend(gen("CPP-SELF", pos));
                i += 1;
            } else {
                out.extend(gen("(CPP-SELF)", pos));
            }
        }
        out
    }
}

/// Parse an f-string's content into literal pieces and holes.
fn fstring_parts(s: &str, pos: Pos) -> Result<Vec<FPart>, String> {
    let mut parts = vec![];
    let mut lit = String::new();
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        let c = cs[i];
        if c == '{' && cs.get(i + 1) == Some(&'{') {
            lit.push('{');
            i += 2;
        } else if c == '}' && cs.get(i + 1) == Some(&'}') {
            lit.push('}');
            i += 2;
        } else if c == '{' {
            let j = (i + 1..cs.len())
                .find(|&k| cs[k] == '}')
                .ok_or("unclosed { in f-string")?;
            let inner: String = cs[i + 1..j].iter().collect();
            let (text, fmt) = match inner.split_once(':') {
                // a colon inside parentheses is reference modification, not a format
                Some((a, b)) if a.matches('(').count() == a.matches(')').count() => {
                    (a.trim().to_string(), Some(b.trim().to_string()))
                }
                _ => (inner.trim().to_string(), None),
            };
            if text.is_empty() {
                return Err("empty {} in f-string".into());
            }
            if !lit.is_empty() {
                parts.push(FPart::Lit(std::mem::take(&mut lit)));
            }
            let toks = gen(&text.to_uppercase(), pos);
            parts.push(FPart::Hole { toks, text, fmt });
            i = j + 1;
        } else if c == '}' {
            return Err("unmatched } in f-string (write }} for a brace)".into());
        } else {
            lit.push(c);
            i += 1;
        }
    }
    if !lit.is_empty() {
        parts.push(FPart::Lit(lit));
    }
    Ok(parts)
}

enum Open {
    Other,
    Select {
        out_pos: usize,
        cases: usize,
        pos: Pos,
    },
    Match {
        name: String,
        union: Option<String>,
        covered: Vec<String>,
        other: bool,
        pos: Pos,
    },
}

fn mark(kind: &str, pos: Pos) -> Vec<Token> {
    gen(&format!("CALL \"{}{}\"", MARK_PREFIX, kind), pos)
}

/// Mask COBOL++ statements in procedure tokens.
fn mask(t: &[Token], ctx: &mut Ctx) -> Vec<Token> {
    // f-strings first, so values copied below carry the marker
    let mut t2: Vec<Token> = vec![];
    let mut i = 0;
    while i < t.len() {
        if t[i].is_word("F")
            && i + 1 < t.len()
            && t[i + 1].kind == TokKind::Literal
            && !t[i + 1].ws
            && t[i + 1].up.is_empty()
        {
            let pos = t[i].pos;
            match fstring_parts(&t[i + 1].value, pos) {
                Ok(parts) => {
                    ctx.fcount += 1;
                    let n = ctx.fcount;
                    ctx.fstrings.push(FString { n, parts, pos });
                    t2.extend(gen(&format!("\"@CPPF{}@\"", n), pos));
                }
                Err(e) => ctx.err(pos, e),
            }
            i += 2;
            continue;
        }
        t2.push(t[i].clone());
        i += 1;
    }
    let t = &t2[..];

    let mut out: Vec<Token> = vec![];
    let mut stack: Vec<Open> = vec![];
    let mut i = 0;
    while i < t.len() {
        let x = &t[i];
        let pos = x.pos;
        if x.kind == TokKind::Period {
            for o in &stack {
                match o {
                    Open::Select { pos, .. } => {
                        ctx.err(*pos, "SELECT needs END-SELECT before the period")
                    }
                    Open::Match { pos, .. } => {
                        ctx.err(*pos, "MATCH needs END-MATCH before the period")
                    }
                    Open::Other => {}
                }
            }
            stack.clear();
            out.push(x.clone());
            i += 1;
            continue;
        }
        if x.kind != TokKind::Word {
            out.push(x.clone());
            i += 1;
            continue;
        }
        match x.up.as_str() {
            "EVALUATE" | "SEARCH" => {
                stack.push(Open::Other);
                out.push(x.clone());
                i += 1;
            }
            "END-EVALUATE" | "END-SEARCH" => {
                stack.pop();
                out.push(x.clone());
                i += 1;
            }
            "SELECT" => {
                ctx.blocking = true;
                stack.push(Open::Select {
                    out_pos: out.len(),
                    cases: 0,
                    pos,
                });
                out.extend(gen("EVALUATE CPP-SELECT", pos));
                i += 1;
            }
            "END-SELECT" => {
                match stack.pop() {
                    Some(Open::Select { cases, pos: p, .. }) => {
                        if cases == 0 {
                            ctx.err(p, "SELECT has no WHEN RECEIVE or WHEN SEND");
                        }
                    }
                    _ => ctx.err(pos, "END-SELECT without SELECT"),
                }
                out.extend(gen("END-EVALUATE", pos));
                i += 1;
            }
            "MATCH" => {
                let name = t
                    .get(i + 1)
                    .filter(|y| y.kind == TokKind::Word)
                    .map(|y| y.up.clone());
                match name {
                    Some(n) => {
                        let union = ctx.unions.get(&n).map(|u| u.name.clone());
                        if union.is_none() && !ctx.conds.contains_key(&n) {
                            ctx.err(
                                pos,
                                format!("MATCH {}: not a UNION and has no level-88 conditions", n),
                            );
                        }
                        stack.push(Open::Match {
                            name: n,
                            union,
                            covered: vec![],
                            other: false,
                            pos,
                        });
                        out.extend(gen("EVALUATE TRUE", pos));
                        i = ident_end(t, i + 1);
                    }
                    None => {
                        ctx.err(pos, "MATCH needs a data name");
                        i += 1;
                    }
                }
            }
            "END-MATCH" => {
                match stack.pop() {
                    Some(Open::Match {
                        name,
                        union,
                        covered,
                        other,
                        pos: p,
                    }) => {
                        let all: Vec<String> = match &union {
                            Some(u) => ctx.unions[u].variants.iter().map(|v| v.0.clone()).collect(),
                            None => ctx.conds.get(&name).cloned().unwrap_or_default(),
                        };
                        let missing: Vec<&String> =
                            all.iter().filter(|v| !covered.contains(v)).collect();
                        if !other && !missing.is_empty() {
                            ctx.err(
                                p,
                                format!(
                                    "MATCH {} is not exhaustive: no WHEN for {} (add them, or WHEN OTHER)",
                                    name,
                                    missing.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
                                ),
                            );
                        }
                        if !other {
                            let shown = match &union {
                                Some(u) => ctx.unions[u].tag.clone(),
                                None => name.clone(),
                            };
                            out.extend(gen(
                                &format!(
                                    "WHEN OTHER DISPLAY \"panic: MATCH {}: no case for \" {} UPON SYSERR MOVE 2 TO RETURN-CODE STOP RUN",
                                    name, shown
                                ),
                                p,
                            ));
                        }
                    }
                    _ => ctx.err(pos, "END-MATCH without MATCH"),
                }
                out.extend(gen("END-EVALUATE", pos));
                i += 1;
            }
            "WHEN" if matches!(stack.last(), Some(Open::Select { .. })) => {
                let Some(Open::Select { out_pos, cases, .. }) = stack.last_mut() else {
                    unreachable!()
                };
                if word_at(t, i + 1, "OTHER") {
                    out.extend(t[i..i + 2].iter().cloned());
                    i += 2;
                } else if word_at(t, i + 1, "RECEIVE") {
                    *cases += 1;
                    let k = *cases;
                    let ch = t.get(i + 2).map(|y| y.up.clone()).unwrap_or_default();
                    if !ctx.channels.contains_key(&ch) {
                        ctx.err(pos, format!("WHEN RECEIVE {}: not a CHANNEL", ch));
                    }
                    out.extend(gen(&format!("WHEN {}", k), pos));
                    out.extend(mark(&format!("CASE-RECV:{}", ch), pos));
                    i += 3;
                    if word_at(t, i, "INTO") {
                        let e = ident_end(t, i + 1);
                        out.extend(gen("USING", pos));
                        out.extend(t[i + 1..e].iter().cloned());
                        i = e;
                    }
                } else if word_at(t, i + 1, "SEND") {
                    *cases += 1;
                    let k = *cases;
                    let op = *out_pos;
                    let (val, ch, e) = send_parts(t, i + 1);
                    match ctx.channels.get(&ch).cloned() {
                        Some(c) => {
                            let st = ctx.stage(&c, pos);
                            let pre = stage_move(&val, &st, pos);
                            let n = pre.len();
                            out.splice(op..op, pre);
                            if let Some(Open::Select { out_pos, .. }) = stack.last_mut() {
                                *out_pos += n;
                            }
                            out.extend(gen(&format!("WHEN {}", k), pos));
                            out.extend(mark(&format!("CASE-SEND:{}", ch), pos));
                            out.extend(gen(&format!("USING {}", st), pos));
                        }
                        None => ctx.err(pos, format!("WHEN SEND ... TO {}: not a CHANNEL", ch)),
                    }
                    i = e;
                } else {
                    ctx.err(
                        pos,
                        "a SELECT case is WHEN RECEIVE, WHEN SEND or WHEN OTHER",
                    );
                    out.push(x.clone());
                    i += 1;
                }
            }
            "WHEN" if matches!(stack.last(), Some(Open::Match { .. })) => {
                let Some(Open::Match {
                    name,
                    union,
                    covered,
                    other,
                    ..
                }) = stack.last_mut()
                else {
                    unreachable!()
                };
                let v = t.get(i + 1).map(|y| y.up.clone()).unwrap_or_default();
                if v == "OTHER" {
                    *other = true;
                    out.extend(t[i..i + 2].iter().cloned());
                } else {
                    let ok = match union {
                        Some(u) => ctx.unions[u.as_str()].variants.iter().any(|x| x.0 == v),
                        None => ctx
                            .conds
                            .get(name.as_str())
                            .map(|c| c.contains(&v))
                            .unwrap_or(false),
                    };
                    if !ok {
                        ctx.err(pos, format!("WHEN {}: not a case of {}", v, name));
                    } else if covered.contains(&v) {
                        ctx.err(pos, format!("WHEN {} appears twice in MATCH {}", v, name));
                    }
                    covered.push(v.clone());
                    match union {
                        Some(u) => out.extend(gen(&format!("WHEN CPP-V-{}-{}", u, v), pos)),
                        None => out.extend(t[i..i + 2].iter().cloned()),
                    }
                }
                i += 2;
            }
            "GO" if word_at(t, i + 1, "ROUTINE") => {
                let r = t.get(i + 2).map(|y| y.up.clone()).unwrap_or_default();
                if !ctx.routines.contains(&r) {
                    ctx.err(pos, format!("GO ROUTINE {}: there is no ROUTINE {}", r, r));
                }
                out.extend(mark(&format!("GO:{}", r), pos));
                i += 3;
            }
            "SEND" => {
                ctx.blocking = true;
                let (val, ch, e) = send_parts(t, i);
                match ctx.channels.get(&ch).cloned() {
                    Some(c) => {
                        let st = ctx.stage(&c, pos);
                        out.extend(stage_move(&val, &st, pos));
                        out.extend(mark(&format!("SEND:{}", ch), pos));
                        out.extend(gen(&format!("USING {}", st), pos));
                    }
                    None => ctx.err(pos, format!("SEND ... TO {}: not a CHANNEL", ch)),
                }
                i = e;
            }
            "RECEIVE" => {
                ctx.blocking = true;
                let ch = t.get(i + 1).map(|y| y.up.clone()).unwrap_or_default();
                if !ctx.channels.contains_key(&ch) {
                    ctx.err(pos, format!("RECEIVE {}: not a CHANNEL", ch));
                }
                out.extend(mark(&format!("RECV:{}", ch), pos));
                i += 2;
                if word_at(t, i, "INTO") {
                    let e = ident_end(t, i + 1);
                    out.extend(gen("USING", pos));
                    out.extend(t[i + 1..e].iter().cloned());
                    i = e;
                }
            }
            "CLOSED" if out.last().map(|y| y.is_word("ON")).unwrap_or(false) => {
                out.extend(gen("EXCEPTION", pos));
                i += 1;
            }
            "END-RECEIVE" => {
                out.extend(gen("END-CALL", pos));
                i += 1;
            }
            "CLOSE"
                if t.get(i + 1)
                    .map(|y| ctx.channels.contains_key(&y.up))
                    .unwrap_or(false) =>
            {
                out.extend(mark(&format!("CLOSE:{}", t[i + 1].up), pos));
                i += 2;
            }
            "YIELD" => {
                ctx.blocking = true;
                out.extend(mark("YIELD", pos));
                i += 1;
            }
            "WAIT" => {
                ctx.blocking = true;
                if word_at(t, i + 1, "UNTIL") {
                    let mut e = i + 2;
                    while e < t.len() && t[e].kind != TokKind::Period && !is_verb(&t[e]) {
                        e += 1;
                    }
                    out.extend(gen("PERFORM UNTIL", pos));
                    out.extend(t[i + 2..e].iter().cloned());
                    out.extend(mark("WAIT", pos));
                    out.extend(gen("END-PERFORM", pos));
                    i = e;
                } else if t
                    .get(i + 1)
                    .map(|y| ctx.waitgroups.contains(&y.up))
                    .unwrap_or(false)
                {
                    out.extend(gen(&format!("PERFORM UNTIL {} = 0", t[i + 1].up), pos));
                    out.extend(mark("WAIT", pos));
                    out.extend(gen("END-PERFORM", pos));
                    i += 2;
                } else {
                    ctx.err(pos, "WAIT needs UNTIL <condition> or a WAIT-GROUP");
                    i += 1;
                }
            }
            "SET"
                if t.get(i + 1)
                    .map(|y| ctx.unions.contains_key(&y.up))
                    .unwrap_or(false)
                    && word_at(t, i + 2, "TO") =>
            {
                let u = t[i + 1].up.clone();
                let v = t.get(i + 3).map(|y| y.up.clone()).unwrap_or_default();
                if !ctx.unions[&u].variants.iter().any(|x| x.0 == v) {
                    ctx.err(
                        pos,
                        format!("SET {} TO {}: {} is not a variant of {}", u, v, v, u),
                    );
                }
                out.extend(gen(
                    &format!("SET CPP-V-{}-{} TO TRUE INITIALIZE {}", u, v, v),
                    pos,
                ));
                i += 4;
            }
            _ => {
                out.push(x.clone());
                i += 1;
            }
        }
    }
    out
}

/// `SEND value TO channel`: (value tokens, channel, end index).
fn send_parts(t: &[Token], i: usize) -> (Vec<Token>, String, usize) {
    let mut d = 0i32;
    let mut j = i + 1;
    while j < t.len() {
        match t[j].kind {
            TokKind::LParen => d += 1,
            TokKind::RParen => d -= 1,
            TokKind::Period => break,
            _ => {}
        }
        if d == 0
            && w(&t[j], "TO")
            && t.get(j + 1)
                .map(|y| y.kind == TokKind::Word)
                .unwrap_or(false)
        {
            return (t[i + 1..j].to_vec(), t[j + 1].up.clone(), j + 2);
        }
        j += 1;
    }
    (t[i + 1..j].to_vec(), String::new(), j)
}

fn stage_move(val: &[Token], stage: &str, pos: Pos) -> Vec<Token> {
    let arith = val.iter().any(|t| t.kind == TokKind::Op);
    let mut v = vec![];
    if arith {
        v.extend(gen(&format!("COMPUTE {} =", stage), pos));
        v.extend(val.iter().cloned());
    } else {
        v.extend(gen("MOVE", pos));
        v.extend(val.iter().cloned());
        v.extend(gen(&format!("TO {}", stage), pos));
    }
    v
}
