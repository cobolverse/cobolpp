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
//! | `PERFORM R USING a RETURNING b`       | `MOVE a TO R--P  PERFORM R  MOVE R--Q TO b`; R is a paragraph |
//! | `READ F OR RAISE`, `READ F ON ERROR ... END-ERROR` | `READ F  CALL "CPP:TRY"  IF ERROR-RAISED ... END-IF`; lowering fills in the condition |
//! | `SEND v TO C`                         | `MOVE v TO stage` + `CALL "CPP:SEND:C" USING stage` |
//! | `RECEIVE C INTO x ON CLOSED ...`      | `CALL "CPP:RECV:C" USING x ON EXCEPTION ...`     |
//! | `CLOSE C`                             | `CALL "CPP:CLOSE:C"`                             |
//! | `YIELD`                               | `CALL "CPP:YIELD"`                               |
//! | `WAIT UNTIL cond` / `WAIT W`          | `PERFORM UNTIL cond CALL "CPP:WAIT" END-PERFORM` |
//! | `SELECT WHEN RECEIVE ... END-SELECT`  | `EVALUATE CPP-SELECT WHEN 1 CALL "CPP:CASE-RECV:C" ...` |
//! | `SELECT FAIR WHEN ...`                | the same, after `WHEN 0 CALL "CPP:FAIR:n"`       |
//! | `05 U UNION TAGGED BY T` + `WHEN "x"` | plain group; `88 CPP-V-U-V VALUE "x"` under T    |
//! | `MATCH X WHEN v ... END-MATCH`        | `EVALUATE TRUE WHEN <88> ...`, checked exhaustive |
//! | `SET U TO V` (U a union)              | `SET CPP-V-U-V TO TRUE INITIALIZE V`             |
//! | `F"x = {X}"`                          | the literal `"@CPPF1@"`; lowering builds the text |
//! | `DEFER stmt`, `DEFER ... END-DEFER`   | `MOVE 1 TO CPP-DEFER-n`; paragraph `CPP-DEFERS` runs the set ones, last first, on each way out |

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
    pub interfaces: Vec<Interface>,
    /// `PROGRAM-ID. X IMPLEMENTS I`: (interface, where).
    pub implements: Vec<(String, Pos)>,
    /// `PROGRAM-ID. X IS STRICT`: nothing goes wrong quietly.
    pub strict: bool,
    /// `REQUIRES`, `ENSURES`, `INVARIANT`, `DECREASES`, `ASSERT`: (which, where, as written), in marker order.
    pub claims: Vec<(String, Pos, String)>,
    /// Names of the MATCHes without WHEN OTHER, in marker order.
    pub nocase: Vec<String>,
    /// ROUTINEs that are PERFORMed: paragraphs that keep their own data in items called `NAME--ITEM`.
    pub performed: Vec<String>,
    /// RAISE, OR RAISE or ON ERROR is used.
    pub errors: bool,
    /// How many `SELECT FAIR`s there are: each task keeps, for each one, the case it took last.
    pub fair: usize,
    /// `CALL p AS I`: (position of the CALL, interface).
    pub iface_calls: Vec<(Pos, String)>,
}

#[derive(Debug, Clone)]
pub struct Interface {
    pub name: String,
    /// Its 01 records, in order: the parameters.
    pub records: Vec<String>,
    pub pos: Pos,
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
    "RAISE",
    "NOT",
    "ALLOCATE",
    "FREE",
    "ENTRY",
    "EXEC",
    "DEFER",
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

/// These words, one after the other, from `i` on.
fn w_at(t: &[Token], i: usize, words: &[&str]) -> bool {
    words.iter().enumerate().all(|(k, x)| word_at(t, i + k, x))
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
    module: bool,
    exports: Vec<String>,
    name: String,
    pos: Pos,
    data: Vec<Token>,
    using: Vec<String>,
    returning: Vec<String>,
    body: Vec<Token>,
}

/// A PERFORMed ROUTINE, for those who perform it: its parameters and results, renamed.
struct Callee {
    /// It raises errors, so whoever performs it has to say what happens then.
    fails: bool,
    takes: Vec<String>,
    gives: Vec<String>,
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Program,
    Performed,
    Started,
}

struct Ctx<'a> {
    channels: &'a HashMap<String, Channel>,
    routines: &'a HashSet<String>,
    performed: &'a HashMap<String, Callee>,
    unions: &'a HashMap<String, Union>,
    conds: &'a HashMap<String, Vec<String>>,
    waitgroups: &'a HashSet<String>,
    interfaces: &'a HashSet<String>,
    iface_calls: Vec<(Pos, String)>,
    sites: usize,
    fcount: usize,
    diags: Vec<Diagnostic>,
    /// Declarations the masked code needs: global, or this routine's locals.
    decls: Vec<Token>,
    blocking: bool,
    fstrings: Vec<FString>,
    claims: Vec<(String, Pos, String)>,
    nocase: Vec<String>,
    /// Where RAISE goes from here.
    place: Place,
    /// The PERFORMed ROUTINE being masked has DEFERs: leaving it runs them first.
    defers: bool,
    errors: bool,
    fair: usize,
    /// Every declared data name: CHANGES can still be one.
    declared: &'a HashSet<String>,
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

/// Words that start a claim about the program.
const CLAIMS: &[&str] = &["REQUIRES", "ENSURES", "INVARIANT", "DECREASES", "ASSERT", "CHANGES"];

/// `PROGRAM-ID. X IS STRICT.`: takes STRICT out of the tokens.
fn take_strict(toks: &mut Vec<Token>) -> bool {
    let Some(p) = toks.iter().position(|t| w(t, "PROGRAM-ID")) else {
        return false;
    };
    let from = if period_at(toks, p + 1) { p + 2 } else { p + 1 };
    let mut k = from + 1;
    while k < toks.len() && toks[k].kind != TokKind::Period {
        if w(&toks[k], "STRICT") {
            toks.remove(k);
            if k > from + 1
                && w(&toks[k - 1], "IS")
                && (period_at(toks, k) || word_at(toks, k, "IMPLEMENTS"))
            {
                toks.remove(k - 1);
            }
            return true;
        }
        k += 1;
    }
    false
}

pub fn run(toks: Vec<Token>) -> Desugared {
    let mut out = Desugared::default();
    let (mut toks, tpl_procs) = templates(toks, &mut out.diagnostics);
    out.strict = take_strict(&mut toks);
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
        let kw = if w(&toks[i], "ROUTINE") {
            "ROUTINE"
        } else if w(&toks[i], "MODULE") {
            "MODULE"
        } else {
            ""
        };
        let hdr = if kw.is_empty() || i + 2 >= prog_end || toks[i + 1].kind != TokKind::Word {
            None
        } else if period_at(&toks, i + 2) {
            Some((i + 2, vec![]))
        } else if kw == "MODULE" && word_at(&toks, i + 2, "EXPORTS") {
            let e = (i + 3..prog_end)
                .find(|&k| toks[k].kind == TokKind::Period)
                .unwrap_or(prog_end - 1);
            let ex = toks[i + 3..e]
                .iter()
                .filter(|t| t.kind == TokKind::Word)
                .map(|t| t.up.clone())
                .collect();
            Some((e, ex))
        } else {
            None
        };
        if let (true, Some((hp, exports))) = (sentence_start, hdr) {
            let name = toks[i + 1].up.clone();
            let pos = toks[i].pos;
            let mut j = hp + 1;
            while j + 1 < prog_end && !(w(&toks[j], "END") && w(&toks[j + 1], kw)) {
                j += 1;
            }
            if j + 1 >= prog_end {
                out.diagnostics.push(Diagnostic::error(
                    pos,
                    format!("{} {} has no END {}", kw, name, kw),
                ));
                break;
            }
            let inner = &toks[hp + 1..j];
            let mut end = j + 2;
            if end < prog_end && toks[end].kind == TokKind::Word && toks[end].up == name {
                end += 1;
            } else if end < prog_end && toks[end].kind == TokKind::Word {
                out.diagnostics.push(Diagnostic::error(
                    toks[end].pos,
                    format!("END {} {} closes {} {}", kw, toks[end].up, kw, name),
                ));
                end += 1;
            }
            if period_at(&toks, end) {
                end += 1;
            }
            // split: [DATA DIVISION.] [xxx-STORAGE SECTION.] entries PROCEDURE DIVISION [USING ...]. body
            let pdi = (0..inner.len().saturating_sub(1))
                .find(|&k| w(&inner[k], "PROCEDURE") && w(&inner[k + 1], "DIVISION"));
            let (data, mut using, body) = match pdi {
                Some(k) => {
                    let hend = (k..inner.len())
                        .find(|&m| inner[m].kind == TokKind::Period)
                        .unwrap_or(inner.len() - 1);
                    let mut using = vec![];
                    let mut m = k + 2;
                    if word_at(inner, m, "USING") || word_at(inner, m, "RETURNING") {
                        while m < hend {
                            let t = &inner[m];
                            if t.kind == TokKind::Word
                                && !matches!(
                                    t.up.as_str(),
                                    "USING" | "BY" | "VALUE" | "REFERENCE" | "CONTENT"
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
                                    format!(
                                        "a {} has only {}, not {}",
                                        kw,
                                        if kw == "MODULE" {
                                            "WORKING-STORAGE"
                                        } else {
                                            "LOCAL-STORAGE"
                                        },
                                        d[q].up
                                    ),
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
            let returning = match using.iter().position(|u| u == "RETURNING") {
                Some(k) => using.split_off(k).split_off(1),
                None => vec![],
            };
            rsrc.push(RoutineSrc {
                module: kw == "MODULE",
                exports,
                name,
                pos,
                data,
                using,
                returning,
                body,
            });
            i = end;
            continue;
        }
        main_body.push(toks[i].clone());
        i += 1;
    }
    let tail: Vec<Token> = toks[prog_end..].to_vec();

    // ---- modules: X IN MODULE becomes MODULE--X everywhere
    let (msrc, rsrc): (Vec<RoutineSrc>, Vec<RoutineSrc>) = rsrc.into_iter().partition(|r| r.module);
    // CLOSE of a CHANNEL is no file's: a DEFER of it can't fail
    let chan_names: HashSet<String> = (2..pd)
        .filter(|&k| w(&toks[k], "CHANNEL") && is_level(&toks[k - 2]).is_some() && toks[k - 1].kind == TokKind::Word)
        .map(|k| toks[k - 1].up.clone())
        .collect();
    let (started, performed) = performed(&main_body, &rsrc, &msrc, &tpl_procs, &chan_names, &mut out.diagnostics);
    let mods: HashMap<String, ModInfo> =
        msrc.iter().map(|m| (m.name.clone(), mod_info(m))).collect();
    let mut qd = vec![];
    let main_body = qualify(&main_body, &mods, None, &mut qd);
    let rsrc: Vec<RoutineSrc> = rsrc
        .into_iter()
        .map(|mut r| {
            r.body = qualify(&r.body, &mods, None, &mut qd);
            r.data = qualify(&r.data, &mods, None, &mut qd);
            r
        })
        .collect();
    let msrc: Vec<RoutineSrc> = msrc
        .into_iter()
        .map(|mut m| {
            let inside = Some(m.name.as_str());
            m.body = qualify(&m.body, &mods, inside, &mut qd);
            m.data = qualify(&m.data, &mods, inside, &mut qd);
            m
        })
        .collect();
    for m in &msrc {
        if !m.using.is_empty() {
            qd.push(Diagnostic::error(
                m.pos,
                format!(
                    "MODULE {}: a module's PROCEDURE DIVISION takes no USING",
                    m.name
                ),
            ));
        }
        let mi = &mods[&m.name];
        for e in &m.exports {
            if !mi.names.contains(e) && !mi.paras.contains(e) {
                qd.push(Diagnostic::error(
                    m.pos,
                    format!("MODULE {} EXPORTS {}, which it does not declare", m.name, e),
                ));
            }
        }
    }
    out.diagnostics.extend(qd);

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
    // INTERFACE name. 01 records... END INTERFACE.  and  PROGRAM-ID. X IMPLEMENTS I, J.
    let mut interfaces: Vec<Interface> = vec![];
    {
        let mut open: Option<usize> = None;
        let mut k = 0;
        while k < data.len() {
            let after_period = k == 0 || data[k - 1].kind == TokKind::Period;
            if after_period
                && w(&data[k], "INTERFACE")
                && data
                    .get(k + 1)
                    .map(|t| t.kind == TokKind::Word)
                    .unwrap_or(false)
                && period_at(&data, k + 2)
            {
                if open.is_some() {
                    out.diagnostics.push(Diagnostic::error(
                        data[k].pos,
                        "INTERFACE inside an INTERFACE",
                    ));
                }
                interfaces.push(Interface {
                    name: data[k + 1].up.clone(),
                    records: vec![],
                    pos: data[k].pos,
                });
                open = Some(interfaces.len() - 1);
                drop.extend([k, k + 1, k + 2]);
                k += 3;
                continue;
            }
            if after_period && w(&data[k], "END") && word_at(&data, k + 1, "INTERFACE") {
                let e = (k..data.len())
                    .find(|&q| data[q].kind == TokKind::Period)
                    .unwrap_or(data.len() - 1);
                drop.extend(k..=e);
                if open.take().is_none() {
                    out.diagnostics.push(Diagnostic::error(
                        data[k].pos,
                        "END INTERFACE without INTERFACE",
                    ));
                }
                k = e + 1;
                continue;
            }
            if let Some(ix) = open {
                if after_period && matches!(is_level(&data[k]), Some(1) | Some(77)) {
                    if let Some(n) = entry_name(&data, k) {
                        interfaces[ix].records.push(n);
                    }
                }
            }
            if w(&data[k], "IMPLEMENTS") {
                let e = (k..data.len())
                    .find(|&q| data[q].kind == TokKind::Period)
                    .unwrap_or(data.len() - 1);
                for q in k + 1..e {
                    if data[q].kind == TokKind::Word {
                        out.implements.push((data[q].up.clone(), data[q].pos));
                    }
                }
                drop.extend(k..e);
                k = e;
                continue;
            }
            k += 1;
        }
        if open.is_some() {
            out.diagnostics.push(Diagnostic::error(
                interfaces[open.unwrap()].pos,
                "INTERFACE has no END INTERFACE",
            ));
        }
        for (n, p) in &out.implements {
            if !interfaces.iter().any(|i| &i.name == n) {
                out.diagnostics.push(Diagnostic::error(*p, format!("IMPLEMENTS {}: no INTERFACE {} here (COPY its copybook into the LINKAGE SECTION)", n, n)));
            }
        }
    }
    let iface_names: HashSet<String> = interfaces.iter().map(|i| i.name.clone()).collect();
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

    let mut declared: HashSet<String> = HashSet::new();
    for d in std::iter::once(&data).chain(rsrc.iter().chain(&msrc).map(|r| &r.data)) {
        declared.extend(entries(d).iter().filter_map(|&(s, _)| entry_name(d, s)));
    }
    let routine_names: HashSet<String> = rsrc.iter().map(|r| r.name.clone()).collect();
    let (fsrc, rsrc): (Vec<RoutineSrc>, Vec<RoutineSrc>) =
        rsrc.into_iter().partition(|r| performed.contains_key(&r.name) && !started.contains(&r.name));
    let mut ctx = Ctx {
        channels: &channels,
        routines: &routine_names,
        performed: &performed,
        unions: &unions,
        conds: &conds,
        waitgroups: &waitgroups,
        interfaces: &iface_names,
        iface_calls: vec![],
        sites: 0,
        fcount: 0,
        diags: vec![],
        decls: vec![],
        blocking: false,
        fstrings: vec![],
        claims: vec![],
        nocase: vec![],
        place: Place::Program,
        defers: false,
        errors: false,
        fair: 0,
        declared: &declared,
    };
    let first_pos = toks.first().map(|t| t.pos).unwrap_or_default();
    let main_body = match defers(&main_body, Place::Program, &chan_names, &declared, &mut ctx.diags) {
        Some(dd) => {
            ctx.decls.extend(dd.data);
            ctx.errors |= dd.close;
            dd.body
        }
        None => main_body,
    };
    let main_masked = mask(&main_body, &mut ctx);
    let tpl_procs = mask(&tpl_procs, &mut ctx);
    let mut qd = vec![];
    for f in &mut ctx.fstrings {
        holes_map(f, |t| qualify(t, &mods, None, &mut qd));
    }
    let mut global_decls = std::mem::take(&mut ctx.decls);
    global_decls.extend(gen(
        "01 CPP-SELF PIC 9(4) COMP-5 VALUE 1. 01 CPP-SELECT PIC 9(4) COMP-5.",
        first_pos,
    ));

    let mut routine_out: Vec<Routine> = vec![];
    let mut routine_toks: Vec<Token> = vec![];
    for r in &rsrc {
        ctx.place = Place::Started;
        let fbefore = ctx.fstrings.len();
        let mut locals = r.data.clone();
        let body = match defers(&r.body, Place::Started, &chan_names, &declared, &mut ctx.diags) {
            Some(dd) => {
                locals.extend(dd.data);
                ctx.errors |= dd.close;
                mask(&dd.body, &mut ctx)
            }
            None => mask(&r.body, &mut ctx),
        };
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
            holes_map(f, |t| rn.apply(&qualify(t, &mods, None, &mut qd), true));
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

    // ---- modules: static storage and paragraphs under MODULE--NAME
    ctx.place = Place::Program;
    let mut module_toks: Vec<Token> = vec![];
    for m in &msrc {
        let fbefore = ctx.fstrings.len();
        let body = mask(&m.body, &mut ctx);
        let mut data = m.data.clone();
        for (st, _) in entries(&data) {
            if is_level(&data[st]) == Some(77) {
                data[st] = gen("01", data[st].pos).remove(0);
            }
        }
        data.extend(std::mem::take(&mut ctx.decls));
        let mi = &mods[&m.name];
        let rn = Renamer {
            routine: &m.name,
            names: &mi.names,
            indexes: &mi.indexes,
            paras: &mi.paras,
        };
        global_decls.extend(rn.apply(&data, false));
        module_toks.extend(gen(&format!("CPP-M-{} SECTION.", m.name), m.pos));
        module_toks.extend(rn.apply(&body, false));
        for f in &mut ctx.fstrings[fbefore..] {
            holes_map(f, |t| {
                rn.apply(&qualify(t, &mods, Some(&m.name), &mut qd), false)
            });
        }
    }

    // ---- routines that are PERFORMed: a paragraph, and items under ROUTINE--NAME
    ctx.place = Place::Performed;
    for mut f in fsrc {
        out.performed.push(f.name.clone());
        ctx.defers = false;
        if let Some(dd) = defers(&f.body, Place::Performed, &chan_names, &declared, &mut ctx.diags) {
            ctx.defers = !dd.data.is_empty();
            ctx.errors |= dd.close;
            f.body = dd.body;
            f.data.extend(dd.data);
        }
        let mut body = own_body(&f, &mut ctx.diags);
        let mi = mod_info(&f);
        let at = after_claims(&body);
        body.splice(at..at, fresh(&f));
        let fbefore = ctx.fstrings.len();
        let blocking = std::mem::take(&mut ctx.blocking);
        let body = mask(&body, &mut ctx);
        if ctx.blocking {
            ctx.err(f.pos, format!("ROUTINE {} is PERFORMed, so it can't SEND, RECEIVE, SELECT, WAIT or YIELD", f.name));
        }
        ctx.blocking = blocking;
        let mut data = f.data.clone();
        for (st, _) in entries(&data) {
            if is_level(&data[st]) == Some(77) {
                data[st] = gen("01", data[st].pos).remove(0);
            }
        }
        // what masking declared (CPP-OLD-1, ...) is already in no one's way
        global_decls.extend(std::mem::take(&mut ctx.decls).into_iter().map(|t| {
            if mi.names.contains(&t.up) { Token { text: scoped(&f.name, &t.up), up: scoped(&f.name, &t.up), ..t } } else { t }
        }));
        let rn = Renamer { routine: &f.name, names: &mi.names, indexes: &mi.indexes, paras: &mi.paras };
        global_decls.extend(rn.apply(&data, false));
        module_toks.extend(gen(&format!("CPP-M-{} SECTION. {}.", f.name, f.name), f.pos));
        module_toks.extend(rn.apply(&body, false));
        for s in &mut ctx.fstrings[fbefore..] {
            holes_map(s, |t| rn.apply(&qualify(t, &mods, None, &mut qd), false));
        }
    }
    ctx.defers = false;
    ctx.diags.extend(qd);

    if ctx.errors {
        for n in ["ERROR-STATUS", "ERROR-TEXT", "ERROR-RAISED"] {
            if declared.contains(n) {
                ctx.err(first_pos, format!("{} is what RAISE and ON ERROR use; give your own item another name", n));
            }
        }
        global_decls.extend(gen(
            "01 CPP-FAILED PIC 9 VALUE 0. 88 ERROR-RAISED VALUE 1. 01 ERROR-STATUS PIC XX VALUE SPACES. 01 ERROR-TEXT PIC X(80) VALUE SPACES.",
            first_pos,
        ));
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
    let mut tokens = expand_like(tokens, &mut out.diagnostics);
    tokens.extend(toks[pd..=hdr_end].iter().cloned());
    tokens.extend(main_masked);
    if !module_toks.is_empty() || !tpl_procs.is_empty() {
        // falling off the end of the main program must not run module or template code
        tokens.extend(gen("CPP-GUARD. GOBACK.", first_pos));
        tokens.extend(tpl_procs);
        tokens.extend(module_toks);
    }
    tokens.extend(routine_toks);
    tokens.extend(tail);

    out.iface_calls = std::mem::take(&mut ctx.iface_calls);
    out.interfaces = interfaces;
    out.concurrent = ctx.blocking || !rsrc.is_empty() || !channels.is_empty();
    out.diagnostics.extend(ctx.diags);
    out.fstrings = ctx.fstrings;
    out.claims = ctx.claims;
    out.nocase = ctx.nocase;
    out.errors = ctx.errors;
    out.fair = ctx.fair;
    out.tokens = tokens;
    out.channels = chan_order.iter().map(|n| channels[n].clone()).collect();
    out.unions = union_order.iter().map(|n| unions[n].clone()).collect();
    out.routines = routine_out;
    out
}

impl Desugared {
    /// Is this item a PERFORMed ROUTINE's own, or about its errors?
    pub fn owned(&self, item: &str) -> bool {
        if self.errors && matches!(item, "ERROR-STATUS" | "ERROR-TEXT") {
            return true;
        }
        let own = |r: &str| item.strip_prefix(r).is_some_and(|x| x.starts_with("--"));
        // scoped() shortens the longest names
        self.performed.iter().any(|r| own(r) || own(&r[..r.len().min(20)]))
    }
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
    Error {
        pos: Pos,
    },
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
                    Open::Error { pos } => ctx.err(*pos, "ON ERROR needs END-ERROR before the period"),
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
                if word_at(t, i, "FAIR") {
                    // a WHEN that never matches carries the SELECT's number
                    ctx.fair += 1;
                    out.extend(gen("WHEN 0", pos));
                    out.extend(mark(&format!("FAIR:{}", ctx.fair), pos));
                    i += 1;
                }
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
                                    "WHEN OTHER CALL \"CPP:NOCASE:{}\" USING {}",
                                    ctx.nocase.len(),
                                    shown
                                ),
                                p,
                            ));
                            ctx.nocase.push(name.clone());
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
            "CALL" => {
                let j = if t
                    .get(i + 1)
                    .map(|y| y.kind == TokKind::Literal)
                    .unwrap_or(false)
                {
                    i + 2
                } else {
                    ident_end(t, i + 1)
                };
                out.extend(t[i..j.min(t.len())].iter().cloned());
                if word_at(t, j, "AS")
                    && t.get(j + 1)
                        .map(|y| ctx.interfaces.contains(&y.up))
                        .unwrap_or(false)
                {
                    ctx.iface_calls.push((pos, t[j + 1].up.clone()));
                    i = j + 2;
                } else {
                    i = j;
                }
            }
            "CHANGES" if !ctx.declared.contains("CHANGES") => {
                let mut e = i + 1;
                while e < t.len()
                    && t[e].kind != TokKind::Period
                    && !is_verb(&t[e])
                    && !CLAIMS.contains(&t[e].up.as_str())
                {
                    e += 1;
                }
                out.extend(gen("CALL \"CPP:CHANGES\"", pos));
                if !(e == i + 2 && word_at(t, i + 1, "NOTHING")) {
                    if e == i + 1 {
                        ctx.err(pos, "CHANGES needs data names, or NOTHING");
                    }
                    out.extend(gen("USING", pos));
                    out.extend(t[i + 1..e].iter().cloned());
                }
                i = e;
            }
            c if CLAIMS.contains(&c) && !ctx.declared.contains(c) => {
                let mut e = i + 1;
                while e < t.len()
                    && t[e].kind != TokKind::Period
                    && !CLAIMS.contains(&t[e].up.as_str())
                    && (!is_verb(&t[e])
                        || (w(&t[e], "NOT")
                            && !["AT", "ON", "INVALID", "END", "SIZE", "OVERFLOW", "EXCEPTION"]
                                .iter()
                                .any(|n| word_at(t, e + 1, n))))
                {
                    e += 1;
                }
                if e == i + 1 {
                    let what = if c == "DECREASES" { "an expression" } else { "a condition" };
                    ctx.err(pos, format!("{} needs {}", c, what));
                    i = e;
                    continue;
                }
                let n = ctx.claims.len();
                // OLD X is X as the paragraph began, kept in an item of its own
                let mut claim = vec![];
                let mut k = i + 1;
                while k < e {
                    if w(&t[k], "OLD")
                        && !ctx.declared.contains("OLD")
                        && k + 1 < e
                        && t[k + 1].kind == TokKind::Word
                    {
                        if c != "ENSURES" {
                            ctx.err(t[k].pos, format!("OLD only means something in ENSURES, not in {}", c));
                        }
                        let m = ident_end(t, k + 1).min(e);
                        ctx.sites += 1;
                        let name = format!("CPP-OLD-{}", ctx.sites);
                        ctx.decls.extend(gen(&format!("01 {} LIKE {}.", name, t[k + 1].up), pos));
                        out.extend(gen("MOVE", pos));
                        out.extend(t[k + 1..m].iter().cloned());
                        out.extend(gen(&format!("TO {}", name), pos));
                        claim.extend(gen(&name, t[k].pos));
                        k = m;
                        continue;
                    }
                    claim.push(t[k].clone());
                    k += 1;
                }
                out.extend(gen("IF", pos));
                if c == "DECREASES" {
                    ctx.decls.extend(gen(&format!("01 CPP-DEC-{} PIC S9(18) COMP-5.", n), pos));
                    out.extend(gen("(", pos));
                    out.extend(claim);
                    out.extend(gen(&format!(") <> CPP-DEC-{}", n), pos));
                } else {
                    out.extend(claim);
                }
                out.extend(gen(&format!("CALL \"CPP:CLAIM:{}\" END-IF", n), pos));
                let text = render(&t[i + 1..e]).split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(").replace(" )", ")");
                ctx.claims.push((c.to_string(), pos, text));
                i = e;
            }
            "PERFORM" if t.get(i + 1).map(|y| ctx.performed.contains_key(&y.up)).unwrap_or(false) => {
                let name = t[i + 1].up.clone();
                let c = &ctx.performed[&name];
                let mut e = i + 2;
                let mut args = vec![];
                if word_at(t, e, "USING") {
                    e += 1;
                    while let Some(n) = arg_end(t, e) {
                        args.push(t[e..n].to_vec());
                        e = n;
                    }
                }
                let mut back = vec![];
                if word_at(t, e, "RETURNING") || word_at(t, e, "GIVING") {
                    e += 1;
                    while let Some(n) = arg_end(t, e).filter(|_| t[e].kind == TokKind::Word) {
                        back.push(t[e..n].to_vec());
                        e = n;
                    }
                }
                let raise = w_at(t, e, &["OR", "RAISE"]);
                let handler = w_at(t, e, &["ON", "ERROR"]);
                let after = t.get(e).map(|y| y.up.as_str()).unwrap_or("");
                let problem = if ["UNTIL", "VARYING", "TIMES", "WITH", "TEST", "THRU", "THROUGH", "FOREVER"].contains(&after)
                    || matches!(t.get(e), Some(y) if y.kind == TokKind::Literal)
                {
                    Some(format!("PERFORM {} runs a ROUTINE once; put it inside PERFORM ... END-PERFORM", name))
                } else if args.len() != c.takes.len() {
                    Some(format!("PERFORM {} passes {} values; it takes {}{}", name, args.len(), c.takes.len(),
                        if args.len() < c.takes.len() { " (an item with an expression in parentheses after it is read as a subscript)" } else { "" }))
                } else if back.len() > c.gives.len() || (back.is_empty() && !c.gives.is_empty()) {
                    Some(format!("PERFORM {} has RETURNING for {} items; it gives {}", name, back.len(), c.gives.len()))
                } else if c.fails && !raise && !handler {
                    Some(format!("{} can raise an error: PERFORM it with OR RAISE or ON ERROR ... END-ERROR", name))
                } else if !c.fails && (raise || handler) {
                    Some(format!("{} never raises an error", name))
                } else {
                    None
                };
                if c.fails {
                    out.extend(gen("MOVE 0 TO CPP-FAILED", pos));
                }
                for (a, p) in args.iter().zip(&c.takes) {
                    if a[0].kind == TokKind::LParen {
                        out.extend(gen(&format!("COMPUTE {} =", p), pos));
                        out.extend(a.iter().cloned());
                    } else {
                        out.extend(gen("MOVE", pos));
                        out.extend(a.iter().cloned());
                        out.extend(gen(&format!("TO {}", p), pos));
                    }
                }
                out.extend(gen(&format!("PERFORM {}", name), pos));
                let mut results = vec![];
                for (b, r) in back.iter().zip(&c.gives) {
                    results.extend(gen(&format!("MOVE {} TO", r), pos));
                    results.extend(b.iter().cloned());
                }
                if let Some(p) = problem {
                    ctx.err(pos, p);
                }
                if raise {
                    out.extend(gen("IF ERROR-RAISED", pos));
                    out.extend(leave(ctx, pos));
                    out.extend(gen("END-IF", pos));
                } else if handler {
                    ctx.errors = true;
                    if !results.is_empty() {
                        out.extend(gen("IF NOT ERROR-RAISED", pos));
                        out.append(&mut results);
                        out.extend(gen("END-IF", pos));
                    }
                    // from here on it is handled, whatever else happens
                    out.extend(gen("IF ERROR-RAISED MOVE 0 TO CPP-FAILED", pos));
                    stack.push(Open::Error { pos });
                }
                out.extend(results);
                i = e.max(i + 2) + if raise || handler { 2 } else { 0 };
            }
            "OR" if word_at(t, i + 1, "RAISE") => {
                out.extend(mark("TRY", pos));
                out.extend(gen("IF ERROR-RAISED", pos));
                out.extend(leave(ctx, pos));
                out.extend(gen("END-IF", pos));
                i += 2;
            }
            "ON" if word_at(t, i + 1, "ERROR") => {
                ctx.errors = true;
                out.extend(mark("TRY", pos));
                out.extend(gen("IF ERROR-RAISED", pos));
                stack.push(Open::Error { pos });
                i += 2;
            }
            "NOT" if w_at(t, i + 1, &["ON", "ERROR"]) => {
                if !matches!(stack.last(), Some(Open::Error { .. })) {
                    ctx.err(pos, "NOT ON ERROR goes after ON ERROR");
                }
                out.extend(gen("ELSE", pos));
                i += 3;
            }
            "END-ERROR" => {
                if !matches!(stack.pop(), Some(Open::Error { .. })) {
                    ctx.err(pos, "END-ERROR without ON ERROR");
                }
                out.extend(gen("END-IF", pos));
                i += 1;
            }
            "RAISE" if !ctx.declared.contains("RAISE") => {
                match arg_end(t, i + 1) {
                    Some(e) => {
                        out.extend(gen("MOVE SPACES TO ERROR-STATUS MOVE", pos));
                        out.extend(t[i + 1..e].iter().cloned());
                        out.extend(gen("TO ERROR-TEXT", pos));
                        out.extend(leave(ctx, pos));
                        i = e;
                    }
                    None => {
                        ctx.err(pos, "RAISE needs a text: RAISE \"no such account\"");
                        i += 1;
                    }
                }
            }
            "DEFER" | "END-DEFER" if !ctx.declared.contains("DEFER") => {
                // what is left after the ROUTINEs and the program had theirs taken out
                ctx.err(pos, if x.up == "DEFER" { "DEFER goes in a ROUTINE or in the program, not in a MODULE or a template" } else { "END-DEFER without DEFER" });
                i += 1;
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
/// Is RAISE here, alone or in OR RAISE?
fn raises(t: &[Token]) -> bool {
    t.iter().any(|x| w(x, "RAISE"))
}

/// An error that nobody handles: say what it was and stop with code 2.
const STOP_WITH_ERROR: &str = "IF ERROR-STATUS = SPACES DISPLAY \"error: \" FUNCTION TRIM(ERROR-TEXT) UPON SYSERR \
     ELSE DISPLAY \"error: \" FUNCTION TRIM(ERROR-TEXT) \", status \" ERROR-STATUS UPON SYSERR END-IF \
     MOVE 2 TO RETURN-CODE STOP RUN";

/// What a raised error does where it is raised: a PERFORMed ROUTINE gives it
/// to whoever performed it, and in the program's own paragraphs it ends the run.
fn leave(ctx: &mut Ctx, pos: Pos) -> Vec<Token> {
    ctx.errors = true;
    match ctx.place {
        Place::Performed if ctx.defers => gen("MOVE 1 TO CPP-FAILED PERFORM CPP-DEFERS EXIT PARAGRAPH", pos),
        Place::Performed => gen("MOVE 1 TO CPP-FAILED EXIT PARAGRAPH", pos),
        Place::Program => gen(STOP_WITH_ERROR, pos),
        Place::Started => {
            ctx.err(pos, "nobody waits for a ROUTINE started with GO ROUTINE, so it can't RAISE; use ON ERROR");
            vec![]
        }
    }
}

fn callee(r: &RoutineSrc, chans: &HashSet<String>) -> Callee {
    let own = |v: &[String]| v.iter().map(|n| scoped(&r.name, n)).collect();
    Callee { takes: own(&r.using), gives: own(&r.returning), fails: raises(&r.body) || defers_close(&r.body, chans) }
}

/// The ROUTINEs that GO ROUTINE starts, and those that are PERFORMed.
fn performed(
    main: &[Token],
    routines: &[RoutineSrc],
    modules: &[RoutineSrc],
    templates: &[Token],
    chans: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) -> (HashSet<String>, HashMap<String, Callee>) {
    let mut started = HashSet::new();
    let mut callees = HashMap::new();
    for t in [main, templates].into_iter().chain(routines.iter().chain(modules).map(|r| &r.body[..])) {
        for k in 0..t.len() {
            if w(&t[k], "GO") && word_at(t, k + 1, "ROUTINE") && k + 2 < t.len() {
                started.insert(t[k + 2].up.clone());
            }
            let Some(r) = t.get(k + 1).filter(|_| w(&t[k], "PERFORM")).and_then(|n| routines.iter().find(|r| r.name == n.up)) else {
                continue;
            };
            callees.insert(r.name.clone(), callee(r, chans));
        }
    }
    for r in routines {
        // only PERFORM can use what it returns
        if !r.returning.is_empty() {
            callees.insert(r.name.clone(), callee(r, chans));
        }
        let mut e = |m: String| diags.push(Diagnostic::error(r.pos, m));
        if callees.contains_key(&r.name) {
            if started.contains(&r.name) {
                e(format!("ROUTINE {} is started with GO ROUTINE, so it can't have RETURNING or be PERFORMed; write two", r.name));
            }
            let top: Vec<String> = records(&r.data).into_iter().map(|x| x.0).collect();
            for u in r.using.iter().chain(&r.returning).filter(|u| !top.contains(u)) {
                e(format!("ROUTINE {}: {} must be a level 01 in its LOCAL-STORAGE", r.name, u));
            }
            if modules.iter().any(|m| m.name == r.name) {
                e(format!("ROUTINE {} and MODULE {} need different names", r.name, r.name));
            }
        }
    }
    (started, callees)
}

/// The level 01 and 77 records of some data entries, each with its range of entries.
fn records(d: &[Token]) -> Vec<(String, Vec<(usize, usize)>)> {
    let mut v: Vec<(String, Vec<(usize, usize)>)> = vec![];
    for (s, e) in entries(d) {
        match (is_level(&d[s]), v.last_mut()) {
            (Some(1 | 77 | 78), _) => v.push((entry_name(d, s).unwrap_or_default(), vec![(s, e)])),
            (_, Some(r)) => r.1.push((s, e)),
            _ => {}
        }
    }
    v
}

/// What gives a PERFORMed ROUTINE's own items their VALUEs again, as LOCAL-STORAGE promises.
fn fresh(r: &RoutineSrc) -> Vec<Token> {
    let d = &r.data;
    let mut out = vec![];
    for (name, es) in records(d) {
        let (s, e) = es[0];
        let has = |s: usize, e: usize, x: &str| (s..e).any(|k| w(&d[k], x));
        // where DEFER keeps a first error is set when it is used
        if name.is_empty() || name.starts_with("CPP-KEPT-") || r.using.contains(&name) || is_level(&d[s]) == Some(78) || has(s, e, "CONSTANT") || has(s, e, "REDEFINES") {
            continue;
        }
        // a MOVE for each VALUE where that means the same, which verify can follow
        let mut moves = vec![];
        let names: Vec<_> = es.iter().filter_map(|&(s, _)| entry_name(d, s)).collect();
        let mut plain = names.iter().collect::<HashSet<_>>().len() == names.len();
        for &(s, e) in es.iter().filter(|x| !matches!(is_level(&d[x.0]), Some(66 | 88))) {
            let n = entry_name(d, s);
            plain &= n.is_some();
            let Some(v) = (s..e).find(|&k| w(&d[k], "VALUE")) else { continue };
            let v = if word_at(d, v + 1, "IS") { v + 2 } else { v + 1 };
            let end = (v..e).find(|&k| d[k].kind == TokKind::Period || (d[k].kind == TokKind::Word && LEVEL_CLAUSES.contains(&d[k].up.as_str()))).unwrap_or(e);
            let pic = (s..e).find(|&k| w(&d[k], "PIC") || w(&d[k], "PICTURE")).map(|k| if word_at(d, k + 1, "IS") { k + 2 } else { k + 1 });
            let simple = pic.map(|p| d[p].text.to_ascii_uppercase().chars().all(|c| "X9SV()0123456789".contains(c))).unwrap_or(false);
            plain &= simple && v < end && !w(&d[v], "ALL");
            if let Some(n) = n {
                moves.extend(gen("MOVE", r.pos));
                moves.extend(d[v..end].iter().cloned());
                let of = if n == name { String::new() } else { format!(" OF {}", name) };
                moves.extend(gen(&format!("TO {}{}", n, of), r.pos));
            }
        }
        plain &= moves.is_empty() || !es.iter().any(|&(s, e)| has(s, e, "OCCURS"));
        if !plain {
            out.extend(gen(&format!("INITIALIZE {} WITH FILLER ALL TO VALUE THEN TO DEFAULT", name), r.pos));
            continue;
        }
        if es.len() > 1 || moves.is_empty() {
            out.extend(gen(&format!("INITIALIZE {}", name), r.pos));
        }
        out.extend(moves);
    }
    out
}

/// A PERFORMed ROUTINE's code: GOBACK goes back to the PERFORM. Its first
/// paragraph header ends it, so nothing runs on into its paragraphs.
fn own_body(r: &RoutineSrc, diags: &mut Vec<Diagnostic>) -> Vec<Token> {
    let paras = mod_info(r).paras;
    let mut v = vec![];
    let mut inside = false;
    for (k, t) in r.body.iter().enumerate() {
        let start = k == 0 || r.body[k - 1].kind == TokKind::Period;
        if start && word_at(&r.body, k + 1, "SECTION") {
            diags.push(Diagnostic::error(t.pos, "a ROUTINE has paragraphs, not sections"));
        }
        if start && paras.contains(&t.up) && period_at(&r.body, k + 1) {
            if k == 0 {
                diags.push(Diagnostic::error(t.pos, format!("ROUTINE {} starts with its statements, not with a paragraph", r.name)));
            }
            inside = true;
        }
        if w(t, "RAISE") && inside {
            diags.push(Diagnostic::error(t.pos, format!("RAISE leaves ROUTINE {} from its first statements, not from a paragraph", r.name)));
        }
        if w(t, "GOBACK") {
            if inside {
                diags.push(Diagnostic::error(t.pos, format!("GOBACK leaves ROUTINE {} from its first statements, not from a paragraph", r.name)));
            }
            v.extend(gen("EXIT PARAGRAPH", t.pos));
        } else {
            v.push(t.clone());
        }
    }
    if v.last().map(|t| t.kind != TokKind::Period).unwrap_or(true) {
        v.extend(gen("CONTINUE .", r.pos));
    }
    v
}

/// Where the statements after REQUIRES, ENSURES and CHANGES start.
fn after_claims(t: &[Token]) -> usize {
    let mut i = 0;
    while i < t.len() && ["REQUIRES", "ENSURES", "CHANGES"].contains(&t[i].up.as_str()) {
        i += 1;
        while i < t.len() && t[i].kind != TokKind::Period && !CLAIMS.contains(&t[i].up.as_str()) && (!is_verb(&t[i]) || w(&t[i], "NOT")) {
            i += 1;
        }
        if period_at(t, i) {
            i += 1;
        }
    }
    i
}

/// End of the value at `i` in PERFORM ... USING: a literal, an item, a function or `(expression)`.
fn arg_end(t: &[Token], i: usize) -> Option<usize> {
    let x = t.get(i)?;
    match x.kind {
        TokKind::LParen => Some(close_paren(t, i) + 1),
        TokKind::Op if matches!(x.text.as_str(), "-" | "+") => Some(i + 2).filter(|&e| e <= t.len()),
        TokKind::Word if x.up == "FUNCTION" => Some(ident_end(t, i + 1)),
        TokKind::Word => {
            let stop = is_verb(x)
                || CLAIMS.contains(&x.up.as_str())
                || x.up.starts_with("END-")
                || ["RETURNING", "GIVING", "UNTIL", "VARYING", "TIMES", "WITH", "TEST", "THRU", "THROUGH", "FOREVER", "AT", "ON", "INVALID", "OR"].contains(&x.up.as_str());
            (!stop).then(|| ident_end(t, i))
        }
        TokKind::Period | TokKind::RParen | TokKind::Colon | TokKind::Op => None,
        _ => Some(i + 1),
    }
}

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

pub(crate) fn scoped(prefix: &str, n: &str) -> String {
    let s = format!("{}--{}", prefix, n);
    if s.len() <= 60 {
        s
    } else {
        let h = n
            .bytes()
            .fold(0u32, |a, b| a.wrapping_mul(31).wrapping_add(b as u32))
            % 100000;
        format!(
            "{}--{}{}",
            &prefix[..prefix.len().min(20)],
            &n[..n.len().min(30)],
            h
        )
    }
}

struct ModInfo {
    names: HashSet<String>,
    indexes: HashSet<String>,
    paras: HashSet<String>,
    /// Exported names, with everything under an exported group.
    exported: HashSet<String>,
}

fn mod_info(m: &RoutineSrc) -> ModInfo {
    let mut names = HashSet::new();
    let mut indexes = HashSet::new();
    let mut exported: HashSet<String> = m.exports.iter().cloned().collect();
    let mut open: Option<u8> = None; // level of an exported group being walked
    for (s, e) in entries(&m.data) {
        let lvl = is_level(&m.data[s]).unwrap_or(1);
        let n = entry_name(&m.data, s);
        if let Some(ol) = open {
            if lvl != 88 && (lvl <= ol || lvl == 77) {
                open = None;
            }
        }
        if let Some(n) = &n {
            names.insert(n.clone());
            if open.is_some() {
                exported.insert(n.clone());
            } else if m.exports.contains(n) && lvl != 88 {
                open = Some(if lvl == 77 { 1 } else { lvl });
            }
        }
        for k in s..e {
            if w(&m.data[k], "INDEXED") {
                let mut q = k + 1;
                if word_at(&m.data, q, "BY") {
                    q += 1;
                }
                while q < e && m.data[q].kind == TokKind::Word {
                    indexes.insert(m.data[q].up.clone());
                    q += 1;
                }
            }
        }
    }
    let mut paras = HashSet::new();
    let b = &m.body;
    for k in 0..b.len() {
        let start = k == 0 || b[k - 1].kind == TokKind::Period;
        if start && b[k].kind == TokKind::Word && period_at(b, k + 1) && !is_verb(&b[k]) {
            paras.insert(b[k].up.clone());
        }
    }
    ModInfo {
        names,
        indexes,
        paras,
        exported,
    }
}

/// `X OF REC IN MODULE` becomes `MODULE--X OF MODULE--REC`; a name that the
/// module does not export can only be reached from inside the module.
fn qualify(
    t: &[Token],
    mods: &HashMap<String, ModInfo>,
    inside: Option<&str>,
    d: &mut Vec<Diagnostic>,
) -> Vec<Token> {
    if mods.is_empty() {
        return t.to_vec();
    }
    let mut out: Vec<Token> = vec![];
    for x in t {
        let qual = out.len() >= 2
            && x.kind == TokKind::Word
            && mods.contains_key(&x.up)
            && (out[out.len() - 1].is_word("IN") || out[out.len() - 1].is_word("OF"))
            && out[out.len() - 2].kind == TokKind::Word;
        if !qual {
            out.push(x.clone());
            continue;
        }
        let mi = &mods[&x.up];
        out.pop();
        let mut chain = vec![out.len() - 1];
        let mut k = out.len() - 1;
        while k >= 2
            && (out[k - 1].is_word("OF") || out[k - 1].is_word("IN"))
            && out[k - 2].kind == TokKind::Word
        {
            k -= 2;
            chain.push(k);
        }
        let mut visible = inside == Some(x.up.as_str());
        for &c in &chain {
            let w0 = out[c].up.clone();
            if !mi.names.contains(&w0) && !mi.paras.contains(&w0) && !mi.indexes.contains(&w0) {
                d.push(Diagnostic::error(
                    out[c].pos,
                    format!("{} is not declared in MODULE {}", w0, x.up),
                ));
                continue;
            }
            visible |= mi.exported.contains(&w0);
            let n = scoped(&x.up, &w0);
            out[c].text = n.clone();
            out[c].up = n;
        }
        if !visible {
            let c = chain[chain.len() - 1];
            d.push(Diagnostic::error(
                x.pos,
                format!(
                    "{} is private to MODULE {}: add it to the module's EXPORTS",
                    out[c].up.split("--").nth(1).unwrap_or(""),
                    x.up
                ),
            ));
        }
    }
    out
}

fn holes_map(f: &mut FString, mut g: impl FnMut(&[Token]) -> Vec<Token>) {
    for p in &mut f.parts {
        if let FPart::Hole { toks, .. } = p {
            *toks = g(toks);
        }
    }
}

// ---------------------------------------------------------------- generic copybooks

/// `COPY STACK OF WS-ORDER` where STACK is a template copybook: the loader
/// (see `lib.rs`) put `:T:` = WS-ORDER and a `CPPTPL-OF WS-ORDER.` line after
/// the `TEMPLATE STACK.` header. Here the placeholders REPLACING left get
/// their defaults, the data part stays where the COPY was, and the
/// PROCEDURE part is returned to go after the main program's paragraphs.
fn templates(toks: Vec<Token>, d: &mut Vec<Diagnostic>) -> (Vec<Token>, Vec<Token>) {
    if !toks.iter().any(|t| t.is_word("TEMPLATE")) {
        return (toks, vec![]);
    }
    let mut out = vec![];
    let mut procs = vec![];
    let mut count = 0;
    let mut i = 0;
    while i < toks.len() {
        let start = i == 0 || toks[i - 1].kind == TokKind::Period;
        let hdr = start
            && w(&toks[i], "TEMPLATE")
            && toks
                .get(i + 1)
                .map(|t| t.kind == TokKind::Word)
                .unwrap_or(false)
            && period_at(&toks, i + 2);
        if !hdr {
            out.push(toks[i].clone());
            i += 1;
            continue;
        }
        let name = toks[i + 1].up.clone();
        let pos = toks[i].pos;
        let mut k = i + 3;
        let of = if word_at(&toks, k, "CPPTPL-OF") && period_at(&toks, k + 2) {
            let o = toks[k + 1].up.clone();
            k += 3;
            Some(o)
        } else {
            d.push(Diagnostic::error(
                pos,
                format!("{} is a generic copybook: COPY {} OF <record>", name, name),
            ));
            None
        };
        let Some(end) = (k..toks.len().saturating_sub(1))
            .find(|&q| w(&toks[q], "END") && w(&toks[q + 1], "TEMPLATE"))
        else {
            d.push(Diagnostic::error(
                pos,
                format!("TEMPLATE {} has no END TEMPLATE", name),
            ));
            return (out, procs);
        };
        let mut after = end + 2;
        if period_at(&toks, after) {
            after += 1;
        }
        let Some(ty) = of else {
            i = after;
            continue;
        };
        let mut vals: HashMap<String, Vec<Token>> = HashMap::new();
        vals.insert("NAME".into(), gen(&format!("{}-{}", ty, name), pos));
        vals.insert("T".into(), gen(&ty, pos));
        // DEFAULT :P: value.
        while word_at(&toks, k, "DEFAULT") {
            let e = (k..end)
                .find(|&q| toks[q].kind == TokKind::Period)
                .unwrap_or(end);
            if toks
                .get(k + 1)
                .map(|t| t.kind == TokKind::Colon)
                .unwrap_or(false)
                && toks
                    .get(k + 2)
                    .map(|t| t.kind == TokKind::Word)
                    .unwrap_or(false)
                && toks
                    .get(k + 3)
                    .map(|t| t.kind == TokKind::Colon)
                    .unwrap_or(false)
            {
                vals.insert(toks[k + 2].up.clone(), toks[k + 4..e].to_vec());
            } else if e > k + 1 {
                // REPLACING already put the caller's value in: DEFAULT value.
            }
            k = e + 1;
        }
        let body = fill(&toks[k..end], &vals, &name, d);
        let split = (0..body.len()).find(|&q| {
            w(&body[q], "PROCEDURE")
                && period_at(&body, q + 1)
                && (q == 0 || body[q - 1].kind == TokKind::Period)
        });
        match split {
            Some(q) => {
                out.extend(body[..q].iter().cloned());
                count += 1;
                procs.extend(gen(&format!("CPP-TPL-{}-{} SECTION.", name, count), pos));
                procs.extend(body[q + 2..].iter().cloned());
            }
            None => out.extend(body),
        }
        i = after;
    }
    (out, procs)
}

/// Replace the `:P:` placeholders REPLACING left, gluing `:NAME:-SIZE` back into one word.
fn fill(
    t: &[Token],
    vals: &HashMap<String, Vec<Token>>,
    tpl: &str,
    d: &mut Vec<Diagnostic>,
) -> Vec<Token> {
    let mut out: Vec<Token> = vec![];
    let mut i = 0;
    while i < t.len() {
        let ph = t[i].kind == TokKind::Colon
            && t.get(i + 1)
                .map(|x| x.kind == TokKind::Word && !x.ws)
                .unwrap_or(false)
            && t.get(i + 2)
                .map(|x| x.kind == TokKind::Colon && !x.ws)
                .unwrap_or(false);
        if !ph {
            out.push(t[i].clone());
            i += 1;
            continue;
        }
        let p = t[i + 1].up.clone();
        let pos = t[i].pos;
        let Some(v) = vals.get(&p) else {
            d.push(Diagnostic::error(
                pos,
                format!(
                    "template {}: :{}: has no value (COPY ... REPLACING ==:{}:== BY ==...==)",
                    tpl, p, p
                ),
            ));
            i += 3;
            continue;
        };
        let mut text = cobfront::preprocess::render(v).trim().to_string();
        let mut glued = false;
        if !t[i].ws {
            if let Some(prev) = out.last() {
                if matches!(prev.kind, TokKind::Word | TokKind::Number) {
                    text = format!("{}{}", prev.text, text);
                    out.pop();
                    glued = true;
                }
            }
        }
        let mut j = i + 3;
        while let Some(nx) = t.get(j) {
            if !nx.ws && matches!(nx.kind, TokKind::Word | TokKind::Number) {
                text.push_str(&nx.text);
                j += 1;
                glued = true;
            } else {
                break;
            }
        }
        let mut new = gen(&text, pos);
        if let Some(f) = new.first_mut() {
            f.ws = if glued { true } else { t[i].ws };
        }
        out.extend(new);
        i = j;
    }
    out
}

/// Data description clauses to carry over to a copy: REDEFINES, EXTERNAL,
/// GLOBAL, INDEXED BY and KEY phrases go; OCCURS goes too unless `occurs`.
fn copy_clauses(t: &[Token], occurs: bool, d: &mut Vec<Diagnostic>) -> Vec<Token> {
    let mut out = vec![];
    let mut i = 0;
    while i < t.len() {
        let x = &t[i];
        match x.up.as_str() {
            "REDEFINES" if x.kind == TokKind::Word => i += 2,
            "EXTERNAL" | "GLOBAL" if x.kind == TokKind::Word => i += 1,
            "INDEXED" | "ASCENDING" | "DESCENDING" if x.kind == TokKind::Word => {
                i += 1;
                while i < t.len()
                    && t[i].kind == TokKind::Word
                    && !LEVEL_CLAUSES.contains(&t[i].up.as_str())
                {
                    i += 1;
                }
            }
            "DEPENDING" if x.kind == TokKind::Word => {
                d.push(Diagnostic::error(
                    x.pos,
                    "LIKE can't copy an OCCURS ... DEPENDING ON table",
                ));
                i += 3;
            }
            "OCCURS" if x.kind == TokKind::Word && !occurs => {
                i += 1;
                while i < t.len()
                    && (t[i].kind == TokKind::Number || t[i].is_word("TO") || t[i].is_word("TIMES"))
                {
                    i += 1;
                }
            }
            _ => {
                out.push(x.clone());
                i += 1;
            }
        }
    }
    out
}

/// `05 X LIKE Y`: X gets Y's layout. An elementary Y gives its PICTURE and
/// USAGE; a group Y gives a copy of its entries, named FILLER, so X moves
/// as a whole and its parts stay Y's.
fn expand_like(t: Vec<Token>, d: &mut Vec<Diagnostic>) -> Vec<Token> {
    let ents = entries(&t);
    if !ents
        .iter()
        .any(|&(s, e)| (s..e).any(|k| t[k].is_word("LIKE")))
    {
        return t;
    }
    let by_name: HashMap<String, usize> = ents
        .iter()
        .enumerate()
        .filter_map(|(ix, &(s, _))| entry_name(&t, s).map(|n| (n, ix)))
        .collect();
    let mut out: Vec<Token> = vec![];
    let mut k = 0;
    let mut ei = 0;
    while k < t.len() {
        let Some(&(s, e)) = ents.get(ei).filter(|&&(s, _)| s == k) else {
            out.push(t[k].clone());
            k += 1;
            continue;
        };
        ei += 1;
        let Some(lk) = (s..e).find(|&q| t[q].is_word("LIKE")) else {
            out.extend(t[s..=e].iter().cloned());
            k = e + 1;
            continue;
        };
        let lvl = is_level(&t[s]).unwrap_or(1);
        let target = t.get(lk + 1).map(|x| x.up.clone()).unwrap_or_default();
        let Some(&ti) = by_name.get(&target) else {
            d.push(Diagnostic::error(
                t[lk].pos,
                format!("LIKE {}: no data item {} here", target, target),
            ));
            k = e + 1;
            continue;
        };
        let (ts, te) = ents[ti];
        let tl = is_level(&t[ts]).unwrap_or(1);
        let tl = if tl == 77 { 1 } else { tl };
        let mut subs = vec![];
        for &(ss, se) in &ents[ti + 1..] {
            let l = is_level(&t[ss]).unwrap_or(1);
            if l == 88 {
                continue;
            }
            if l <= tl || l == 77 || l == 66 {
                break;
            }
            subs.push((ss, se, l));
        }
        let pos = t[s].pos;
        let mut head: Vec<Token> = t[s..lk].to_vec();
        head.extend(t[lk + 2..e].iter().cloned());
        let tclauses = |q: usize| {
            if entry_name(&t, q).is_some()
                || t.get(q + 1).map(|x| x.is_word("FILLER")).unwrap_or(false)
            {
                q + 2
            } else {
                q + 1
            }
        };
        if subs.is_empty() {
            out.extend(head);
            out.extend(copy_clauses(&t[tclauses(ts)..te], false, d));
            out.extend(gen(".", pos));
        } else {
            out.extend(head);
            out.extend(gen(".", pos));
            let mut skip: Option<u8> = None;
            for (ss, se, l) in subs {
                if let Some(sl) = skip {
                    if l > sl {
                        continue;
                    }
                    skip = None;
                }
                if (ss..se).any(|q| t[q].is_word("REDEFINES")) {
                    skip = Some(l);
                    continue;
                }
                let nl = lvl as u32 + (l as u32 - tl as u32);
                if nl > 49 {
                    d.push(Diagnostic::error(
                        pos,
                        format!("LIKE {}: the copy nests deeper than level 49", target),
                    ));
                    break;
                }
                out.extend(gen(&format!("{:02} FILLER", nl), pos));
                out.extend(copy_clauses(&t[tclauses(ss)..se], true, d));
                out.extend(gen(".", pos));
            }
        }
        k = e + 1;
    }
    out
}

// ---------------------------------------------------------------- DEFER

/// Where a DEFER's statement is: `(from, to, next)`, the statement being
/// `t[from..to]` and `next` the first token after the DEFER; `block` for
/// `DEFER ... END-DEFER`. `i` is the DEFER.
fn defer_extent(t: &[Token], i: usize) -> (usize, usize, usize, bool) {
    let from = i + 1;
    let mut e = from;
    while e < t.len() && t[e].kind != TokKind::Period && !w(&t[e], "DEFER") {
        if w(&t[e], "END-DEFER") {
            return (from, e, e + 1, true);
        }
        e += 1;
    }
    let mut e = from + 1;
    while e < t.len() && t[e].kind != TokKind::Period && !is_verb(&t[e]) && !CLAIMS.contains(&t[e].up.as_str()) {
        e += 1;
    }
    let e = e.min(t.len()).max(from.min(t.len()));
    (from, e, e, false)
}

/// Is the PERFORM at `i` an inline one, and does it loop?
fn inline_perform(t: &[Token], i: usize) -> Option<bool> {
    let n = t.get(i + 1)?;
    if n.kind != TokKind::Word {
        return Some(true); // PERFORM 3 TIMES
    }
    if ["UNTIL", "VARYING", "WITH", "TEST", "FOREVER"].contains(&n.up.as_str()) || word_at(t, i + 2, "TIMES") {
        return Some(true);
    }
    if is_verb(n) {
        return Some(false); // PERFORM DISPLAY "x" END-PERFORM runs once
    }
    None
}

/// The files a deferred CLOSE closes, each with its own phrases (`WITH LOCK`).
fn close_files(t: &[Token], i: usize, channels: &HashSet<String>) -> Option<(Vec<Vec<Token>>, usize)> {
    const PHRASE: &[&str] = &["WITH", "LOCK", "NO", "REWIND", "REEL", "UNIT", "FOR", "REMOVAL"];
    let mut files: Vec<Vec<Token>> = vec![];
    let mut j = i + 1;
    while j < t.len() && t[j].kind == TokKind::Word && !is_verb(&t[j]) && !w(&t[j], "ON") && !w(&t[j], "OR") {
        if PHRASE.contains(&t[j].up.as_str()) && !files.is_empty() {
            files.last_mut().unwrap().push(t[j].clone());
        } else {
            files.push(vec![t[j].clone()]);
        }
        j += 1;
    }
    let handled = w_at(t, j, &["ON", "ERROR"]) || w_at(t, j, &["OR", "RAISE"]);
    if files.is_empty() || handled || files.iter().any(|f| channels.contains(&f[0].up)) {
        return None;
    }
    Some((files, j))
}

/// Does a ROUTINE's body defer the CLOSE of a file? Then it can fail.
fn defers_close(t: &[Token], channels: &HashSet<String>) -> bool {
    (0..t.len()).any(|i| {
        if !w(&t[i], "DEFER") {
            return false;
        }
        let (from, to, _, _) = defer_extent(t, i);
        (from..to).any(|k| w(&t[k], "CLOSE") && close_files(&t[..to], k, channels).is_some())
    })
}

/// After a deferred CLOSE: its failure is the error, unless there already is one.
const FIRST_ERROR: &str = "ON ERROR IF CPP-KEPT-FAILED = 0 MOVE 1 TO CPP-KEPT-FAILED \
     MOVE ERROR-STATUS TO CPP-KEPT-STATUS MOVE ERROR-TEXT TO CPP-KEPT-TEXT END-IF END-ERROR";

/// What a body with DEFERs becomes.
struct Deferred {
    body: Vec<Token>,
    /// Its flags (and where a first error is kept): data for the body's owner.
    data: Vec<Token>,
    /// A deferred CLOSE keeps the first error.
    close: bool,
}

/// `DEFER statement` or `DEFER ... END-DEFER` in a ROUTINE or in the main
/// program. Each DEFER becomes `MOVE 1 TO CPP-DEFER-n`, and the paragraph
/// CPP-DEFERS runs, last first, those whose flag is set. Every way out of the
/// body PERFORMs it first: GOBACK, the end, and in a PERFORMed ROUTINE a
/// raised error and EXIT PARAGRAPH. STOP RUN and a panic don't.
///
/// A DEFER goes in the first paragraph, outside loops, so that it is reached
/// once at most and the order it was reached in is the order it is written in.
fn defers(
    t: &[Token],
    place: Place,
    channels: &HashSet<String>,
    declared: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) -> Option<Deferred> {
    if declared.contains("DEFER") || !t.iter().any(|x| w(x, "DEFER")) {
        return None;
    }
    let who = if place == Place::Program { "the program" } else { "the ROUTINE" };
    let at_start = |k: usize| k == 0 || t[k - 1].kind == TokKind::Period;
    let header = |k: usize| {
        at_start(k)
            && t[k].kind == TokKind::Word
            && !is_verb(&t[k])
            && (period_at(t, k + 1) || (word_at(t, k + 1, "SECTION") && period_at(t, k + 2)))
    };
    // the first paragraph: the statements before any header, or the first
    // named paragraph when the body starts with one
    let (a, named) = if place != Place::Performed && !t.is_empty() && header(0) {
        (if period_at(t, 1) { 2 } else { 3 }, Some(t[0].up.clone()))
    } else {
        (0, None)
    };
    let b = (a..t.len()).find(|&k| header(k)).unwrap_or(t.len());
    let again = named.as_ref().filter(|n| t[1..].iter().any(|x| x.kind == TokKind::Word && &x.up == *n));

    let mut out: Vec<Token> = vec![];
    let mut sites: Vec<Vec<Token>> = vec![];
    let mut loops: Vec<bool> = vec![];
    let mut at_b = None;
    let mut i = 0;
    while i < t.len() {
        if i == b {
            at_b = Some(out.len());
        }
        let x = &t[i];
        let pos = x.pos;
        if x.kind == TokKind::Period {
            loops.clear();
        }
        if w(x, "PERFORM") && !(i > 0 && w(&t[i - 1], "EXIT")) {
            if let Some(l) = inline_perform(t, i) {
                loops.push(l);
            }
        }
        if w(x, "END-PERFORM") {
            loops.pop();
        }
        if w(x, "DEFER") {
            let (from, to, next, block) = defer_extent(t, i);
            let s = &t[from..to];
            let mut problem = None;
            if i < a || i >= b {
                problem = Some(format!("DEFER goes in the first paragraph of {}: after a paragraph header it could be reached more than once", who));
            } else if let Some(n) = again {
                problem = Some(format!("DEFER can't go in paragraph {}: GO TO or PERFORM can run it again; put the DEFER before that header", n));
            } else if loops.iter().any(|l| *l) {
                problem = Some("DEFER can't go inside a loop: each DEFER has one flag, so it is reached once at most".to_string());
            } else if s.is_empty() || !(is_verb(&s[0]) || ["ASSERT", "INVARIANT"].contains(&s[0].up.as_str())) {
                problem = Some("DEFER needs a statement: DEFER CLOSE CUSTOMER-FILE".to_string());
            } else if !block
                && (["IF", "EVALUATE", "SEARCH", "MATCH", "SELECT"].contains(&s[0].up.as_str())
                    || (w(&s[0], "PERFORM") && inline_perform(s, 0).is_some())
                    || s.iter().any(|y| ["ON", "AT", "INVALID", "OVERFLOW", "EXCEPTION"].contains(&y.up.as_str()) && y.kind == TokKind::Word))
            {
                problem = Some(format!("DEFER {} ...: write DEFER ... END-DEFER around a statement with its own phrases or END-{}", s[0].up, s[0].up));
            }
            for k in 0..s.len() {
                let y = &s[k];
                if y.kind != TokKind::Word {
                    continue;
                }
                let wait = ["SEND", "RECEIVE", "SELECT", "YIELD", "WAIT"].contains(&y.up.as_str());
                let leaves = ["GOBACK", "STOP"].contains(&y.up.as_str())
                    || (w(y, "RAISE") && !declared.contains("RAISE"))
                    || (w(y, "EXIT") && ["PROGRAM", "PARAGRAPH", "SECTION"].iter().any(|z| word_at(s, k + 1, z)))
                    || (w(y, "GO") && !word_at(s, k + 1, "ROUTINE"))
                    || (w(y, "NEXT") && word_at(s, k + 1, "SENTENCE"));
                if wait {
                    problem.get_or_insert(format!("a deferred statement can't wait: no {} in a DEFER", y.up));
                } else if leaves {
                    problem.get_or_insert(format!("a deferred statement can't leave {}: no {} in a DEFER", who, y.up));
                }
            }
            match problem {
                Some(p) => diags.push(Diagnostic::error(pos, p)),
                None => {
                    sites.push(s.to_vec());
                    out.extend(gen(&format!("MOVE 1 TO CPP-DEFER-{}", sites.len()), pos));
                }
            }
            i = next.max(i + 1);
            continue;
        }
        let leaves = w(x, "GOBACK")
            || (place == Place::Started && w_at(t, i, &["EXIT", "PROGRAM"]))
            || (place == Place::Performed && i < b && w_at(t, i, &["EXIT", "PARAGRAPH"]));
        if leaves {
            out.extend(gen("PERFORM CPP-DEFERS", pos));
        }
        out.push(x.clone());
        i += 1;
    }
    if sites.is_empty() {
        // each DEFER was refused: the errors say why, and nothing runs
        return Some(Deferred { body: out, data: vec![], close: false });
    }
    let pos = t[0].pos;
    if place == Place::Started {
        let clear: String = (1..=sites.len()).map(|n| format!("MOVE 0 TO CPP-DEFER-{} ", n)).collect();
        out.splice(a..a, gen(&clear, pos));
    }
    if out.last().map(|y| y.kind != TokKind::Period).unwrap_or(true) {
        out.extend(gen("CONTINUE .", pos));
        at_b = at_b.or(Some(out.len()));
    }
    match place {
        Place::Performed => {
            // falling off the end of its first statements leaves it
            let k = at_b.unwrap_or(out.len());
            out.splice(k..k, gen("PERFORM CPP-DEFERS .", pos));
        }
        _ => out.extend(gen("CPP-DEFER-END. PERFORM CPP-DEFERS GOBACK.", pos)),
    }
    let keep = "MOVE CPP-FAILED TO CPP-KEPT-FAILED MOVE ERROR-STATUS TO CPP-KEPT-STATUS MOVE ERROR-TEXT TO CPP-KEPT-TEXT";
    let mut close = false;
    let mut para = gen("CPP-DEFERS.", pos);
    let mut runs = vec![];
    for (n, s) in sites.iter().enumerate().rev() {
        runs.extend(gen(&format!("IF CPP-DEFER-{} = 1", n + 1), s[0].pos));
        let mut k = 0;
        while k < s.len() {
            if w(&s[k], "CLOSE") {
                if let Some((files, e)) = close_files(s, k, channels) {
                    close = true;
                    for f in files {
                        runs.extend(gen("CLOSE", s[k].pos));
                        runs.extend(f);
                        runs.extend(gen(FIRST_ERROR, s[k].pos));
                    }
                    k = e;
                    continue;
                }
            }
            runs.push(s[k].clone());
            k += 1;
        }
        runs.extend(gen("END-IF", s[0].pos));
    }
    if close {
        para.extend(gen(keep, pos));
    }
    para.extend(runs);
    if close {
        para.extend(gen(
            "MOVE CPP-KEPT-FAILED TO CPP-FAILED MOVE CPP-KEPT-STATUS TO ERROR-STATUS MOVE CPP-KEPT-TEXT TO ERROR-TEXT",
            pos,
        ));
        if place != Place::Performed {
            // nobody is there to be given the error
            para.extend(gen("IF ERROR-RAISED", pos));
            para.extend(gen(STOP_WITH_ERROR, pos));
            para.extend(gen("END-IF", pos));
        }
    }
    para.extend(gen(".", pos));
    out.extend(para);
    let mut data: String = (1..=sites.len()).map(|n| format!("01 CPP-DEFER-{} PIC 9 VALUE 0. ", n)).collect();
    if close {
        data += "01 CPP-KEPT-FAILED PIC 9. 01 CPP-KEPT-STATUS PIC XX. 01 CPP-KEPT-TEXT PIC X(80).";
    }
    Some(Deferred { body: out, data: gen(&data, pos), close })
}
