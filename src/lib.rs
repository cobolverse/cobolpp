//! COBOL++: Go-style goroutines, channels and SELECT, tagged unions with an
//! exhaustive MATCH, and f-strings, translated to plain COBOL that GnuCOBOL
//! compiles. Built on [cobfront](https://github.com/cobolverse/cobfront): its
//! preprocessor reads the source (COPY ... REPLACING included), its parser
//! checks the result, and its printer writes the output.

pub mod desugar;
pub mod io;
pub mod lower;
pub mod model;
mod optimize;
#[cfg(not(target_arch = "wasm32"))]
pub mod smt;
pub mod strict;
#[cfg(not(target_arch = "wasm32"))]
pub mod verify;

use std::path::{Path, PathBuf};

pub use lower::Opts;

/// Copybook loader for generic copybooks: `COPY STACK OF WS-ORDER` finds
/// STACK the ordinary way (cobfront falls back from library WS-ORDER to the
/// usual directories); when its first statement is `TEMPLATE STACK.`, `:T:`
/// becomes WS-ORDER and a `CPPTPL-OF WS-ORDER.` line tells the desugaring
/// what the template was instantiated with.
struct TemplateLoader<'a> {
    inner: &'a mut dyn cobfront::CopyLoader,
}

fn template_header(text: &str) -> Option<usize> {
    for (n, line) in text.lines().enumerate() {
        let code = if line.len() > 6 && line[..6].chars().all(|c| c.is_ascii_digit() || c == ' ') {
            &line[6..]
        } else {
            line
        };
        let t = code.trim();
        if t.is_empty() || t.starts_with("*>") || code.starts_with('*') || code.starts_with('/') {
            continue;
        }
        return t.to_ascii_uppercase().starts_with("TEMPLATE ").then_some(n);
    }
    None
}

impl cobfront::CopyLoader for TemplateLoader<'_> {
    fn load(
        &mut self,
        name: &str,
        library: Option<&str>,
        from: &str,
    ) -> Result<(String, Vec<u8>), String> {
        let (path, bytes) = self.inner.load(name, library, from)?;
        let text = cobfront::source::decode(&bytes);
        let (Some(h), Some(lib)) = (template_header(&text), library) else {
            return Ok((path, bytes));
        };
        let lib = lib
            .trim_matches(|c| c == '"' || c == '\'')
            .to_ascii_uppercase();
        let mut out = String::new();
        for (n, line) in text.lines().enumerate() {
            out.push_str(&line.replace(":T:", &lib).replace(":t:", &lib));
            out.push('\n');
            if n == h {
                out.push_str(&format!("       CPPTPL-OF {}.\n", lib));
            }
        }
        Ok((path, out.into_bytes()))
    }
}

#[derive(Debug, Clone, Default)]
pub struct Options {
    pub include_dirs: Vec<PathBuf>,
    pub lower: Opts,
}

struct Parsed {
    unit: cobfront::ast::SourceUnit,
    d: desugar::Desugared,
    files: Vec<String>,
}

fn parse(
    text: &str,
    path: &str,
    loader: &mut dyn cobfront::CopyLoader,
) -> Result<Parsed, Vec<String>> {
    let copts = cobfront::Options {
        resolve_names: false,
        ..Default::default()
    };
    let mut tl = TemplateLoader { inner: loader };
    let pre = cobfront::preprocess::preprocess(text, path, &mut tl, &copts);
    let files = pre.files.clone();
    let render = |d: &cobfront::Diagnostic| d.render(&files);
    let mut errs: Vec<String> = pre
        .diagnostics
        .iter()
        .filter(|d| d.severity == cobfront::Severity::Error)
        .map(render)
        .collect();
    let d = desugar::run(pre.tokens.clone());
    errs.extend(d.diagnostics.iter().map(render));
    if !errs.is_empty() {
        return Err(errs);
    }
    let (unit, mut diags) =
        cobfront::parser::parse_with(&d.tokens, &cobfront::Extensions::none());
    let complete = pre.copies.iter().all(|c| c.file.is_some());
    diags.extend(cobfront::resolve::check_names_with(&unit, complete));
    let errs: Vec<String> = diags
        .iter()
        .filter(|d| d.severity == cobfront::Severity::Error)
        .map(render)
        .collect();
    if !errs.is_empty() {
        return Err(errs);
    }
    if unit.programs.len() != 1 || !unit.programs[0].nested.is_empty() {
        return Err(vec![format!(
            "{}: COBOL++ translates one program per file (no nested programs yet)",
            path
        )]);
    }
    Ok(Parsed { unit, d, files })
}

/// Translate COBOL++ source text to COBOL. Errors are `file:line:col: error: message` lines.
pub fn translate_source(
    text: &str,
    path: &str,
    loader: &mut dyn cobfront::CopyLoader,
    opts: &Options,
) -> Result<String, Vec<String>> {
    let Parsed { mut unit, d, files } = parse(text, path, loader)?;
    let render = |d: &cobfront::Diagnostic| d.render(&files);
    let prog = &mut unit.programs[0];
    let out = lower::lower(prog, &d, &opts.lower, &files);
    if !out.errors.is_empty() {
        return Err(out
            .errors
            .iter()
            .map(|(p, m)| render(&cobfront::Diagnostic::error(*p, m.clone())))
            .collect());
    }
    Ok(out.text)
}

/// One check of a program and what became of it.
#[cfg(not(target_arch = "wasm32"))]
pub struct Checked {
    pub check: strict::Check,
    pub file: String,
    pub verdict: verify::Verdict,
}

#[cfg(not(target_arch = "wasm32"))]
pub struct Verified {
    pub checks: Vec<Checked>,
    /// `file:line:col: note: ...`: what isn't checked at all.
    pub notes: Vec<String>,
    /// Why nothing counts as proved.
    pub stopped: Option<String>,
    pub solver: String,
    pub queries: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl Verified {
    /// Numbers of the checks to leave out, for [`Opts::proved`].
    pub fn proved(&self) -> std::collections::HashSet<usize> {
        let p = |c: &Checked| c.verdict == verify::Verdict::Proved;
        self.checks.iter().enumerate().filter(|(_, c)| p(c)).map(|(i, _)| i).collect()
    }

    pub fn all_proved(&self) -> bool {
        use verify::Verdict::*;
        self.stopped.is_none() && self.checks.iter().all(|c| matches!(c.verdict, Proved | Unreached))
    }

    /// The report for people. `all`: also what was proved.
    pub fn report(&self, all: bool) -> String {
        use verify::Verdict::*;
        let mut out = String::new();
        let mut n = [0; 4];
        for c in &self.checks {
            let (k, said, when) = match &c.verdict {
                Proved => (0, "ruled out", ""),
                Fails(w) => (1, "can happen", w.as_str()),
                Open(w) => (2, "not ruled out", w.as_str()),
                Unreached => (3, "never reached", ""),
            };
            n[k] += 1;
            if all || matches!(k, 1 | 2) {
                out += &format!("{}:{}: {}: {}\n", c.file, c.check.pos.line, said, c.check.what);
                if !when.is_empty() {
                    out += &format!("    {}\n", when);
                }
            }
        }
        for x in &self.notes {
            out += &format!("{}\n", x);
        }
        if let Some(s) = &self.stopped {
            out += &format!("{}\nnothing counts as proved, because the rest of the program was not analysed\n", s);
        }
        out + &format!(
            "{} checks: {} proved, {} fail, {} not proved, {} never reached ({}, {} questions)\n",
            self.checks.len(), n[0], n[1], n[2], n[3], self.solver, self.queries
        )
    }
}

/// Try to prove every check of a program. `effort`: millions of solver steps a question.
#[cfg(not(target_arch = "wasm32"))]
pub fn verify_file(path: &Path, opts: &Options, effort: u64) -> Result<Verified, Vec<String>> {
    let (text, mut loader) = open(path, opts)?;
    let Parsed { mut unit, d, files } = parse(&text, &path.display().to_string(), &mut loader)?;
    let prog = &mut unit.programs[0];
    let at = |p: &cobfront::Pos, kind: &str, m: &str| {
        let f = files.get(p.file as usize).map(|s| s.as_str()).unwrap_or("?");
        format!("{}:{}:{}: {}: {}", f, p.line, p.col, kind, m)
    };
    let (m, ins) = lower::prepare(prog, &d, true, d.strict || opts.lower.strict);
    if !ins.errors.is_empty() {
        return Err(ins.errors.iter().map(|(p, m)| at(p, "error", m)).collect());
    }
    let r = verify::verify(prog, &m, &ins, effort).map_err(|e| vec![e])?;
    Ok(Verified {
        checks: ins
            .checks
            .iter()
            .cloned()
            .zip(r.verdicts)
            .map(|(check, verdict)| Checked {
                file: files.get(check.pos.file as usize).cloned().unwrap_or_default(),
                check,
                verdict,
            })
            .collect(),
        notes: ins.notes.iter().map(|(p, m)| at(p, "note", m)).collect(),
        stopped: r.stopped.map(|(p, m)| at(&p, "note", &m)),
        solver: r.solver,
        queries: r.queries,
    })
}

/// Translate a file, finding copybooks next to it and in `include_dirs`.
pub fn translate_file(path: &Path, opts: &Options) -> Result<String, Vec<String>> {
    let (text, mut loader) = open(path, opts)?;
    translate_source(&text, &path.display().to_string(), &mut loader, opts)
}

fn open(path: &Path, opts: &Options) -> Result<(String, cobfront::FsLoader), Vec<String>> {
    let bytes = std::fs::read(path).map_err(|e| vec![format!("{}: {}", path.display(), e)])?;
    let text = cobfront::source::decode(&bytes);
    let loader = cobfront::FsLoader {
        include_dirs: opts.include_dirs.clone(),
        ..Default::default()
    };
    Ok((text, loader))
}
