//! COBOL++: Go-style goroutines, channels and SELECT, tagged unions with an
//! exhaustive MATCH, and f-strings, translated to plain COBOL that GnuCOBOL
//! compiles. Built on [cobfront](https://github.com/iladin/cobfront): its
//! preprocessor reads the source (COPY ... REPLACING included), its parser
//! checks the result, and its printer writes the output.

pub mod desugar;
pub mod lower;

use std::path::{Path, PathBuf};

pub use lower::Opts;

#[derive(Debug, Clone, Default)]
pub struct Options {
    pub include_dirs: Vec<PathBuf>,
    pub lower: Opts,
}

/// Translate COBOL++ source text to COBOL. Errors are `file:line:col: error: message` lines.
pub fn translate_source(
    text: &str,
    path: &str,
    loader: &mut dyn cobfront::CopyLoader,
    opts: &Options,
) -> Result<String, Vec<String>> {
    let copts = cobfront::Options {
        resolve_names: false,
        ..Default::default()
    };
    let pre = cobfront::preprocess::preprocess(text, path, loader, &copts);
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
    let (mut unit, mut diags) =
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
    let prog = &mut unit.programs[0];
    let out = lower::lower(prog, &d, &opts.lower);
    if !out.errors.is_empty() {
        return Err(out
            .errors
            .iter()
            .map(|(p, m)| render(&cobfront::Diagnostic::error(*p, m.clone())))
            .collect());
    }
    Ok(out.text)
}

/// Translate a file, finding copybooks next to it and in `include_dirs`.
pub fn translate_file(path: &Path, opts: &Options) -> Result<String, Vec<String>> {
    let bytes = std::fs::read(path).map_err(|e| vec![format!("{}: {}", path.display(), e)])?;
    let text = cobfront::source::decode(&bytes);
    let mut loader = cobfront::FsLoader {
        include_dirs: opts.include_dirs.clone(),
        ..Default::default()
    };
    translate_source(&text, &path.display().to_string(), &mut loader, opts)
}
