//! Every `.cobpp` under examples/ and tests/programs/ that has a `.out` next
//! to it is translated, compiled with cobc and run; its stdout, stderr and
//! exit code must match the `.out`. Every `.cobpp` under tests/errors/ must be
//! refused with the message in its `.err`. What `cobolpp verify` says about
//! tests/verify/ and examples/strict/ must match their `.report`.
//!
//! The tests need cobc and z3, and fail without them, saying what to install.
//! `COBOLPP_SKIP_TOOLS=1` runs what it can without them and prints what it skipped.

use std::path::{Path, PathBuf};
use std::process::Command;

fn files(dir: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().map(|x| x == "cobpp").unwrap_or(false))
        .collect();
    v.sort();
    v
}

fn options(p: &Path) -> cobolpp::Options {
    let mut o = cobolpp::Options::default();
    if let Ok(a) = std::fs::read_to_string(p.with_extension("args")) {
        let w: Vec<&str> = a.split_whitespace().collect();
        for i in 0..w.len() {
            match w[i] {
                "--max-routines" => o.lower.max_routines = w[i + 1].parse().unwrap(),
                "--stack-depth" => o.lower.stack_depth = w[i + 1].parse().unwrap(),
                _ => {}
            }
        }
    }
    o
}

const DIRS: &[&str] = &[
    "examples",
    "examples/generics",
    "examples/interfaces",
    "examples/strict",
    "tests/programs",
];

fn have(tool: &str) -> bool {
    let exe = match tool {
        "z3" => std::env::var("COBOLPP_Z3").unwrap_or_else(|_| "z3".into()),
        t => t.into(),
    };
    Command::new(exe)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn skip_tools() -> bool {
    std::env::var("COBOLPP_SKIP_TOOLS").map(|v| !v.is_empty() && v != "0").unwrap_or(false)
}

/// Whether `tool` is there. When it isn't, the test fails and says what to install, unless
/// COBOLPP_SKIP_TOOLS is set: then the caller skips what needs it and says so with `skipped`.
fn need(tool: &str) -> bool {
    if have(tool) {
        return true;
    }
    let (why, install) = match tool {
        "cobc" => (
            "cobc (GnuCOBOL) is needed to compile and run the test programs",
            "apt install gnucobol3, or brew install gnucobol",
        ),
        "z3" => (
            "z3 is needed to check what cobolpp verify proves",
            "apt install z3, brew install z3, or set COBOLPP_Z3 to its path",
        ),
        t => panic!("no such tool {}", t),
    };
    assert!(
        skip_tools(),
        "{} isn't on PATH: {}. Install it ({}), or run COBOLPP_SKIP_TOOLS=1 cargo test to check only what doesn't need it.",
        tool,
        why,
        install
    );
    false
}

/// Says what was skipped for want of `tool`. Straight to stderr, which the test harness doesn't capture.
fn skipped(tool: &str, what: &str) {
    use std::io::Write;
    let _ = writeln!(std::io::stderr(), "COBOLPP_SKIP_TOOLS: no {}, so skipped {}", tool, what);
}

/// stdout, then stderr and the exit code when there are any.
pub fn run(p: &Path) -> String {
    run_with(p, &options(p))
}

fn run_with(p: &Path, o: &cobolpp::Options) -> String {
    let dir = std::env::temp_dir().join(format!(
        "cobolpp-test-{}-{:?}-{}",
        std::process::id(),
        std::thread::current().id(),
        p.file_stem().unwrap().to_string_lossy()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    // NAME.with lists more .cobpp files (CALLed subprograms) to link in
    let mut sources = vec![p.to_path_buf()];
    if let Ok(w) = std::fs::read_to_string(p.with_extension("with")) {
        sources.extend(w.split_whitespace().map(|f| p.parent().unwrap().join(f)));
    }
    let mut cobs = vec![];
    for f in &sources {
        let others = options(f);
        let cob = cobolpp::translate_file(f, if f == p { o } else { &others })
            .unwrap_or_else(|e| panic!("{}: {:?}", f.display(), e));
        let src = dir.join(format!("{}.cob", f.file_stem().unwrap().to_string_lossy()));
        std::fs::write(&src, &cob).unwrap();
        cobs.push(src);
    }
    let exe = dir.join("prog");
    let c = Command::new("cobc")
        .arg("-x")
        .arg("-o")
        .arg(&exe)
        .args(&cobs)
        .output()
        .unwrap();
    assert!(
        c.status.success(),
        "{}: cobc failed:\n{}",
        p.display(),
        String::from_utf8_lossy(&c.stderr)
    );
    let r = Command::new(&exe).current_dir(&dir).stdin(std::process::Stdio::null()).output().unwrap();
    let mut s = String::from_utf8_lossy(&r.stdout).to_string();
    if !r.stderr.is_empty() {
        s.push_str("--- stderr\n");
        s.push_str(&String::from_utf8_lossy(&r.stderr));
    }
    let code = r.status.code().unwrap_or(-1);
    if code != 0 {
        s.push_str(&format!("--- exit {}\n", code));
    }
    let _ = std::fs::remove_dir_all(&dir);
    s
}

#[test]
fn programs_run() {
    let cobc = need("cobc");
    let mut n = 0;
    for dir in DIRS {
        for p in files(dir) {
            let out = p.with_extension("out");
            if !out.exists() {
                continue;
            }
            n += 1;
            if !cobc {
                cobolpp::translate_file(&p, &options(&p))
                    .unwrap_or_else(|e| panic!("{}: {:?}", p.display(), e));
                continue;
            }
            let got = run(&p);
            if std::env::var("COBOLPP_BLESS").is_ok() {
                std::fs::write(&out, &got).unwrap();
                continue;
            }
            let want = std::fs::read_to_string(&out).unwrap();
            assert_eq!(got, want, "{}", p.display());
        }
    }
    assert!(n >= 12, "only {} programs have .out files", n);
    if !cobc {
        skipped("cobc", &format!("compiling and running {} programs (translated them only)", n));
    }
}

/// Every `.cobpp` under tests/verify/ and examples/strict/ has the report of
/// `cobolpp verify -v` in its `.report`, and is run too: with the checks that
/// weren't proved it does what it does with all of them.
#[test]
fn verify_reports() {
    let reports: Vec<PathBuf> = files("tests/verify").into_iter().chain(files("examples/strict")).collect();
    if !need("z3") {
        skipped("z3", &format!("checking {} verify reports", reports.len()));
        return;
    }
    let cobc = need("cobc");
    for p in &reports {
        let p = p.as_path();
        let v = cobolpp::verify_file(&p, &options(&p), 10).unwrap_or_else(|e| panic!("{}: {:?}", p.display(), e));
        let got = v.report(true);
        // the solver's version and how much it was asked may change
        let got = format!("{}\n", got[..got.rfind(" (").unwrap()].trim_end());
        let out = p.with_extension("report");
        if std::env::var("COBOLPP_BLESS").is_ok() {
            std::fs::write(&out, &got).unwrap();
        } else {
            // versions of Z3 pick different values to show, so only that there are some counts
            let shown = |s: &str| -> Vec<String> {
                s.lines().map(|l| if l.starts_with("    ") { "    values".into() } else { l.to_string() }).collect()
            };
            assert_eq!(shown(&got), shown(&std::fs::read_to_string(&out).unwrap_or_default()), "{}", p.display());
        }
        if cobc {
            let mut o = options(p);
            o.lower.strict = true;
            let all = run_with(p, &o);
            o.lower.proved = v.proved();
            assert_eq!(all, run_with(p, &o), "{} without its proved checks", p.display());
        }
    }
    if !cobc {
        skipped("cobc", &format!("running {} verified programs without their proved checks", reports.len()));
    }
}

#[test]
fn errors_are_reported() {
    for p in files("tests/errors") {
        let want = std::fs::read_to_string(p.with_extension("err"))
            .unwrap_or_else(|_| panic!("{} has no .err", p.display()));
        let got = cobolpp::translate_file(&p, &options(&p))
            .err()
            .unwrap_or_else(|| panic!("{} translated", p.display()));
        let got = got.join("\n");
        for line in want.lines().filter(|l| !l.trim().is_empty()) {
            assert!(
                got.contains(line.trim()),
                "{}: want {:?} in\n{}",
                p.display(),
                line,
                got
            );
        }
    }
}

/// Translation is deterministic, and the output parses with cobfront without diagnostics.
#[test]
fn output_is_plain_cobol() {
    for dir in DIRS {
        for p in files(dir) {
            let a = cobolpp::translate_file(&p, &options(&p)).unwrap();
            let b = cobolpp::translate_file(&p, &options(&p)).unwrap();
            assert_eq!(a, b, "{}", p.display());
            let parsed = cobfront::parse_source(
                &a,
                "out.cob",
                &mut cobfront::MemLoader::default(),
                &Default::default(),
            );
            assert!(
                !parsed.has_errors(),
                "{}: {:?}",
                p.display(),
                parsed.render_diagnostics()
            );
        }
    }
}

#[test]
fn native_optimizations_are_opt_in_and_preserve_semantics() {
    let cobc = need("cobc");
    let mut n = 0;
    for dir in DIRS {
        for p in files(dir) {
            let out = p.with_extension("out");
            if !out.exists() {
                continue;
            }
            let mut opts = options(&p);
            let original = cobolpp::translate_file(&p, &opts).unwrap();
            opts.lower.native_arithmetic = true;
            opts.lower.inline_leaves = true;
            let optimized = cobolpp::translate_file(&p, &opts).unwrap();
            let parsed = cobfront::parse_source(&optimized, "optimized.cob",
                &mut cobfront::MemLoader::default(), &Default::default());
            assert!(!parsed.has_errors(), "{}: {:?}", p.display(), parsed.render_diagnostics());
            n += 1;
            if cobc {
                assert_eq!(std::fs::read_to_string(&out).unwrap(), run_with(&p, &opts),
                           "{} optimized", p.display());
            }
            // The coroutine compiler and strict verifier must remain untouched.
            if *dir == "examples/strict" || original.contains("CPP-T-PC") || original.contains("CPP-STRICT") {
                assert_eq!(original, optimized, "{} generated scheduler/strict code", p.display());
            }
        }
    }
    if !cobc {
        skipped("cobc", &format!("running {} programs translated with --native-arithmetic --inline-leaves", n));
    }
}

#[test]
fn native_arithmetic_lowering_respects_unsigned_and_aliasing() {
    let cobc = need("cobc");
    let p = Path::new("tests/optimization/native.cobpp");
    let mut opts = options(p);
    let original = cobolpp::translate_file(p, &opts).unwrap();
    opts.lower.native_arithmetic = true;
    let optimized = cobolpp::translate_file(p, &opts).unwrap();
    assert_ne!(original, optimized);
    assert!(optimized.contains("ADD 1 TO A"), "{}", optimized);
    assert!(optimized.contains("SUBTRACT 1 FROM A"), "{}", optimized);
    assert!(optimized.contains("COMPUTE U = (U - 1)"), "{}", optimized);
    assert!(optimized.contains("COMPUTE B = (B + 1)"), "{}", optimized);
    assert!(optimized.contains("COMPUTE DECIMAL-V"), "{}", optimized);
    assert!(optimized.contains("ON SIZE ERROR"), "{}", optimized);
    if cobc {
        assert_eq!(run(p), run_with(p, &opts));
        let loop_p = Path::new("tests/optimization/native-loop.cobpp");
        let want = run(loop_p);
        assert_eq!(want.trim(), "+0006000000");
        assert_eq!(want, run_with(loop_p, &opts));
    } else {
        skipped("cobc", "running tests/optimization/native.cobpp and native-loop.cobpp");
    }
}

#[test]
fn leaf_inlining_preserves_early_returns_fallthrough_and_ranges() {
    let cobc = need("cobc");
    let p = Path::new("tests/optimization/leaves.cobpp");
    let mut opts = options(p);
    let original = cobolpp::translate_file(p, &opts).unwrap();
    opts.lower.inline_leaves = true;
    let optimized = cobolpp::translate_file(p, &opts).unwrap();
    assert_ne!(original, optimized);
    assert!(!optimized.contains("PERFORM EARLY-LEAF"), "{}", optimized);
    assert!(!optimized.contains("PERFORM SIMPLE-LEAF"), "{}", optimized);
    assert!(optimized.contains("EXIT PERFORM"), "{}", optimized);
    assert!(optimized.contains("EARLY-LEAF."), "{}", optimized);
    assert!(optimized.contains("EXIT PARAGRAPH"), "{}", optimized);
    assert!(optimized.contains("PERFORM NESTED-EXIT"), "{}", optimized);
    assert!(optimized.contains("PERFORM MULTI-SENTENCE"), "{}", optimized);
    assert!(optimized.contains("PERFORM RANGE-A THRU RANGE-B"), "{}", optimized);
    if cobc {
        assert_eq!(run(p), run_with(p, &opts));
    } else {
        skipped("cobc", "running tests/optimization/leaves.cobpp");
    }
}
