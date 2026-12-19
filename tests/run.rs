//! Every `.cobpp` under examples/ and tests/programs/ that has a `.out` next
//! to it is translated, compiled with cobc and run; its stdout, stderr and
//! exit code must match the `.out`. Without cobc on PATH, only translation is
//! checked. Every `.cobpp` under tests/errors/ must be refused with the
//! message in its `.err`.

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

fn have_cobc() -> bool {
    Command::new("cobc")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

/// stdout, then stderr and the exit code when there are any.
pub fn run(p: &Path) -> String {
    let cob = cobolpp::translate_file(p, &options(p))
        .unwrap_or_else(|e| panic!("{}: {:?}", p.display(), e));
    let dir = std::env::temp_dir().join(format!(
        "cobolpp-test-{}-{}",
        std::process::id(),
        p.file_stem().unwrap().to_string_lossy()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("prog.cob");
    let exe = dir.join("prog");
    std::fs::write(&src, &cob).unwrap();
    let c = Command::new("cobc")
        .arg("-x")
        .arg("-o")
        .arg(&exe)
        .arg(&src)
        .output()
        .unwrap();
    assert!(
        c.status.success(),
        "{}: cobc failed:\n{}",
        p.display(),
        String::from_utf8_lossy(&c.stderr)
    );
    let r = Command::new(&exe).output().unwrap();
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
    let cobc = have_cobc();
    let mut n = 0;
    for dir in ["examples", "tests/programs"] {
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
    assert!(n >= 8, "only {} programs have .out files", n);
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
    for dir in ["examples", "tests/programs"] {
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
