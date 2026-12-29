use std::path::PathBuf;
use std::process::{exit, Command};

const USAGE: &str = "usage:
  cobolpp FILE.cobpp [-o OUT.cob] [-I DIR]... [--max-routines N] [--stack-depth N]
      translate to plain COBOL (stdout without -o)
  cobolpp run FILE.cobpp [-I DIR]... [-- cobc options]
      translate, compile with cobc -x and run; exits with the program's code
  cobolpp check FILE.cobpp
      report errors only
  cobolpp verify FILE.cobpp [--json] [--effort N] [-v] [-o OUT.cob]
      prove with Z3 that no check in the program can ever fail; exits with 0
      only when all are proved. -o: write COBOL without the proved checks
options:
  --strict         check every program, as if it said IS STRICT
  --leave-out      translate, run: leave out the checks that verify proves
  --effort N       how hard to try each proof (10)";

fn json(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 32 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// What came out, for a person or for a program. True when every check is proved.
fn report(v: &cobolpp::Verified, as_json: bool, verbose: bool) -> bool {
    use cobolpp::verify::Verdict::*;
    let mut n = [0usize; 4];
    let mut rows = vec![];
    for c in &v.checks {
        let (k, name, extra) = match &c.verdict {
            Proved => (0, "proved", String::new()),
            Fails(s) => (1, "fails", s.clone()),
            Open(s) => (2, "not proved", s.clone()),
            Unreached => (3, "never reached", String::new()),
        };
        n[k] += 1;
        rows.push((c, k, name, extra));
    }
    let all = n[1] == 0 && n[2] == 0 && v.stopped.is_none();
    if as_json {
        let list: Vec<String> = rows
            .iter()
            .map(|(c, _, name, extra)| {
                format!(
                    "    {{\"file\": {}, \"line\": {}, \"column\": {}, \"kind\": {}, \"check\": {}, \"result\": {}, \"when\": {}}}",
                    json(&c.file), c.check.pos.line, c.check.pos.col, json(c.check.kind),
                    json(&c.check.what), json(name), json(extra)
                )
            })
            .collect();
        let notes: Vec<String> = v.notes.iter().map(|x| json(x)).collect();
        println!(
            "{{\n  \"proved\": {}, \"fails\": {}, \"not_proved\": {}, \"never_reached\": {},\n  \"solver\": {}, \"questions\": {},\n  \"stopped\": {},\n  \"checks\": [\n{}\n  ],\n  \"not_checked\": [{}]\n}}",
            n[0], n[1], n[2], n[3], json(&v.solver), v.queries,
            v.stopped.as_ref().map(|s| json(s)).unwrap_or("null".into()), list.join(",\n"), notes.join(", ")
        );
        return all;
    }
    for (c, k, _, extra) in &rows {
        if verbose || matches!(k, 1 | 2) {
            let said = ["ruled out", "happens", "not ruled out", "never reached"][*k];
            println!("{}:{}: {}: {}{}{}", c.file, c.check.pos.line, said, c.check.what, if extra.is_empty() { "" } else { "\n    " }, extra);
        }
    }
    for x in &v.notes {
        println!("{}", x);
    }
    if let Some(s) = &v.stopped {
        println!("{}\nnothing counts as proved, because the rest of the program was not analysed", s);
    }
    println!(
        "{} checks: {} proved, {} fail, {} not proved, {} never reached ({}, {} questions)",
        rows.len(), n[0], n[1], n[2], n[3], v.solver, v.queries
    );
    all
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args[0] == "-h" || args[0] == "--help" {
        println!("{}", USAGE);
        return;
    }
    let mode = match args[0].as_str() {
        "run" | "check" | "translate" | "verify" => args.remove(0),
        _ => "translate".to_string(),
    };
    let mut opts = cobolpp::Options::default();
    let mut file = None;
    let mut out = None;
    let mut cobc_extra = vec![];
    let (mut as_json, mut verbose, mut leave_out, mut effort) = (false, false, false, 10);
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let mut val = || {
            i += 1;
            args.get(i).cloned().unwrap_or_else(|| {
                eprintln!("{} needs a value", a);
                exit(64)
            })
        };
        match a.as_str() {
            "-o" => out = Some(val()),
            "-I" => opts.include_dirs.push(PathBuf::from(val())),
            "--strict" => opts.lower.strict = true,
"--json" => as_json = true,
            "-v" => verbose = true,
            "--leave-out" => leave_out = true,
            "--effort" => effort = val().parse().unwrap_or(10),
            "--max-routines" => opts.lower.max_routines = val().parse().unwrap_or(64),
            "--stack-depth" => opts.lower.stack_depth = val().parse().unwrap_or(32),
            "--" => {
                cobc_extra = args[i + 1..].to_vec();
                break;
            }
            _ if file.is_none() => file = Some(PathBuf::from(a)),
            _ => {
                eprintln!("unexpected argument {}\n{}", a, USAGE);
                exit(64);
            }
        }
        i += 1;
    }
    let Some(file) = file else {
        eprintln!("{}", USAGE);
        exit(64)
    };
    let mut code = 0;
    if mode == "verify" || leave_out {
        let v = cobolpp::verify_file(&file, &opts, effort).unwrap_or_else(|es| {
            es.iter().for_each(|e| eprintln!("{}", e));
            exit(1)
        });
        opts.lower.proved = v.proved();
        opts.lower.strict = true;
        if mode == "verify" {
            code = if report(&v, as_json, verbose) { 0 } else { 1 };
            if out.is_none() {
                exit(code);
            }
        }
    }
    let text = match cobolpp::translate_file(&file, &opts) {
        Ok(t) => t,
        Err(es) => {
            for e in es {
                eprintln!("{}", e);
            }
            exit(1)
        }
    };
    match mode.as_str() {
        "check" => {}
        "translate" | "verify" => match out {
            Some(o) => std::fs::write(&o, text).unwrap_or_else(|e| {
                eprintln!("{}: {}", o, e);
                exit(1)
            }),
            None => print!("{}", text),
        }
        _ => {
            let dir = std::env::temp_dir().join(format!("cobolpp-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            let stem = file.file_stem().unwrap().to_string_lossy().to_string();
            let cob = dir.join(format!("{}.cob", stem));
            let exe = dir.join(&stem);
            std::fs::write(&cob, text).unwrap();
            let st = Command::new("cobc")
                .arg("-x")
                .arg("-o")
                .arg(&exe)
                .args(&cobc_extra)
                .arg(&cob)
                .status();
            match st {
                Ok(s) if s.success() => {}
                Ok(_) => {
                    eprintln!("cobc failed on {}", cob.display());
                    exit(1)
                }
                Err(e) => {
                    eprintln!("cobc: {}", e);
                    exit(1)
                }
            }
            let code = Command::new(&exe)
                .status()
                .map(|s| s.code().unwrap_or(1))
                .unwrap_or(1);
            let _ = std::fs::remove_dir_all(&dir);
            exit(code);
        }
    }
    exit(code);
}
