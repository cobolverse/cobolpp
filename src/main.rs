use std::path::PathBuf;
use std::process::{exit, Command};

const USAGE: &str = "usage:
  cobolpp FILE.cobpp [-o OUT.cob] [-I DIR]... [--max-routines N] [--stack-depth N]
      translate to plain COBOL (stdout without -o)
  cobolpp run FILE.cobpp [-I DIR]... [-- cobc options]
      translate, compile with cobc -x and run; exits with the program's code
  cobolpp check FILE.cobpp
      report errors only";

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args[0] == "-h" || args[0] == "--help" {
        println!("{}", USAGE);
        return;
    }
    let mode = match args[0].as_str() {
        "run" | "check" | "translate" => args.remove(0),
        _ => "translate".to_string(),
    };
    let mut opts = cobolpp::Options::default();
    let mut file = None;
    let mut out = None;
    let mut cobc_extra = vec![];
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
        "translate" => match out {
            Some(o) => std::fs::write(&o, text).unwrap_or_else(|e| {
                eprintln!("{}: {}", o, e);
                exit(1)
            }),
            None => print!("{}", text),
        },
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
}
