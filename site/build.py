#!/usr/bin/env python3
"""Build the GitHub Pages site: python3 site/build.py [--out _site]

Compiles cobolpp itself to WebAssembly (site/wasm) and copies the page. The programs are
examples/, and their output is the .out file `cargo test` compares with a real run.
Needs Rust with the wasm32-unknown-unknown target.
"""
import argparse
import json
import pathlib
import shutil
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
PAGE = ["index.html", "kit.css", "theme.css", "kit.js", "app.js", "fonts"]
PROGRAMS = [("producer-consumer", "Producer and consumer"), ("select", "SELECT"), ("fan-out", "Four workers"),
            ("deadlock", "Deadlock"), ("shapes", "Tagged unions and MATCH"), ("generics/orders", "Generic stack and queue")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="_site")
    out = pathlib.Path(ap.parse_args().out)
    shutil.rmtree(out, ignore_errors=True)
    (out / "data").mkdir(parents=True)
    for name in PAGE:
        (shutil.copytree if (HERE / name).is_dir() else shutil.copy)(HERE / name, out / name)

    subprocess.run(["cargo", "build", "--release", "--target", "wasm32-unknown-unknown",
                    "--manifest-path", HERE / "wasm/Cargo.toml"], check=True)
    shutil.copy(HERE / "wasm/target/wasm32-unknown-unknown/release/cobolpp_web.wasm", out / "cobolpp.wasm")

    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    programs = []
    for name, title in PROGRAMS:
        path = ROOT / "examples" / f"{name}.cobpp"
        books = {p.stem.upper(): p.read_text() for p in path.parent.glob("*.cpy")} if "/" in name else {}
        programs.append({"title": title, "file": path.name, "source": path.read_text(), "copybooks": books,
                         "output": path.with_suffix(".out").read_text()})
    (out / "data/site.json").write_text(json.dumps({"commit": commit, "programs": programs}))
    print(f"built {out}")


if __name__ == "__main__":
    main()
