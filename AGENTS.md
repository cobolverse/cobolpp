# Working on COBOL++

For a person or a coding agent picking up work here. [README.md](README.md) says what the language does,
[FEATURES.md](FEATURES.md) why, and [ROADMAP.md](ROADMAP.md) what to build next, as numbered tasks.

## Where things live

| Where | What |
|---|---|
| `src/desugar.rs` | COBOL++ syntax to COBOL plus markers, before parsing; ROUTINE, RAISE, modules, templates |
| `src/lower.rs` | markers to COBOL; the scheduler, channels, unions, interfaces, f-strings |
| `src/io.rs` | what happens when a file operation fails |
| `src/strict.rs`, `src/verify.rs`, `src/smt.rs` | the checks, their proofs, and the conversation with Z3 |
| `src/model.rs` | what a program's data looks like, for the strict checks and the verifier |
| `src/optimize.rs` | the optional passes |
| `src/lib.rs`, `src/main.rs` | the library's entry points, and the `cobolpp` command |
| `examples/` | programs that show each feature; a `.out` is what a run prints, a `.report` what `verify` says |
| `tests/programs/` | programs that test a feature, each with its `.out` (and `.with`, `.args` where needed) |
| `tests/errors/` | programs that must be refused, each with the message in its `.err` |
| `tests/verify/` | programs for `verify`, each with its `.report` |
| `tests/run.rs` | the test that runs all of the above |
| `tools/fuzz-verify.py` | random strict programs, to find a proof that GnuCOBOL contradicts |
| `site/` | the GitHub Pages site, which runs the translator as WebAssembly |

COBOL++ is built on [cobfront](https://github.com/cobolverse/cobfront), which reads, parses and prints the COBOL.

## Commands

```sh
apt install gnucobol3 z3       # and Rust, stable
cargo test                     # COBOLPP_BLESS=1 rewrites .out, .err and .report: read that diff
cargo build --release && tools/fuzz-verify.py --seeds 1-300 --seconds 60 --asserts 4
cargo run -q -- examples/ping-pong.cobpp      # show one translation
```

`cargo test` fails without `cobc` or `z3` and says what to install. `COBOLPP_SKIP_TOOLS=1 cargo test` checks only
translation and errors, and prints what it skipped: passing that way has compiled and proved nothing.

## Taking a task

Take the first task in [ROADMAP.md](ROADMAP.md) whose *needs* are done and that has no open pull request. One task,
one pull request.

A task is done when:

- it has a program that works in `examples/` or `tests/programs/` (with `.out`), one that is refused in
  `tests/errors/` (with `.err`) for every new error message, and a `.report` if `verify` has to know about it;
- a bug fix has a test that failed before it;
- `verify` models the new construct, or refuses the program and says why. **A false proof is the worst bug this
  project can have.** After a change to `verify.rs` or `strict.rs`, teach `tools/fuzz-verify.py` the construct, then
  plant a mistake in the model and see that the fuzzer catches it;
- programs that don't use it translate to exactly the same COBOL as before, unless the task says otherwise;
- `README.md`, `FEATURES.md` and the table in `ROADMAP.md` are right, and the pull request says what wasn't checked.

Most language tasks change `desugar.rs` and `lower.rs`, so two at once will conflict. Do them one after another, or
base the second pull request on the first one's branch and say so in it. The output stays plain COBOL: no C file and
no runtime library. A bug in another cobolverse tool is fixed there, not worked around here.

Sizes in the roadmap: **S** is one sitting, **M** a few, **L** needs a short design in the pull request before the code.
