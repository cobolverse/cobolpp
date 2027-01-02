# Roadmap

What to build next in COBOL++, in order, as tasks that a person or a coding agent can pick up one at a time.
[FEATURES.md](FEATURES.md) says why each language feature suits COBOL; this page says what to do.
Written on 2 January 2027 against `b517f8a`. Where it says *tried*, a program was run on that commit with GnuCOBOL 3.1.2.

**The goal:** concurrency like Go's, safety like Rust's, and COBOL's exact decimal arithmetic, in a language whose
output is still COBOL that you can read. Three bets carry it:

1. **Cleanup and structured concurrency** (tasks 6 to 9): nothing is left open and no task is forgotten.
2. **Proofs across programs** (10 to 14): a contract on a CALL counts for as much as one on a paragraph.
3. **Safe transactions** (15 to 19): SQL and files can't fail, or half succeed, unnoticed.

Before the bets come five small tasks that make what is already there keep its promises.

## Taking a task

Take the first task whose *needs* are done and that has no open pull request. One task, one pull request.

```sh
apt install gnucobol3 z3       # and Rust, stable
cargo test                     # COBOLPP_BLESS=1 rewrites .out, .err and .report: read that diff
cargo build --release && tools/fuzz-verify.py --seeds 1-300 --seconds 60 --asserts 4
```

Until task 4 is done, **`cargo test` passes without `cobc` and `z3`, having compiled and proved nothing.** Check that
both are installed before you believe it.

A task is done when:

- it has a program that works in `examples/` or `tests/programs/` (with `.out`), one that is refused in
  `tests/errors/` (with `.err`) for every new error message, and a `.report` if `verify` has to know about it;
- a bug fix has a test that failed before it;
- `verify` models the new construct, or refuses the program and says why. **A false proof is the worst bug this
  project can have.** After a change to `verify.rs` or `strict.rs`, teach `tools/fuzz-verify.py` the construct, then
  plant a mistake in the model and see that the fuzzer catches it;
- programs that don't use it translate to exactly the same COBOL as before, unless the task says otherwise;
- `README.md`, `FEATURES.md` and the table below are right, and the pull request says what wasn't checked.

Most language tasks change `desugar.rs` and `lower.rs`, so two at once will conflict. Do them one after another, or
base the second pull request on the first one's branch and say so in it. The output stays plain COBOL: no C file and
no runtime library. A bug in another cobolverse tool is fixed there, not worked around here.

| Where | What |
|---|---|
| `src/desugar.rs` | COBOL++ syntax to COBOL plus markers, before parsing; ROUTINE, RAISE, modules, templates |
| `src/lower.rs` | markers to COBOL; the scheduler, channels, unions, interfaces, f-strings |
| `src/io.rs` | what happens when a file operation fails |
| `src/strict.rs`, `src/verify.rs`, `src/smt.rs` | the checks, their proofs, and the conversation with Z3 |
| `src/optimize.rs` | the optional passes |

Sizes: **S** is one sitting, **M** a few, **L** needs a short design in the pull request before the code.

## The list

| # | Task | Size | Needs | State |
|---|---|---|---|---|
| | **First: keep today's promises** | | | |
| 1 | Each task has its own error | S | | done |
| 2 | `SELECT FAIR` | S | | done |
| 3 | A strict program can't lose cents | M | | open |
| 4 | Tests that can't pass by skipping, and an `AGENTS.md` | S | | open |
| 5 | Source maps and `check --json` | M | | open |
| | **Bet 1: cleanup and structured concurrency** | | | |
| 6 | `DEFER` | M | | open |
| 7 | `WHEN TIMEOUT`, and a test clock | M | | open |
| 8 | `TASKS ... END-TASKS` | L | 1, 6 | open |
| 9 | Run under other schedules | M | | open |
| | **Bet 2: proofs across programs** | | | |
| 10 | Contracts on interfaces and CALL | L | | open |
| 11 | Counterexamples become tests | M | | open |
| 12 | Record layouts that can't drift | M | | open |
| 13 | Allowed changes of a status field | M | | open |
| 14 | `PARSE` text into numbers | S | | open |
| | **Bet 3: safe transactions** | | | |
| 15 | `FOR EACH` record in a file | S | | open |
| 16 | `EXEC SQL ... OR RAISE` | M | cobfront | open |
| 17 | `WITH TRANSACTION` | M | 6, 16 | open |
| 18 | `OPTIONAL`, and SQL's NULL | M | 16 for NULL | open |
| 19 | Currencies and units | M | | open |
| | **Then** | | | [below](#then) |

## First: keep today's promises

### 1. Each task has its own error

The README lists this as a limit. *Tried:* two goroutines each perform a routine that raises, `YIELD` in their `ON ERROR`, then show `ERROR-TEXT`. Both
show the second one's: `task 1 sees: failure of 2`. `ERROR-TEXT`, `ERROR-STATUS` and the flag behind `ERROR-RAISED` are single items
([desugar.rs](src/desugar.rs), look for `CPP-FAILED`).

- In a program with goroutines, keep the three per task slot, as LOCAL-STORAGE already is. Without goroutines, change nothing.
- Done when that program shows each task its own error, also when a slot is used again by a later goroutine.

### 2. `SELECT FAIR`

*Tried:* with two channels that always have something, `SELECT` in a loop that yields took 1,000 values from the first and 0
from the second. Source order is documented, and it makes runs repeatable, so it stays the default.

- `SELECT FAIR` starts looking at the case after the one it took last time and wraps around. Keep that position per
  SELECT and per task. It is as repeatable as today's. No random choice.
- `WHEN OTHER` still means that no case was ready.
- Done when the program above gives each channel about half, and a SELECT with n cases that stay ready takes each once in n rounds.

### 3. A strict program can't lose cents

*Tried:* in a strict program, `COMPUTE B = A / 3` with A = 100 and B `PIC 9(5)V99` gives 33.33, and `MOVE B TO W` with W
`PIC 9(5)` gives 33. `verify` calls the first one proved and says nothing about the second. Strict checks digits lost on the left of the
decimal point only; for money, the right side is where they go missing.

- In a strict program, refuse in translation any arithmetic or numeric MOVE that can have more decimals than its target, unless it
  says what to do: `ROUNDED`, `ROUNDED MODE IS ...`, or `ROUNDED MODE IS TRUNCATION` for what COBOL does today. This looks at
  PICTUREs only, so it adds nothing to the verifier's model. The message names the decimals and shows the fix.
- This refuses strict programs that translate today, `examples/strict/pricing.cobpp` probably among them. Say so in the
  release notes and raise the minor version.
- Done when both statements above are refused, every rounding mode GnuCOBOL has is accepted and compared with it, and
  the examples say what they mean.

### 4. Tests that can't pass by skipping, and an `AGENTS.md`

- Without `cobc` or `z3`, `cargo test` fails and says what to install. `COBOLPP_SKIP_TOOLS=1` brings back the old behaviour and prints what was skipped.
- `AGENTS.md`, with a `CLAUDE.md` that includes it: where things live, the commands, and the rules under
  [Taking a task](#taking-a-task), moved there from here.

### 5. Source maps and `check --json`

`cobc`, a debugger and a profiler all talk about lines of the generated COBOL. Every statement already carries its `.cobpp` position.

- `--map FILE` writes, for each generated line, the file, line and column it came from, or the construct that made it (`scheduler`, `strict check`).
- `--lines` writes `#line 77 "prog.cobpp"` into the COBOL, and `cobolpp run` always does, so that `cobc`'s own errors name the `.cobpp` line. *Tried:*
  `cobc` follows it in free format, which is what cobolpp writes. See whether `cobc -g` and gdb follow it too.
- `check --json` gives errors the way `verify --json` gives checks: file, line, column, message.
- Done when a test walks every line of every translated example and finds it in the map.

## Bet 1: cleanup and structured concurrency

### 6. `DEFER`

```cobol
           OPEN INPUT CUSTOMER-FILE OR RAISE
           DEFER CLOSE CUSTOMER-FILE
```

- Runs when the ROUTINE ends: at its end, at GOBACK, and when an error leaves it (RAISE, OR RAISE). In main, at GOBACK and at its
  end. Last one first, and only those that were reached.
- Not at STOP RUN, nor at a panic: after a failed check the data can't be trusted, and GnuCOBOL closes the files itself.
  FEATURES.md promises it for panics; change that line.
- `DEFER statement` or `DEFER ... END-DEFER`. Not inside a loop, because storage is static, and nothing in it may wait or leave
  the routine. Each is an error in translation.
- If a deferred CLOSE fails, that is the routine's error, unless it already has one, which is kept. A lost write at CLOSE is a real error.
- `verify` follows deferred statements on every way out, before ENSURES is checked.
- `USING` from other languages is taken in COBOL. Leave a block form for later, if DEFER turns out not to be enough.
- Done when tests cover every way out, for a PERFORMed routine, a goroutine and main, and the fuzzer writes DEFERs.

### 7. `WHEN TIMEOUT`, and a test clock

```cobol
           SELECT
               WHEN RECEIVE REPLIES INTO REPLY   PERFORM HANDLE-REPLY
               WHEN TIMEOUT 5 SECONDS            PERFORM GIVE-UP
           END-SELECT
```

- Also `SLEEP n SECONDS`, for a goroutine only. Both take `MILLISECONDS`.
- The deadline is fixed when the SELECT starts. A case that is ready wins over a timeout that has passed.
- A task that sleeps isn't a deadlock. When only sleepers are left, the scheduler waits until the nearest deadline instead of polling.
- All of it reads one generated paragraph, `CPP-NOW`. *Tried on Linux:* `CALL "clock_gettime"` with clock 1 works from GnuCOBOL, and so does
  `CBL_GC_NANOSLEEP`. The number of the monotonic clock is the system's own (it isn't 1 on macOS), so `--clock linux|macos|wall`
  chooses, and `wall` is for the rest.
- `COBOLPP_CLOCK=test` at run time: sleeping moves the clock forward and takes no time. The tests use it.
- Done when timeouts of an hour are tested in no time, and one short test with the real clock passes in CI.

### 8. `TASKS ... END-TASKS`

```cobol
           TASKS
               GO ROUTINE FETCH-RATES
               GO ROUTINE FETCH-ORDERS USING TODAY
           END-TASKS
               ON ERROR DISPLAY F"stopped: {ERROR-TEXT}"
           END-ERROR
```

- `END-TASKS` waits for every goroutine started inside, so none outlives the block. That includes those they start.
- A goroutine in a group may RAISE, which is an error in translation today. The first error cancels the others and becomes the block's, to
  be handled with `ON ERROR` or passed on with `OR RAISE`.
- A cancelled task stops at the statement where it waits, or at its next one. Its DEFERs run. `CANCELLED` is a condition for a loop that wants to ask.
- Results come back through channels, as now. `GO ROUTINE` outside a group keeps its meaning.
- First write down, in the pull request: nested groups, an error while cancelling, a group in a goroutine, and leaving the block by GOBACK (refuse it).

### 9. Run under other schedules

Scheduling is always the same, so a program that only works in one order passes every test.

- `COBOLPP_SCHEDULE=n` at run time picks another legal order from seed n: which ready task runs next. The same number gives the same run.
- `cobolpp explore PROG --seeds 1-500` runs them, and reports each different output, deadlock or panic with its seed.
- Then a fuzzer for the scheduler, which has none: random programs whose output doesn't depend on the order, run under many seeds, and the same
  program written in Go as the reference.

## Bet 2: proofs across programs

### 10. Contracts on interfaces and CALL

Contracts already hold across PERFORM, and `verify` already forgets only what a CALL could change (*tried:* an item that isn't
passed stays known). What it can't do is learn anything from a CALL.

- An INTERFACE takes `REQUIRES`, `ENSURES` and `CHANGES` about its parameters. A parameter that isn't in CHANGES is read-only.
- `CALL ... AS SHAPE-API`: REQUIRES is checked before, ENSURES is known after, and only CHANGES is forgotten.
- A program that `IMPLEMENTS` it must prove or check the same contract, whoever calls it.
- **Say what the proof rests on.** The caller's report names each interface it relied on, and whether that program was verified too.
  `verify A.cobpp B.cobpp` does a set of programs together. For plain COBOL behind the interface, ENSURES is checked after the CALL.
- Two arguments that share storage break the proof: refuse them, or forget both.

### 11. Counterexamples become tests

- `cobolpp verify --tests DIR` writes one `.cobpp` and `.out` for each check that *can happen*, with the values that get there.
- For *not ruled out* the values may never occur. Write a test that starts the paragraph with them, run it, and keep it only if it fails as
  predicted. Say that it shows what the paragraph does, not what the program does.
- Done when the bug in `examples/strict/payroll.cobpp` comes out as a test that fails, and passes once the PICTURE is wide enough.

### 12. Record layouts that can't drift

```cobol
       01 CUSTOMER LAYOUT SIZE 46.
          05 CUST-ID    PIC 9(8)             AT 1.
          05 CUST-NAME  PIC X(32)            AT 9.
          05 BALANCE    PIC S9(9)V99 COMP-3  AT 41.
```

- A wrong size or position is an error in translation that gives the real one. Nothing is left in the output.
- `cobolpp layout PROG --lock` writes the layouts of its interfaces and file records to a file; `--check` compares, and says what moved.
- Byte order and the sign's place count too: COMP and COMP-5 are different layouts. cobls and cobsem already compute offsets. Compare with
  them in a test, and don't add a third set of rules if `size_of` can be shared through cobfront.

### 13. Allowed changes of a status field

```cobol
       01 ORDER-STATE PIC X VALUE "N".
          88 ENTERED   VALUE "N".
          88 PAID      VALUE "P" AFTER ENTERED.
          88 SHIPPED   VALUE "S" AFTER PAID.
          88 CANCELLED-ORDER VALUE "C" AFTER ENTERED, PAID.
```

Most business programs are about a status that moves through steps, and nothing says which moves are allowed. In a strict program, every change of
the item checks that it is one of these. `verify` proves it where it can, so "nothing ships unpaid" becomes something you can prove.

### 14. `PARSE` text into numbers

`PARSE WS-TEXT TO AMOUNT ON ERROR ... END-ERROR`, and `OR RAISE`. Spaces around it, a sign and a decimal point are fine; anything else,
too many digits or too many decimals is an error, and AMOUNT keeps its value. Afterwards `verify` knows that AMOUNT holds a number. This closes a gap that the
README admits: a MOVE of text to a number is neither proved nor checked. Once it is there, a strict program refuses that MOVE.

## Bet 3: safe transactions

### 15. `FOR EACH` record in a file

```cobol
           FOR EACH ORDER-REC IN ORDER-FILE
               ADD AMOUNT TO TOTAL
           END-FOR OR RAISE
```

Opens, reads to the end and closes. The end of the file ends the loop, any other failure is an error, and the file is closed either way, also at
EXIT PERFORM. Sequential files first. Cursors come with task 16.

### 16. `EXEC SQL ... OR RAISE`

- *Tried:* EXEC SQL in the PROCEDURE DIVISION passes through to the output. In WORKING-STORAGE (`INCLUDE SQLCA`, DECLARE SECTION) cobfront refuses it. Fix
  that in [cobfront](https://github.com/cobolverse/cobfront) first.
- cobolpp writes free format, so the pipeline is `cobolpp PROG.cobpp -o PROG.sqb`, then [cobsql](https://github.com/cobolverse/cobsql) with `--free`. Test the whole of it, on SQLite.
- `OR RAISE` and `ON ERROR` after END-EXEC look at SQLCODE: below 0 is an error. 100 is not; it needs `NOT FOUND`, as READ needs AT END. ERROR-STATUS
  is two characters today and SQLSTATE has five: add `ERROR-SQLSTATE` rather than widen it.
- A strict program stops at an SQL error that nothing looks at, as it does for files.
- Refuse an EXEC SQL that names an item COBOL++ has renamed (a routine's or a module's), until host variables are renamed too.

### 17. `WITH TRANSACTION`

`WITH TRANSACTION ... END-TRANSACTION OR RAISE`: COMMIT at the end, ROLLBACK when an error leaves it.

- GOBACK, STOP RUN, COMMIT and ROLLBACK inside are errors in translation, and so is waiting on a channel: cobsql has one connection, and another goroutine would
  write into this transaction. Nested ones are refused, not turned into savepoints.
- cobsql starts a transaction with the first statement, so a block that begins with work already pending must raise, or it would commit that too.
- A failed COMMIT is an error, and the result is unknown. Say so in the text. Never retry on your own.
- Files and screens aren't rolled back. The documentation says so first.
- Done when a test on SQLite breaks off at every statement in turn and finds all of the changes or none.

### 18. `OPTIONAL`, and SQL's NULL

`01 DUE-DATE OPTIONAL PIC 9(8).` is a tagged union of two: `MATCH DUE-DATE WHEN PRESENT ... WHEN MISSING ...`, `SET DUE-DATE TO MISSING`. Using
the value without asking is an error in a strict program. As a host variable it brings its own NULL indicator.
There is no `RESULT`: RETURNING with RAISE already is one.

### 19. Currencies and units

`01 PRICE PIC S9(9)V99 UNIT EUR.` Adding, comparing or moving between different units is an error in translation. Multiplying and dividing work
them out, so `UNIT USD PER EUR` times `UNIT EUR` is `USD`, and a plain number has no unit. They exist only in translation: no storage and no check at run
time. A MOVE through a group or a REDEFINES isn't seen; say so.

## Then

Not in order. Each becomes a task above, with a *done when*, before anyone starts it.

| | What | Why it waits |
|---|---|---|
| A | **cobol2rust as a second compiler in CI.** *Tried:* its machine back end already prints the same as GnuCOBOL for 17 of 21 examples and test programs. Left: OPEN OUTPUT (3 programs) and `RANGE-OF--K` in `perform-routine` | nothing: a good next task |
| B | ferrobol, cobasm and gcobol after it. *Tried:* ferrobol runs none of the 21 yet; it refuses edited pictures and `DISPLAY ... UPON SYSERR` | ferrobol |
| C | `.cobpp` in [cobpkg](https://github.com/cobolverse/cobpkg) and [corn](https://github.com/cobolverse/corn): build, test, bench and lock there, instead of a second package tool here | 5 |
| D | `.cobpp` in [cobls](https://github.com/cobolverse/cobls): errors, go to definition, completion, and the verifier's answers in the margin | 5 |
| E | [cobrewind](https://github.com/cobolverse/cobrewind) on `.cobpp` lines, with the task that ran | 5, and `--trace` in cobol2rust's machine back end |
| F | `verify` as a tool in [cobol-mcp](https://github.com/cobolverse/cobol-mcp), so that an agent can have its COBOL proved before it shows it to anyone | nothing |
| G | `cobolpp audit OLD.cbl`: run the strict checks and the verifier over ordinary COBOL and rank what can go wrong, without changing it | 3 |
| H | Bind a variant's fields in MATCH, `WHEN RECT (W, H)`: other names for the fields, not copies; in strict programs the only way to reach them | nothing |
| I | `CONST` items, given a value once. Parameters of a ROUTINE are copies already, and 10 makes a CALL's read-only | 10 |
| J | Bounded map, set and queue as templates with contracts, in [cobstd](https://github.com/cobolverse/cobstd), from the stack and queue in `examples/generics` | nothing |
| K | `SENSITIVE` items: refuse a card number in DISPLAY, an f-string or a print file unless it goes through `MASK` | nothing |
| L | `BALANCE READ-COUNT = WRITTEN + REJECTED`: control totals as a contract on a batch step, checked at its end and reported | 15 |
| M | Build profiles: `debug`, `strict`, `checked-release` (leave out what is proved), `fast`. None may drop a check that isn't proved without saying so | 3 |
| N | Scheduler events (queue depth, blocked tasks, latency) for [cobotel](https://github.com/cobolverse/cobotel) | 7; cobotel is experimental |
| O | A panic that also says which task and which routine, and who performed it | 1 |
| P | Batch steps with checkpoint and restart. First write one by hand with 6, 8, 15 and 17; only then decide whether it needs syntax | 8, 17 |
| Q | Keep proofs between runs, by the text of the question and Z3's version | a program that is slow to verify |
| R | Use proofs for speed beyond `--leave-out` | a measurement; see [issue 12](https://github.com/cobolverse/cobolpp/issues/12) |
| S | Prove that a channel isn't used after CLOSE, and that tasks can't deadlock. `verify` gives up on goroutines today | 9 finds most of it sooner |
| T | The smaller limits in the README: index names per goroutine, a module's channel operations from a ROUTINE, channel operations in AT END | someone who runs into one |
| U | Tables that grow. GnuCOBOL accepts `OCCURS DYNAMIC` with a warning that it isn't implemented, and ALLOCATE brings pointers, which the verifier can't follow | J covers most needs |

On R: `--inline-leaves` and `--native-arithmetic` made one loop about 50 times faster and a real HTTP server no faster at all
([pull request 13](https://github.com/cobolverse/cobolpp/pull/13)). Measure a whole program first.

Closures and `RESULT T` aren't planned.
