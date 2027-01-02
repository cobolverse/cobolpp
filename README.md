# COBOL++

**[cobolverse.github.io/cobolpp](https://cobolverse.github.io/cobolpp/)**: translate COBOL++ in the page.

Go's goroutines, channels, `select` and `defer`, tagged unions with an exhaustive `MATCH`, f-strings,
modules with private names, interfaces checked at CALL, generic copybooks, and strict programs with
contracts that a solver can prove, for COBOL. `cobolpp` translates COBOL++ to plain COBOL that GnuCOBOL compiles: no runtime library,
no C, no threads. It is built on [cobfront](https://github.com/cobolverse/cobfront), which reads the
source (COPY ... REPLACING included), parses the result and prints the output.

```cobol
       01 JOBS     CHANNEL CAPACITY 3 PIC 9(4).
       ...
           GO ROUTINE PRODUCER USING 10
           GO ROUTINE CONSUMER
           RECEIVE DONE-CH INTO TOTAL
           DISPLAY F"consumer is done, total {TOTAL}"
       ...
       ROUTINE CONSUMER.
       DATA DIVISION.
       LOCAL-STORAGE SECTION.
       01 JOB      PIC 9(4).
       01 FINISHED PIC X VALUE "N".
          88 NO-MORE-JOBS VALUE "Y".
       PROCEDURE DIVISION.
           PERFORM UNTIL NO-MORE-JOBS
               RECEIVE JOBS INTO JOB
                   ON CLOSED SET NO-MORE-JOBS TO TRUE
                   NOT ON CLOSED DISPLAY F"    consume {JOB}"
               END-RECEIVE
           END-PERFORM
           SEND SUM-UP TO DONE-CH.
       END ROUTINE CONSUMER.
```

The whole program is [examples/producer-consumer.cobpp](examples/producer-consumer.cobpp); next to
each example, its `.out` is what it prints.

## Using it

```
cargo install --git https://github.com/cobolverse/cobolpp
cobolpp prog.cobpp -o prog.cob        # translate; then cobc -x prog.cob
cobolpp run prog.cobpp                # translate, compile and run
cobolpp check prog.cobpp              # errors only
cobolpp verify prog.cobpp             # prove what it can about a strict program (needs z3)
```

`-I DIR` adds a copybook directory. `--max-routines N` (default 64, main included) and
`--stack-depth N` (default 32) size the scheduler's tables.

## Optional native optimizations (GnuCOBOL)

By default, COBOL++ still emits the original plain COBOL. Two independent,
opt-in passes are available for ordinary, non-strict, non-concurrent programs:

```sh
cobolpp program.cobpp --native-arithmetic --inline-leaves -o optimized.cob
cobc -x -O2 -fstatic-call optimized.cob -o optimized
```

- `--native-arithmetic` rewrites `COMPUTE X = X + n` and
  `COMPUTE X = X - n` into `ADD n TO X` / `SUBTRACT n FROM X` for
  uniquely named, non-aliased, signed scalar `BINARY-LONG` working-storage
  fields and nonnegative integer constants representable in 32 bits.
  GnuCOBOL can lower these ADD/SUBTRACT operations to native arithmetic
  instead of the decimal runtime. No data description is changed. Unsigned
  arithmetic, decimal/packed items, REDEFINES, arrays, ROUNDED, handlers and
  other expressions stay untouched. In particular, unsigned subtraction
  below zero has observably different COMPUTE and SUBTRACT results in
  GnuCOBOL 3.2.
- `--inline-leaves` expands small, nonrecursive, unique, single-sentence
  PERFORM-once paragraphs inside a one-iteration inline PERFORM. An outer
  EXIT PARAGRAPH becomes EXIT PERFORM at the same scope; exits inside
  nested loops, calls, transfers, THRU calls, multiple sentences, exception
  handlers and ambiguous names are excluded. The original paragraph
  remains for fall-through/ranges. The pass is bounded to 48 statements
  per eligible leaf and 256 expanded statements per program.

Neither pass runs in strict programs, the coroutine scheduler, debugger
mode, or the guarded COBOL++ constructs. Use the flags independently and
benchmark the actual workload. The synthetic
[`tests/optimization/native-loop.cobpp`](tests/optimization/native-loop.cobpp)
is one reproducer: compare `cobc -C -O2` emitted C with the flag off and on.
The regression suite also checks the signed overflow boundaries, unsigned
underflow, aliasing, early paragraph returns, fall-through and PERFORM THRU.

For the compiler performance laboratory, see
[cobol-bench](https://github.com/cobolverse/cobol-bench). Compare compiler
revisions with clean paired repetitions before drawing a speed conclusion;
profile-guided/LTO flags are separate GnuCOBOL/GCC build experiments, not
enabled by these two passes.

## Concurrency

| COBOL++ | Go |
|---|---|
| `01 C CHANNEL PIC 9(4).` | `c := make(chan int)` (unbuffered) |
| `01 C CHANNEL CAPACITY 8 PIC X(20).` | `c := make(chan string, 8)` |
| `ROUTINE W. ... END ROUTINE W.` with its own `LOCAL-STORAGE` and `PROCEDURE DIVISION USING` | `func w(id int) { ... }` |
| `GO ROUTINE W USING 3` | `go w(3)` |
| `SEND X + 1 TO C` | `c <- x + 1` |
| `RECEIVE C INTO X ON CLOSED ... NOT ON CLOSED ... END-RECEIVE` | `x, ok := <-c` |
| `CLOSE C` | `close(c)` |
| `SELECT WHEN RECEIVE A INTO X ... WHEN SEND Y TO B ... WHEN OTHER ... END-SELECT` | `select { case x = <-a: ... case b <- y: ... default: ... }` |
| `SELECT FAIR WHEN ... END-SELECT` | (the same, taking turns between ready cases) |
| `01 WG WAIT-GROUP.`, `ADD 1 TO WG`, `SUBTRACT 1 FROM WG`, `WAIT WG` | `sync.WaitGroup` |
| `WAIT UNTIL condition` | (a loop on `runtime.Gosched()`) |
| `YIELD` | `runtime.Gosched()` |

It behaves like Go where it can:

- **Each goroutine has its own locals.** A routine's LOCAL-STORAGE (VALUE clauses included) is
  fresh for every `GO ROUTINE`; `WORKING-STORAGE` is shared, as package variables are in Go.
- **Unbuffered channels hand off.** A send on a channel with no CAPACITY completes when a receiver
  is waiting for it.
- **When main ends, the program ends**, whatever the other goroutines are doing.
- **Deadlock is reported, not hung on.** When every goroutine is waiting and nothing can change,
  the program prints `fatal error: all goroutines are asleep - deadlock!` and stops with return
  code 2 ([examples/deadlock.cobpp](examples/deadlock.cobpp)).
- **Panics are Go's.** `panic: send on closed channel`, `panic: close of closed channel`, return code 2.
- Receiving from a closed channel gives the buffered values first, then the zero value
  (`INITIALIZE`) and the ON CLOSED phrase.
- **`SELECT` is repeatable; `SELECT FAIR` also takes turns.** `SELECT` takes the first ready case
  in source order, so a case that is always ready can starve the ones after it. `SELECT FAIR` starts
  looking at the case after the one it took last time and wraps around, so n cases that stay ready
  are each taken once in n rounds. Each `SELECT FAIR` keeps that place per task, a new goroutine
  starts at the first case, and there is no random choice, so runs still repeat exactly. Go picks at
  random instead ([tests/programs/select-fair.cobpp](tests/programs/select-fair.cobpp)).

The examples: [producer-consumer](examples/producer-consumer.cobpp),
[fan-out](examples/fan-out.cobpp) (four workers, a wait group and a closer routine),
[ping-pong](examples/ping-pong.cobpp) (unbuffered), [select](examples/select.cobpp) (several
channels, and `WHEN OTHER` as a non-blocking poll), [deadlock](examples/deadlock.cobpp).

### How it compiles

GnuCOBOL's runtime is not thread-safe, so there are no threads. Each program gets a small
cooperative scheduler, written in COBOL, and every task (main and each goroutine) becomes a state
machine inside the one PROCEDURE DIVISION:

- Code that can block (a channel operation, `YIELD`, `WAIT`, or a PERFORM of a paragraph that can)
  is flattened into numbered paragraphs joined by `GO TO`. IF, EVALUATE, inline PERFORM (TIMES,
  UNTIL, VARYING ... AFTER, WITH TEST AFTER, FOREVER), out-of-line PERFORM ... THRU, GO TO [DEPENDING
  ON], EXIT PERFORM [CYCLE], EXIT PARAGRAPH, EXIT SECTION and NEXT SENTENCE all keep their meaning.
  A task's resume point is in `CPP-T-PC`, and a per-task return stack stands in for PERFORM's.
- Code that can't block is not touched. Those paragraphs are printed again as they were, and the
  state machine PERFORMs them.
- A routine's LOCAL-STORAGE becomes a table with a row per task slot, and every reference to a local
  is rewritten to `ROUTINE--NAME (CPP-SELF)`.
- A blocked task notes the scheduler's epoch, which every real change (a send, a receive, a close,
  a spawn, an exit, a yield) moves on. The scheduler retries a blocked task only once the epoch has
  moved; when every live task is blocked on the current epoch, that is a deadlock.

`cobolpp prog.cobpp` shows the result; it is meant to be read.

## Paragraphs with their own data

A paragraph shares every item with the whole program. A `ROUTINE` that you `PERFORM` doesn't:

```cobol
           PERFORM DISCOUNTED USING PRICE 15 RETURNING NET
           ...
       ROUTINE DISCOUNTED.
       DATA DIVISION.
       LOCAL-STORAGE SECTION.
       01 PRICE        PIC 9(5)V99.
       01 PERCENT      PIC 9(3).
       01 NET          PIC 9(5)V99.
       01 OFF          PIC 9(5)V99.
       PROCEDURE DIVISION USING PRICE PERCENT RETURNING NET.
           COMPUTE OFF = PRICE * PERCENT / 100
           SUBTRACT OFF FROM PRICE GIVING NET.
       END ROUTINE DISCOUNTED.
```

- Values go in and results come out by MOVE (so a `PIC 9(3)` can be passed to a `PIC 9(5)V99`, and strict
  programs check it). An argument is a literal, an item, a FUNCTION or an expression in parentheses.
  `RETURNING` can give several results.
- Its names are its own, and its items get their VALUEs again at every PERFORM.
- It can read the program's data but not change it, unless it says so with `CHANGES TOTAL`. Anything
  else, also in paragraphs that it performs, is an error in translation.
- `GOBACK` goes back to the PERFORM. The routine ends where its first paragraph starts, so it never
  runs on into it; its paragraphs are its own, for its own PERFORMs. GO TO isn't allowed.
- It becomes a paragraph `DISCOUNTED` and items like `DISCOUNTED--NET`; there is no CALL.
- It can't perform itself, directly or through others, because its data exists once. It can't wait on
  channels either; that is what `GO ROUTINE` is for, and one ROUTINE can't be used both ways.

With contracts, `cobolpp verify` proves a routine once, for every caller: see
[examples/strict/pricing.cobpp](examples/strict/pricing.cobpp).

## Errors that can't be ignored

In COBOL a failed OPEN or READ sets a FILE STATUS and the program goes on. Every statement needs an IF
after it, and nothing says when one is missing. COBOL++ has two short ways to deal with it:

```cobol
           OPEN INPUT ORDER-FILE OR RAISE
           READ ORDER-FILE
               AT END SET NO-MORE TO TRUE
           END-READ OR RAISE
           ...
           PERFORM TOTAL-OF USING 100 RETURNING TOTAL
               ON ERROR DISPLAY F"{ERROR-TEXT}, status {ERROR-STATUS}"
               NOT ON ERROR DISPLAY TOTAL
           END-ERROR
```

- `OR RAISE` goes after OPEN, CLOSE, READ, WRITE, REWRITE, DELETE or START. In a ROUTINE that is PERFORMed,
  a failure leaves the routine and goes to whoever performed it. In the program's own paragraphs it prints
  `error: OPEN ORDER-FILE failed at line 60, status 35` and stops with return code 2.
- `RAISE "no such account"` raises an error of your own; its ERROR-STATUS is spaces.
- `ON ERROR ... NOT ON ERROR ... END-ERROR` handles it on the spot.
- `ERROR-TEXT`, `ERROR-STATUS` and `ERROR-RAISED` belong to the task that raised the error: a goroutine that waits in its
  `ON ERROR` still finds its own there, and a new goroutine starts with none.
- Performing a routine that can raise an error without `OR RAISE` or `ON ERROR` is an error in translation, so
  nobody forgets. The results (RETURNING) are only given back when there was no error.
- What AT END and INVALID KEY are there for isn't an error; without AT END, the end of the file is one.
- A file without FILE STATUS gets one if it needs it. Then a statement on it that nothing looks at stops the program.

A strict program stops at every file operation that fails when nothing looks at it:
`panic: strict-io.cobpp:36: OPEN GONE failed, and nothing handles it (GS is 35)`. It counts as looked at if it
has `OR RAISE` or `ON ERROR`, if the next statement is an IF or EVALUATE on the FILE STATUS, or if it ends a loop whose UNTIL is
about it. `cobolpp verify` lists the ones that are left. With DECLARATIVES, that is left to them.

An ENSURES also has to hold when a routine ends with an error; `ENSURES ERROR-RAISED OR ...` leaves that case out.
See [examples/strict/orders.cobpp](examples/strict/orders.cobpp).

## Cleaning up with DEFER

A program that leaves a routine early by GOBACK or an error forgets the CLOSE at its end. `DEFER` puts the CLOSE
next to the OPEN, and it runs on every way out:

```cobol
           OPEN INPUT CUSTOMER-FILE OR RAISE
           DEFER CLOSE CUSTOMER-FILE
           DEFER
               DISPLAY F"{COUNTED} customers"
               SUBTRACT 1 FROM WORKERS
           END-DEFER
```

- What was deferred runs when a ROUTINE ends: at its end, at GOBACK, and, in one that is PERFORMed, when an error
  leaves it (RAISE, OR RAISE) or EXIT PARAGRAPH does. In the main program, at GOBACK and at its end.
- Last one first, and only those that were reached: a DEFER inside an IF that wasn't taken doesn't run.
- Not at STOP RUN, nor at a panic: after a failed check the data can't be trusted, and GnuCOBOL closes the files itself.
- `DEFER statement`, or `DEFER ... END-DEFER` for several, or for one with its own phrases (`ON SIZE ERROR`, `END-IF`).
- A DEFER goes in the first paragraph of the routine or the program, and not inside a loop, so that it is reached
  once at most. What it holds can't wait (SEND, RECEIVE, SELECT, YIELD, WAIT, or a PERFORM of a paragraph that does)
  or leave (GOBACK, EXIT PARAGRAPH, GO TO, RAISE, STOP RUN). Each is an error in translation.
- A deferred CLOSE of a file that fails is the routine's error, unless it already has one, which is kept: a lost
  write at CLOSE is a real error. So a PERFORMed ROUTINE with one needs `OR RAISE` or `ON ERROR`. In the main program
  and in a goroutine, where nobody can be given it, it prints `error: ...` and stops with return code 2.
  `DEFER CLOSE JOBS` of a channel is Go's `defer close(jobs)`.
- Each goroutine has its own: what one reached says nothing about another one of the same ROUTINE.
- `cobolpp verify` follows what was deferred on every way out, before it checks ENSURES.

It becomes a flag for each DEFER, set where the DEFER stands, and a paragraph that runs those that are set, which every
way out performs first. See [tests/programs/defer.cobpp](tests/programs/defer.cobpp) and
[tests/programs/defer-go.cobpp](tests/programs/defer-go.cobpp).

## Tagged unions and MATCH

```cobol
       01 SHAPE.
          05 SHAPE-KIND PIC X.
          05 SHAPE-DATA UNION TAGGED BY SHAPE-KIND.
             10 CIRCLE WHEN "C".
                15 RADIUS PIC 9(3).
             10 RECT WHEN "R".
                15 RECT-W PIC 9(3).
                15 RECT-H PIC 9(3).
       ...
           SET SHAPE-DATA TO RECT
           ...
           MATCH SHAPE-DATA
               WHEN CIRCLE  COMPUTE AREA-OUT = 3.14159 * RADIUS * RADIUS
               WHEN RECT    COMPUTE AREA-OUT = RECT-W * RECT-H
           END-MATCH
```

The variants share storage (the largest comes first, the others REDEFINE it) and the tag field gets
a level-88 per variant. `SET union TO variant` sets the tag and INITIALIZEs the variant. `MATCH` is
an EVALUATE that must cover every variant, or say `WHEN OTHER`: leave one out and translation stops
with `MATCH SHAPE-DATA is not exhaustive: no WHEN for TRIANGLE`. It works the same on any item with
level-88 conditions, and a value no WHEN covers at run time stops the program with
`panic: MATCH TRAFFIC: no case for BLUE`. See [examples/shapes.cobpp](examples/shapes.cobpp).

## f-strings

`F"..."` can stand wherever an alphanumeric literal can in the PROCEDURE DIVISION:

```cobol
           DISPLAY F"worker {ID} handled {HANDLED} jobs"
           MOVE F"{RECT-W}x{RECT-H}, {AREA:$$$,$$9.99}" TO LINE-OUT
```

A numeric hole is shown without leading zeros (`-12.50`, not `0001250`), an alphanumeric one without
trailing spaces, and `{X:picture}` formats with an edit picture of your own. `{{` and `}}` are
braces. Holes hold data names (qualified, subscripted or reference-modified), not expressions.
The result is `FUNCTION CONCATENATE` of the pieces.

## Modules and namespaces

```cobol
           PERFORM ADD-LINE IN BILLING
           DISPLAY F"billing total {TOTAL IN BILLING}"
       ...
       MODULE BILLING EXPORTS TOTAL, ADD-LINE.
       DATA DIVISION.
       WORKING-STORAGE SECTION.
       01 TOTAL    PIC 9(7)V99 VALUE 0.
       01 SUBTOTAL PIC 9(7)V99.
       PROCEDURE DIVISION.
       ADD-LINE.
           COMPUTE SUBTOTAL = QTY * PRICE
           ADD SUBTOTAL TO TOTAL.
       END MODULE BILLING.
```

A MODULE has its own WORKING-STORAGE and paragraphs. Inside it, its names need no prefix, so two
modules can both have a TOTAL and an ADD-LINE. Outside, COBOL's own qualifier reaches them:
`TOTAL IN BILLING`, `LINES OF COUNTS IN BILLING`, `PERFORM ADD-LINE IN BILLING`. Only what the module
EXPORTS can be reached from outside (a group exports everything under it); anything else stops
translation with `SUBTOTAL is private to MODULE BILLING`. Module code sees the program's own
WORKING-STORAGE. Behind it, each name becomes `BILLING--TOTAL`. See
[examples/modules.cobpp](examples/modules.cobpp).

## Interfaces

An interface is a copybook that names the parameters a family of programs takes:

```cobol
      *> shape-api.cpy
       INTERFACE SHAPE-API.
       01 SHAPE-IN.
          05 DIM-A    PIC 9(3).
          05 DIM-B    PIC 9(3).
       01 AREA-OUT    PIC 9(7)V99.
       END INTERFACE.
```

A program that implements it says so, and cobolpp checks that its `PROCEDURE DIVISION USING` matches
the interface's records in number and layout:

```cobol
       PROGRAM-ID. CIRCLE IMPLEMENTS SHAPE-API.
       ...
       LINKAGE SECTION.
       COPY "shape-api.cpy".
       PROCEDURE DIVISION USING SHAPE-IN AREA-OUT.
```

A caller names the interface on the CALL, and every argument is checked against it, even when the
program to call is only known at run time:

```cobol
           CALL PROG-NAME AS SHAPE-API USING MY-DIMS RESULT
      *> error: CALL ... AS SHAPE-API: item 1 (MY-DIMS) is a group of 7 bytes,
      *>        the interface's SHAPE-IN is a group of 6 bytes
```

Layouts compare by storage (PICTURE, USAGE, OCCURS, nesting), not by name, so a caller can pass its
own records. See [examples/interfaces](examples/interfaces).

## Generic copybooks

A template copybook starts with `TEMPLATE`, and `:T:` in it stands for the record it is
instantiated with:

```cobol
      *> stack.cpy
       TEMPLATE STACK.
       DEFAULT :CAPACITY: 100.
       01 :NAME:.
          05 :NAME:-SIZE  PIC 9(8) COMP-5 VALUE 0.
             88 :NAME:-EMPTY VALUE 0.
          05 :NAME:-SLOT OCCURS :CAPACITY:.
             10 :NAME:-ITEM LIKE :T:.
       PROCEDURE.
       :NAME:-PUSH.
           ADD 1 TO :NAME:-SIZE
           MOVE :T: TO :NAME:-ITEM (:NAME:-SIZE).
       :NAME:-POP.
           MOVE :NAME:-ITEM (:NAME:-SIZE) TO :T:
           SUBTRACT 1 FROM :NAME:-SIZE.
       END TEMPLATE.
```

```cobol
       COPY STACK OF WS-ORDER.
       COPY QUEUE OF WS-ORDER
            REPLACING ==:NAME:== BY ==BACKLOG== ==:CAPACITY:== BY ==3==.
       ...
           PERFORM WS-ORDER-STACK-PUSH
           PERFORM BACKLOG-TAKE
```

`COPY STACK OF WS-ORDER` is ordinary COBOL syntax (copybook STACK from library WS-ORDER), so
nothing new is needed to write it. Everything REPLACING does still works; on top of it:

- `:T:` is the record after OF, and `:NAME:` defaults to `<record>-<template>` (`WS-ORDER-STACK`).
- `DEFAULT :P: value.` gives any other placeholder a default; one with neither a value nor a
  default stops translation.
- The part after `PROCEDURE.` becomes paragraphs at the end of the program, so a template brings
  its operations with it, specialised to the type.
- `LIKE record` in any data entry copies the record's layout (its PICTURE and USAGE, or its
  subordinate entries as FILLER), so the element type is declared once.

See [examples/generics](examples/generics) (a stack and a queue, each used for two types).

## Strict programs and contracts

COBOL's weak spot is what it doesn't say: `MOVE 1234 TO A-PIC-99` keeps 34, `ADD` drops the high
digit, a subscript past the table reads whatever is next to it, and the program ends with return
code 0. `IS STRICT` turns those into a stop:

```cobol
       PROGRAM-ID. PAYROLL IS STRICT.
```
```
panic: payroll.cobpp:20: TOTAL PIC 9(5)V99 can't hold the result
```

A strict program checks, at the statement where it happens and with return code 2:

- arithmetic whose result doesn't fit its item, or is negative in an item without a sign (unless you wrote
  ON SIZE ERROR), and division by zero;
- a numeric MOVE that loses digits before the decimal point or the sign, and a text MOVE that cuts off text;
- subscripts, reference modification and OCCURS DEPENDING ON;
- numeric items that don't hold a number when they are used;
- fields of a tagged union's variant when the tag says another one;
- STRING and UNSTRING without ON OVERFLOW that overflow;
- file operations that fail when nothing looks at it ([above](#errors-that-cant-be-ignored)).

Items without a VALUE start as zeros or spaces. Statements whose result depends on the order the
compiler works in, such as `ADD A TO A B`, are refused. `cobolpp --strict` treats any program as strict.

Decimals go missing quietly too: `COMPUTE B = A / 3` with B `PIC 9(5)V99` keeps 33.33, and `MOVE B TO W` with
W `PIC 9(5)` keeps 33. A strict program refuses, in translation, arithmetic or a numeric MOVE whose value can
have more decimals than its target keeps, as the PICTUREs say, until it says what happens to them:

```cobol
           COMPUTE B ROUNDED = A / 3
           COMPUTE PAGES ROUNDED MODE IS AWAY-FROM-ZERO = LINES / 60
           COMPUTE W ROUNDED MODE IS TRUNCATION = B
```

`ROUNDED MODE IS TRUNCATION` is what COBOL does without ROUNDED, and the way to write a MOVE that drops
decimals. Every mode GnuCOBOL has is accepted. `DIVIDE ... REMAINDER` needs no ROUNDED, as the remainder keeps
what the quotient drops; the remainder then needs room for it. PERFORM VARYING's FROM and BY have to fit the
item. A division by anything but a whole literal made of 2s and 5s, and most functions, can give any number of
decimals. `cobolpp verify` models ROUNDED (half away from zero) and TRUNCATION; a target of the other modes
is taken to hold any value that fits it.

Contracts say what the program is meant to do. They are checked at run time in every program that has them:

```cobol
       MOVE-MONEY.
           ENSURES CHECKING + SAVINGS = OLD CHECKING + OLD SAVINGS
           CHANGES CHECKING, SAVINGS, OUTCOME.
           ...
           PERFORM UNTIL LOW >= HIGH
               INVARIANT LOW >= 1 AND HIGH <= 501
               DECREASES HIGH - LOW
```

| | |
|---|---|
| `REQUIRES cond` | at the start of a paragraph: true whenever it is performed |
| `ENSURES cond` | true whenever it ends; `OLD X` is X as it was at the start |
| `CHANGES a, b` | the only items it, and what it performs, may change (an error in translation otherwise) |
| `INVARIANT cond` | at the start of a loop's body: true each time a round starts |
| `DECREASES expr` | never below zero when a round starts, and smaller each time, so the loop ends |
| `ASSERT cond` | true here |

### `cobolpp verify`

`cobolpp verify` tries to prove that each of those checks can never fail, with the
[Z3](https://github.com/Z3Prover/z3) solver (`apt install z3`), for every input:

```
$ cobolpp verify examples/strict/payroll.cobpp
examples/strict/payroll.cobpp:20: not ruled out: TOTAL PIC 9(5)V99 can't hold the result
    TOTAL = 95920.00, PAY = 4080.00
4 checks: 3 proved, 0 fail, 1 not proved, 0 never reached (Z3 version 4.8.12 - 64 bit, 43 questions)
```

It says *can happen* when it has a run that gets there, and *not ruled out* when it only failed to
prove it: the values shown fit what it knows, but the program may never have them. `-v` lists the
proved checks too, `--json` is for tools, and the exit code is 0 only when everything is proved.
`verify -o OUT.cob`, or `--leave-out` when translating or running, writes COBOL without the proved
checks; the others stay in. Without it, every check stays.

Each paragraph with a contract is proved once on its own, and its callers rely on the contract; without
one, it is followed from each PERFORM. Simple loop invariants are guessed, so many loops need none:
the stack and queue in [examples/generics](examples/generics) prove without a word added. In
[examples/strict](examples/strict), [transfer](examples/strict/transfer.cobpp),
[pricing](examples/strict/pricing.cobpp) and [search](examples/strict/search.cobpp) (a binary search) are proved completely, and
[payroll](examples/strict/payroll.cobpp) has a real bug. The `.report` next to each is what verify says.

The idea of a language with its verifier built in, contracts first, comes from Anthropic's
[rattle](https://github.com/anthropics/rattle); none of its code is used.

### What is proved, what is checked, what is only tested

- **Proved**: a check that verify lists as *ruled out* can't fail in any run, if Z3 is right and
  cobolpp's model of COBOL is. Proofs are about the checks, not about whatever you didn't write down:
  no ENSURES, nothing proved about the result. A loop is only proved to end if it has DECREASES.
- **Checked at run time**: everything else a strict program checks. It stops the program instead of
  going on with a wrong value; it doesn't prevent the mistake. A program's own top-level REQUIRES
  is always up to whoever starts it.
- **Only tested**: cobolpp itself. Its model of COBOL is not proved. `tools/fuzz-verify.py` writes random
  strict programs, runs them with GnuCOBOL and looks for a proof that the run contradicts. It has found
  such mistakes, now fixed, and there may be more. Its files are line sequential only, and it doesn't write CALLs yet.
- **Neither**: a MOVE of text to a number, f-strings and functions that are cut off when moved, and the
  last step of `PERFORM VARYING ... AFTER`. verify prints a note at each. Whatever a CALLed program does
  isn't looked at: afterwards, verify assumes nothing about what it could have changed.

Verify gives up on a whole program, says why and counts nothing as proved when it has goroutines or
channels, a GO TO backwards, ALTER, ENTRY, NEXT SENTENCE, EXEC or DECLARATIVES. Such a program can still
be strict: its checks just all stay in.

## What else

[FEATURES.md](FEATURES.md) ranks the language features that would suit COBOL next, with a sentence
each on why.
[ROADMAP.md](ROADMAP.md) is what to build next, as tasks with what done means for each.

## Limits

- Scheduling is cooperative, like Go before 1.14 with one processor: a goroutine that loops
  without a channel operation, `YIELD` or `WAIT` keeps the others waiting. There are no data races
  to guard against for the same reason: a goroutine is only ever paused at one of those statements.
- Neither `SELECT` nor `SELECT FAIR` picks at random as Go does; both repeat exactly from run to run.
- A channel operation can't sit inside an AT END, ON SIZE ERROR or SEARCH phrase yet; cobolpp says so.
- Index names (`INDEXED BY`) in a routine's LOCAL-STORAGE are shared by its goroutines; use a
  numeric subscript for anything that must stay per goroutine.
- One program per file; no nested programs, and no DECLARATIVES in a program with goroutines.
  Channels and unions are declared in WORKING-STORAGE.
- A MODULE paragraph that SENDs or RECEIVEs can be PERFORMed from the main program but not yet
  from a ROUTINE.
- Placeholders in a template work on whole words and parts of words (`:NAME:-SIZE`), not inside
  literals or PICTURE strings.
- `INVARIANT` and `DECREASES` don't work in `PERFORM VARYING ... AFTER`, and a paragraph with `ENSURES`
  can't leave by GO TO.
- In `PERFORM R USING A (B + 1)`, `A (B + 1)` is a subscripted item, as everywhere in COBOL. Compute the expression
  into an item before it.
- `OR RAISE` and `ON ERROR` don't know SORT, CALL or EXEC SQL. A ROUTINE started with GO ROUTINE can't RAISE.
- A DEFER can't go in a MODULE, a template, a paragraph after the first, or a loop. Only a deferred CLOSE
  of a file becomes the routine's error by itself; give any other file statement in a DEFER its own `ON ERROR`. A GOBACK in a
  MODULE paragraph leaves the program without running what main deferred.
- Names starting `CPP-` belong to the translator.
- Tested with GnuCOBOL 3.1.2 (locally and in CI on Ubuntu 22.04 and 24.04); not yet on 3.2.

## Tests

`cargo test` translates every example and every program in `tests/programs`, compiles it with
`cobc` (with the CALLed programs a `.with` file lists), runs it and compares its output and return code with the `.out` next to
it; compares what `cobolpp verify` says about `tests/verify` and `examples/strict` with their `.report` files
(which values it shows depends on the version of Z3, so those may differ);
checks that every program in `tests/errors` is refused with the message in its `.err`; and checks
that cobfront parses every translation without a diagnostic. It needs `cobc` and `z3` and fails without them,
saying what to install; `COBOLPP_SKIP_TOOLS=1 cargo test` checks only what doesn't need them and prints what it
skipped. `COBOLPP_BLESS=1 cargo test` rewrites
the `.out` and `.report` files. `tools/fuzz-verify.py --seeds 1-200` compares verify with GnuCOBOL on
random programs; CI runs a few hundred. [AGENTS.md](AGENTS.md) has the commands and what a change needs.

## License

MIT
