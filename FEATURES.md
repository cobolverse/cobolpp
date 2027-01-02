# What COBOL could borrow next

Ranked by how much each would change everyday COBOL, against how well it fits a language whose
storage is static, whose data is fixed-layout records and whose control flow is paragraphs. Eleven
are in COBOL++ now. [ROADMAP.md](ROADMAP.md) has the work in order, as tasks.

| # | Feature | From | Status |
|---|---|---|---|
| 1 | Goroutines, channels, `SELECT`, wait groups | Go | done |
| 2 | Tagged unions with an exhaustive `MATCH` | Rust, ML, Swift | done |
| 3 | String interpolation | Python, Kotlin, C# | done |
| 4 | Modules and namespaces | Go packages, Rust modules | done |
| 5 | Interfaces checked at CALL | Go, Java | done |
| 6 | Generic copybooks | C++ templates, Rust generics | done |
| | Strict programs: nothing lost silently | Ada, Rust | done |
| | Contracts and a verifier | Eiffel, Dafny, SPARK | done |
| | Paragraphs with their own data and parameters | Pascal, C | done |
| | Error propagation (`OR RAISE`, `ON ERROR`) | Rust, Swift | done |
| 7 | `DEFER` | Go, Zig | done |
| 8 | Timers in `SELECT` | Go | next |
| 9 | Destructuring in `MATCH` | Rust, Python | later |
| 10 | Growable tables | every language since 1990 | later |
| 11 | Records with methods | Go, Rust (`impl`) | maybe |
| 12 | Closures | everyone | no |

## In COBOL++ now

1. **Goroutines and channels.** Batch COBOL already thinks in pipelines (a step reads a file, writes
   one, the next step reads that), and channels are that pipeline inside one program, with the
   overlap and back-pressure a JCL step chain can't give. A cooperative scheduler compiled to plain
   COBOL needs no thread-safe runtime, and since a goroutine only pauses at a channel operation,
   there are no data races to reason about. `SELECT` takes ready cases in source order and
   `SELECT FAIR` takes turns between them, both without Go's random choice, so a batch run repeats
   exactly.
2. **Tagged unions and exhaustive MATCH.** REDEFINES plus a record-type field is already the most
   common COBOL data structure (a header, detail and trailer record in one layout), and the classic
   bug is reading the wrong overlay. Naming the tag and making the compiler check that every
   variant is handled fixes that without changing the storage layout one byte. The same check on
   level-88 conditions makes EVALUATE exhaustive.
3. **String interpolation.** Half of a report program is STRING ... DELIMITED BY SIZE and edited
   work fields kept only so a number prints without leading zeros. `F"{TOTAL} records"` does both
   and lowers to an edited work field and `FUNCTION CONCATENATE`.

4. **Modules and namespaces.** A large COBOL program is one flat namespace of data names and
   paragraphs, which is why every name carries a prefix (`WS-BILL-TOTAL`, `B100-ADD-LINE`). A MODULE
   gives a group of data and paragraphs short names inside and `TOTAL IN BILLING` outside, using the
   qualifier COBOL already has, and EXPORTS makes the rest private.
5. **Interfaces checked at CALL.** A CALL passes storage by reference with no check at all, so a
   caller and a callee that disagree about a record's layout corrupt each other silently, often
   only in production. An interface copybook states the parameters once; IMPLEMENTS checks the
   callee and `CALL ... AS` checks every caller against it, even for a program name held in a
   variable.
6. **Generic copybooks.** COPY REPLACING is already COBOL's template mechanism, but it only swaps
   text: the element layout has to be declared again for every use. `COPY STACK OF WS-ORDER` passes
   a record as the type, `LIKE` copies its layout, and the template's PROCEDURE part brings the
   operations, so one STACK or QUEUE copybook serves every record.
- **Strict programs.** The mistakes COBOL is known for are silent: lost high digits, cut text, a
  subscript past its table. Every one can be seen at the statement where it happens, so a strict
  program stops there. The checks are plain COBOL (an IF, ON SIZE ERROR), so nothing else changes.
  Lost cents can be seen in the PICTUREs alone, so a strict program that could drop decimals without
  saying ROUNDED or ROUNDED MODE IS TRUNCATION is refused before it runs.
- **Contracts and a verifier.** COBOL suits proof better than most languages: no pointers in ordinary
  code, no heap, exact decimals, tables of a fixed size. `CHANGES` also names what a paragraph may
  touch, which is the information global data hides. What Z3 proves needs no check at run time.
- **Paragraphs with their own data.** Every item in a program can be changed from every paragraph, which
  is what makes a large one hard to read. A ROUTINE that is PERFORMed has its own items, takes values, returns
  results, and may change nothing else without saying so. That is also what lets a proof stop at its edge.
- **Error propagation.** Every I/O statement in production COBOL is followed by an IF on FILE STATUS that
  moves a message and returns, or should be. `OR RAISE` is Rust's `?` in COBOL's words, and a routine that can
  fail can't be performed as if it couldn't. SQLCODE isn't covered yet.

- **DEFER.** `DEFER CLOSE CUSTOMER-FILE` right after the OPEN, run on every way out of a routine
  (GOBACK, falling off the end, a raised error), last first. COBOL programs that leave by an early
  GOBACK or EXIT PARAGRAPH leak open files and half-written records. Not at STOP RUN or a panic:
  after a failed check the data can't be trusted, and the runtime closes the files itself.

## Next

8. **Timers in SELECT.** `WHEN TIMEOUT 5 SECONDS` (Go's `time.After`) turns the scheduler into a
   polling loop with a deadline, which is what every COBOL program that watches a queue or a
   directory writes by hand with `CALL "C$SLEEP"`. It needs one new task state (sleeping until a
   time) in the scheduler.

## Later

9. **Destructuring in MATCH.** `WHEN RECT (W, H)` binding the variant's fields to names, so a WHEN
   body can't touch another variant's fields at all.
10. **Growable tables.** `APPEND`, `LENGTH` and bounds checks on a table that grows. ISO COBOL 2014
   has dynamic-capacity tables (`OCCURS DYNAMIC`), which few compilers implement; a lowering to
   ALLOCATE'd storage would bring them to GnuCOBOL.
## Maybe

11. **Records with methods.** Paragraphs grouped with the record they work on. Nice for reading, but
    nested programs and copybooks already group code, so the gain is small.

## No

12. **Closures.** They need captured environments outliving a call, which fights static storage at
    every level, and PROCEDURE-POINTER plus a parameter block already covers callbacks.
