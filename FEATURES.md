# What COBOL could borrow next

Ranked by how much each would change everyday COBOL, against how well it fits a language whose
storage is static, whose data is fixed-layout records and whose control flow is paragraphs. The
first three are in COBOL++ now.

| # | Feature | From | Status |
|---|---|---|---|
| 1 | Goroutines, channels, `SELECT`, wait groups | Go | done |
| 2 | Tagged unions with an exhaustive `MATCH` | Rust, ML, Swift | done |
| 3 | String interpolation | Python, Kotlin, C# | done |
| 4 | `DEFER` | Go, Zig | next |
| 5 | Error propagation (`?`) | Rust, Swift | next |
| 6 | Timers in `SELECT` | Go | next |
| 7 | Destructuring in `MATCH` | Rust, Python | later |
| 8 | Growable tables | every language since 1990 | later |
| 9 | Paragraph-local storage | Pascal, C | later |
| 10 | Generic tables and copybooks | C++, Java | maybe |
| 11 | Records with methods | Go, Rust (`impl`) | maybe |
| 12 | Closures | everyone | no |

## In COBOL++ now

1. **Goroutines and channels.** Batch COBOL already thinks in pipelines (a step reads a file, writes
   one, the next step reads that), and channels are that pipeline inside one program, with the
   overlap and back-pressure a JCL step chain can't give. A cooperative scheduler compiled to plain
   COBOL needs no thread-safe runtime, and since a goroutine only pauses at a channel operation,
   there are no data races to reason about.
2. **Tagged unions and exhaustive MATCH.** REDEFINES plus a record-type field is already the most
   common COBOL data structure (a header, detail and trailer record in one layout), and the classic
   bug is reading the wrong overlay. Naming the tag and making the compiler check that every
   variant is handled fixes that without changing the storage layout one byte. The same check on
   level-88 conditions makes EVALUATE exhaustive.
3. **String interpolation.** Half of a report program is STRING ... DELIMITED BY SIZE and edited
   work fields kept only so a number prints without leading zeros. `F"{TOTAL} records"` does both
   and lowers to an edited work field and `FUNCTION CONCATENATE`.

## Next

4. **DEFER.** `DEFER CLOSE CUSTOMER-FILE` right after the OPEN, run on every way out of a routine
   (GOBACK, falling off the end, a panic). COBOL programs that leave by an early GO TO or EXIT
   PROGRAM leak open files and half-written records; the state machine already knows every exit
   point of a routine, so this is a small step.
5. **Error propagation.** Every I/O statement in production COBOL is followed by an IF on FILE STATUS
   or SQLCODE that moves a message and returns. A `?`-style suffix, `READ IN-FILE ?`, that returns the
   status to the caller when it isn't successful, would remove a third of the lines of a typical batch
   program and make the unhandled case impossible to forget.
6. **Timers in SELECT.** `WHEN TIMEOUT 5 SECONDS` (Go's `time.After`) turns the scheduler into a
   polling loop with a deadline, which is what every COBOL program that watches a queue or a
   directory writes by hand with `CALL "C$SLEEP"`. It needs one new task state (sleeping until a
   time) in the scheduler.

## Later

7. **Destructuring in MATCH.** `WHEN RECT (W, H)` binding the variant's fields to names, so a WHEN
   body can't touch another variant's fields at all.
8. **Growable tables.** `APPEND`, `LENGTH` and bounds checks on a table that grows. ISO COBOL 2014
   has dynamic-capacity tables (`OCCURS DYNAMIC`), which few compilers implement; a lowering to
   ALLOCATE'd storage would bring them to GnuCOBOL.
9. **Paragraph-local storage.** COBOL++ routines already give each goroutine its own LOCAL-STORAGE;
   the same rewrite on a plain paragraph would make recursive and reentrant helpers safe without
   splitting them into separate programs.

## Maybe

10. **Generics.** Copybooks with REPLACING are COBOL's templates already; a typed version
    (`COPY TABLE-OF REPLACING ==:T:== BY ORDER-REC`) checked by cobfront would give generic tables
    and lists, but copybooks cover most of the need.
11. **Records with methods.** Paragraphs grouped with the record they work on. Nice for reading, but
    nested programs and copybooks already group code, so the gain is small.

## No

12. **Closures.** They need captured environments outliving a call, which fights static storage at
    every level, and PROCEDURE-POINTER plus a parameter block already covers callbacks.
