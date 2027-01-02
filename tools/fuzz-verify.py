#!/usr/bin/env python3
"""Look for something `cobolpp verify` calls proved that GnuCOBOL shows is false.

Each seed is a random strict program that prints its data at marked places.
It runs with every check in place. Then:

1. a check that fails must not have been called proved or never reached;
2. for places the run passed, `ASSERT NOT (item = the value it had)` is added,
   one a time: the verifier must not call it proved;
3. a program without input where a check "fails" must stop with a panic;
4. the program without its proved checks must do the same as with them.

    tools/fuzz-verify.py --seeds 1-200 [--jobs 4] [--seconds 60] [--keep DIR]
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COBOLPP = os.environ.get("COBOLPP", str(ROOT / "target/release/cobolpp"))


class Var:
    def __init__(self, name, pic, usage="", digits=0, scale=0, signed=False, kind="num", occurs=0):
        self.name, self.pic, self.usage = name, pic, usage
        self.digits, self.scale, self.signed, self.kind, self.occurs = digits, scale, signed, kind, occurs


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.inputs = self.r.random() < 0.6
        # how often a statement that may fail gets something to stop it
        self.care = self.r.choice([0, .5, .8, .95])
        # short programs that look at their data after every statement
        self.focus = self.r.random() < .5
        if self.focus:
            self.care = 1
        self.shared = self.r.random() < .5
        self.deep = 1 if self.focus else self.r.choice([1, 1, 2, 2, 3])
        self.depth = 0
        self.marks = 0
        self.last = None
        self.budget = self.r.choice([15, 25, 40])
        self.loops = 0
        self.vars, self.text, self.tables = [], [], []
        self.stdin = []
        self.paras = []
        self.names = []
        self.routines = []
        self.raising = set()
        self.file = self.r.random() < .3
        # writing what a DEFER holds: it runs where the ROUTINE or the program is left
        self.indefer = False
        self.deferred = False

    def declare(self):
        r, out = self.r, []
        for i in range(r.randint(4, 7)):
            d, s = r.choice([(1, 0), (2, 0), (3, 0), (4, 0), (4, 2), (5, 2), (3, 1), (7, 0)])
            sign = r.random() < 0.5
            usage = r.choice(["", "", "COMP-3", "COMP", "COMP-5"])
            pic = ("S" if sign else "") + f"9({d - s})" + (f"V9({s})" if s else "")
            v = Var(f"N{i}", pic, usage, d, s, sign)
            self.vars.append(v)
            val = "" if r.random() < (0.1 if self.focus else 0.3) else f" VALUE {self.lit(v)}"
            out.append(f"01 {v.name} PIC {pic} {usage}{val}.")
            if r.random() < .25:
                a, b = sorted([r.randint(0, 9), r.randint(0, 9)])
                out.append(f"   88 L{i} VALUE {a} THRU {b}.")
                self.names.append((f"L{i}", True))
        for i in range(2):
            n = r.randint(2, 6)
            v = Var(f"X{i}", f"X({n})", kind="text", digits=n)
            self.text.append(v)
            out.append(f"01 {v.name} PIC X({n})" + (f' VALUE "{self.word(n)}"' if r.random() < .6 else "") + ".")
            if r.random() < .6:
                a, b = self.word(n), self.word(n)
                self.names.append((f"C{i}A", True))
                out += [f'   88 C{i}A VALUE "{a}".', f'   88 C{i}B VALUE "{b}" SPACES.']
                self.names.append((f"C{i}B", True))
        for i in range(r.randint(1, 2)):
            n, d = r.randint(2, 6), r.choice([2, 3])
            usage = r.choice(["", "COMP-3", "COMP"])
            v = Var(f"T{i}", f"9({d})", usage, d, 0, False, occurs=n)
            self.tables.append(v)
            out += [f"01 TAB{i}.", f"   05 T{i} PIC 9({d}) {usage} OCCURS {n}" + (f" VALUE {r.randint(0, 9)}" if r.random() < .5 else "") + "."]
        out += [f"01 I{k} PIC 9({r.choice([1, 2, 2, 4])})." for k in range(4)]
        out += ["01 G.", "   05 GA PIC 9(3).", "   05 GX PIC X(2).", "   05 GB PIC S9(2)V9."]
        self.vars += [Var("GA", "9(3)", "", 3), Var("GB", "S9(2)V9", "", 3, 1, True)]
        self.text.append(Var("GX", "X(2)", kind="text", digits=2))
        if self.shared:
            out += ["01 R PIC 9(4).", "01 RX REDEFINES R.", "   05 RA PIC 9(2).", "   05 RB PIC 9(2)."]
            self.vars += [Var("R", "9(4)", "", 4), Var("RA", "9(2)", "", 2), Var("RB", "9(2)", "", 2)]
        out += ["01 M.", "   05 ROW OCCURS 3 INDEXED BY RX1.", "      10 CELL PIC 9(2) OCCURS 2 VALUE 3.", "      10 TAG PIC X(2)."]
        out += ["01 H.", "   05 GA2 PIC 9(3).", "   05 GX2 PIC X(2).", "   05 GB2 PIC S9(2)V9.", "01 TC PIC 99."]
        out += ["01 K1.", "   05 KA PIC 9(3) VALUE 7.", "   05 KB PIC X(3) VALUE \"K\".", "01 K2.", "   05 KB PIC X(3).", "   05 KA PIC 9(4)."]
        self.vars += [Var("TC", "99", "", 2), Var("GA2", "9(3)", "", 3)]
        self.text.append(Var("GX2", "X(2)", kind="text", digits=2))
        self.extra = ["CELL (1 2)", "CELL (RX1 1)", "CELL (3 1)", "KA IN K2", "KA IN K1"]
        out += ["01 E PIC -(4)9.9.", "01 SHOW PIC -(12)9.99."]
        return out

    def word(self, n):
        return "".join(self.r.choice("ABZ 09") for _ in range(self.r.randint(1, n))).rstrip() or "Q"

    def lit(self, v=None, small=False):
        r = self.r
        d = min(v.digits - v.scale, 3) if v else 2
        n = r.randint(0, 10 ** r.randint(1, max(1, d)) - 1) if not small else r.randint(0, 9)
        s = str(n)
        if v and v.scale and r.random() < .7:
            s += "." + str(r.randint(1, 9))
        if v and v.signed and r.random() < .3 and n:
            s = "-" + s
        return s

    def sub(self, t):
        r = self.r
        if self.loops and r.random() < .6 * (1.2 - self.care):
            return f"{t.name} (I{r.randrange(self.loops)})"
        if r.random() < .2 * (1 - self.care):
            whole = [v.name for v in self.vars if not v.scale]
            return f"{t.name} ({r.choice(whole)})" if whole and r.random() < .5 else f"{t.name} (I0 + 1)"
        return f"{t.name} ({r.randint(1, t.occurs)})"

    def num(self):
        r = self.r
        x = r.random()
        if x < .06:
            return r.choice(self.extra)
        if x < .2:
            return self.sub(r.choice(self.tables))
        if x < .28 and self.loops:
            return f"I{r.randrange(self.loops)}"
        return r.choice(self.vars).name

    def target(self):
        return self.sub(self.r.choice(self.tables)) if self.r.random() < .2 else self.r.choice(self.vars).name

    def scale(self, x):
        """The decimals a name or a literal can have; a strict program refuses to lose them quietly."""
        x = str(x).strip()
        if re.fullmatch(r"[-+]?[0-9]*\.?[0-9]*", x):
            return len(x.partition(".")[2].rstrip("0"))
        if x == "E":
            return 1
        base = x.split(" (")[0].split(" IN ")[0]
        return next((v.scale for v in self.vars if v.name == base), 0)

    def rounding(self, plain=.1):
        """What happens to the decimals a target can't keep: most often what COBOL does anyway."""
        r = self.r
        x = r.random()
        if x < plain:
            return ""
        if x < .55:
            return " ROUNDED MODE IS TRUNCATION"
        if x < .85:
            return " ROUNDED"
        return " ROUNDED MODE IS " + r.choice(["NEAREST-AWAY-FROM-ZERO", "NEAREST-EVEN", "NEAREST-TOWARD-ZERO",
                                               "AWAY-FROM-ZERO", "TOWARD-GREATER", "TOWARD-LESSER"])

    def move(self, src, dst):
        """MOVE, or a COMPUTE that says what happens to the decimals that don't fit."""
        if self.scale(src) > self.scale(dst):
            return f"COMPUTE {dst}{self.rounding(0)} = {src}"
        return f"MOVE {src} TO {dst}"

    def expr(self, d=0):
        r = self.r
        x = r.random()
        if d > 2 or x < .4:
            return self.num() if r.random() < .6 else self.lit(small=True)
        op = r.choice(["+", "+", "-", "-", "*", "/"])
        if op == "/":
            return f"{self.expr(d + 1)} / {r.choice(['2', '3', '7', '10', self.num()])}" if r.random() < .5 else f"({self.expr(d + 1)}) / 4"
        a, b = self.expr(d + 1), self.expr(d + 1)
        return f"({a} {op} {b})" if r.random() < .7 else f"{a} {op} {b}"

    def cond(self, d=0):
        r = self.r
        x = r.random()
        if d < 2 and x < .25:
            return f"({self.cond(d + 1)} {r.choice(['AND', 'OR'])} {self.cond(d + 1)})"
        if x < .32:
            return f"NOT ({self.cond(d + 1)})"
        if x < .42:
            t = r.choice(self.text)
            return f'{t.name} {r.choice(["=", "NOT ="])} ' + (f'"{self.word(t.digits)}"' if r.random() < .7 else r.choice(self.text).name)
        if x < .47:  # not ZERO: cobc 3.1.2 refuses `A IS ZERO AND ...`
            return f"{r.choice(self.vars).name} IS {r.choice(['NUMERIC', 'POSITIVE', 'NEGATIVE'])}"
        # cobfront doesn't read `AND (A + 1) NOT = 2` yet
        if x < .55 and self.names:
            return r.choice(self.names)[0]
        a = self.num() if r.random() < .8 else "0 + " + self.expr(1)
        b = self.lit(small=r.random() < .5) if r.random() < .6 else self.num()
        return f"{a} {r.choice(['<', '>', '=', '<=', '>=', 'NOT ='])} {b}"

    def block(self, n):
        out = []
        for _ in range(n):
            out += self.stmt()
        return out or ["CONTINUE"]

    @staticmethod
    def ind(b):
        return ["    " + x for x in b]

    def mark(self):
        self.marks += 1
        k = self.marks
        names = [v.name for v in self.vars] + [f"I{j}" for j in range(4)] + self.extra[:1] + self.extra[2:] + [f"{t.name} (1)" for t in self.tables]
        out = [f"*>MARK {k}"]
        names = self.r.sample(names, 1 if self.focus else 3)
        if self.last and self.last not in names:
            names.append(self.last)
        out.append(f"*>LAST {self.last}")
        self.last = None
        for n in names:
            v = next((v for v in self.vars if v.name == n), None)
            if v and v.usage == "COMP-5" and v.scale:  # DISPLAY would leave out its point
                out += [f"MOVE {n} TO SHOW", f'DISPLAY "#{k} {n} " SHOW']
            else:
                out.append(f'DISPLAY "#{k} {n} " {n}')
        t = self.r.choice(self.text).name
        out.append(f'DISPLAY "#{k} {t} [" {t} "]"')
        return out

    def stmt(self):
        r = self.r
        x = r.random()
        self.budget -= 1
        if self.budget < 0:
            return [f"MOVE {self.lit(small=True)} TO {r.choice(self.vars).name}"]
        if self.focus and self.depth == 0 and r.random() < .5:
            x = .4
        if x < .14:
            return self.mark()
        if x < .19:
            t = r.choice(self.text)
            u = r.choice(self.text)
            k = r.randint(1, 3)
            a = self.num()
            return r.choice([
                [f"MOVE {self.lit(small=True)} TO {r.choice(self.extra)}"],
                [f"SET RX1 TO {r.randint(1, 3)}"],
                ["IF RX1 < 3 SET RX1 UP BY 1 END-IF"],
                ["SET RX1 TO 1", "SEARCH ROW"] + (["    AT END"] + self.ind(self.ind(self.block(1))) if r.random() < .7 else [])
                + [f"    WHEN CELL (RX1 {r.randint(1, 2)}) = {r.choice([0, 3, 3, 5])}"] + self.ind(self.ind(self.block(1))) + ["END-SEARCH"],
                ["MOVE G TO H"], ["MOVE H TO G"], ["MOVE CORRESPONDING K1 TO K2"],
                [f'STRING "{self.word(1)}" {t.name} DELIMITED BY SIZE INTO {u.name}'] + (["    ON OVERFLOW"] + self.ind(self.ind(self.block(1))) if r.random() < .8 else []) + ["END-STRING"]
                if t is not u else ["CONTINUE"],
                [f"INSPECT {t.name} TALLYING TC FOR ALL \"A\""] if r.random() < .5 else [f"MOVE FUNCTION LENGTH({t.name}) TO N0"],
                [f"EVALUATE {self.num()} ALSO TRUE", f"    WHEN {r.randint(0, 4)} ALSO {self.cond(2)}"] + self.ind(self.ind(self.block(1)))
                + ["    WHEN ANY ALSO " + self.cond(2)] + self.ind(self.ind(self.block(1))) + ["END-EVALUATE"],
                [f"MOVE {t.name} (1:1) TO {u.name}"], [f"INITIALIZE M"], ["MOVE G TO TAB0"],
                [f"MOVE ROW ({k}) TO ROW ({r.randint(1, 3)})"],
                [f"COMPUTE N0{self.rounding(0) if self.scale(a) > self.scale('N0') else ''} = FUNCTION {r.choice(['MAX', 'MIN', 'MOD'])}({a} {r.randint(1, 9)})", "    ON SIZE ERROR", "        CONTINUE", "END-COMPUTE"],
            ])
        if x < .24:
            if r.random() < self.care:
                a, b = r.choice(self.vars), r.choice(self.vars)
                move = f"MOVE {a.name} TO {b.name}"
                guard = f"{a.name} >= 0 AND {a.name} < {10 ** min(b.digits - b.scale, 2)}"
                if a.scale > b.scale:
                    return [f"MOVE {self.lit(small=True)} TO {self.target()}"]
                return [f"IF {guard}", "    " + move, "END-IF"]
            return [self.move(self.lit(small=True) if r.random() < .5 else self.num(), self.target())]
        if x < .29:
            t = r.choice(self.text)
            if self.names and r.random() < .4:
                return [f"SET {r.choice(self.names)[0]} TO TRUE"]
            return [r.choice([
                f'MOVE "{self.word(t.digits)}" TO {t.name}', f"MOVE {r.choice(self.text).name} TO {t.name}",
                f"MOVE SPACES TO {t.name}", f'MOVE "{self.word(1)}" TO {t.name} (1:1)', self.move(self.num(), "E"),
                f"INITIALIZE {r.choice(['G', 'TAB0', t.name, r.choice(self.vars).name])}", "MOVE ZERO TO GA GB",
                f'INSPECT {t.name} REPLACING ALL "A" BY "B"', "MOVE G TO G", "MOVE GA TO N0"])]
        if x < .52:
            size = r.random()
            tail = []
            verb = r.choice(["ADD", "SUBTRACT", "MULTIPLY", "DIVIDE", "COMPUTE", "COMPUTE", "COMPUTE"])
            t, a, b = self.target(), self.num(), r.choice([self.num(), self.lit(small=True)])
            rd = self.rounding(0)
            two = self.target() if r.random() < .15 else ""
            # without ROUNDED where nothing can be lost; elsewhere a strict program refuses it
            fits = [self.scale(x) for x in (t, two) if x]
            if verb in ("ADD", "SUBTRACT") and max(self.scale(a), self.scale(b)) <= min(fits) and r.random() < .5:
                rd = ""
            two = f" {two}{rd}" if two else ""
            s = {
                "ADD": [f"ADD {b} TO {t}{rd}{two}", f"ADD {a} {b} GIVING {t}{rd}{two}"],
                "SUBTRACT": [f"SUBTRACT {b} FROM {t}{rd}{two}", f"SUBTRACT {b} FROM {a} GIVING {t}{rd}"],
                "MULTIPLY": [f"MULTIPLY {b} BY {t}{rd}", f"MULTIPLY {b} BY {a} GIVING {t}{rd}"],
                "DIVIDE": [f"DIVIDE {b} INTO {t}{rd}", f"DIVIDE {a} BY {b} GIVING {t}{rd}",
                           # the remainder keeps what the quotient drops, so it needs their decimals
                           f"DIVIDE {a} BY {r.randint(2, 9)} GIVING N1 REMAINDER N2" if max(self.scale(a), self.scale("N1")) <= self.scale("N2")
                           else f"DIVIDE {a} BY {r.randint(2, 9)} GIVING N1{self.rounding(0)}"],
                "COMPUTE": [f"COMPUTE {t}{rd} = {a} {r.choice(['/ 3', '/ 7', '/ 0.4', '* 0.5', '* 0.37', '/ ' + self.num()])}",
                            f"COMPUTE {t}{rd} = {self.expr()}"],
            }
            line = r.choice(s[verb])
            if "(" not in t and t in line:
                self.last = t
            if size < max(.25, self.care):
                tail = ["    ON SIZE ERROR"] + self.ind(self.ind(["CONTINUE"] if self.focus else self.block(1)))
                if r.random() < .4:
                    tail += ["    NOT ON SIZE ERROR"] + self.ind(self.ind(self.block(1)))
                tail += [f"END-{verb}"]
            return [line] + (tail or [f"END-{verb}"])
        if self.depth > self.deep:
            return self.mark()
        self.depth += 1
        try:
            if x < .68:
                out = [f"IF {self.cond()}"] + self.ind(self.block(r.randint(1, 3)))
                if r.random() < .5:
                    out += ["ELSE"] + self.ind(self.block(r.randint(1, 2)))
                return out + ["END-IF"]
            if x < .73:
                if r.random() < .5:
                    out = [f"EVALUATE {self.num()}", f"    WHEN {r.randint(0, 3)}"] + self.ind(self.ind(self.block(1)))
                    out += [f"    WHEN {r.randint(4, 6)} THRU {r.randint(7, 20)}"] + self.ind(self.ind(self.block(1)))
                else:
                    out = ["EVALUATE TRUE", f"    WHEN {self.cond()}"] + self.ind(self.ind(self.block(1)))
                    out += [f"    WHEN {self.cond()}"] + self.ind(self.ind(self.block(1)))
                return out + ["    WHEN OTHER"] + self.ind(self.ind(self.block(1))) + ["END-EVALUATE"]
            if x < .82 and self.routines and r.random() < .7:
                return self.call()
            if x < .78 and self.paras:
                p = r.choice(self.paras)
                k = r.random()
                if k < .2:
                    return [f"PERFORM {p} {r.randint(0, 4)} TIMES"]
                return [f"PERFORM {p}"]
            if self.loops < 3 and x < .93:
                i = self.loops
                self.loops += 1
                k = r.random()
                body = self.block(r.randint(1, 3))
                if r.random() < (.6 if self.focus else .25):
                    body.insert(0, f"IF {self.cond(2)} {r.choice(['EXIT PERFORM', 'EXIT PERFORM CYCLE'])} END-IF")
                if r.random() < .15:
                    body = [f"INVARIANT {self.cond(2)}"] + body
                self.loops -= 1
                after = "WITH TEST AFTER " if r.random() < .2 else ""
                if k < .6:
                    by = r.choice([1, 1, 1, 2])
                    lim = r.choice([str(r.randint(1, 6)), self.tables[0].occurs, self.num()])
                    c = f"I{i} > {lim}" if r.random() < .8 else f"I{i} >= {lim}"
                    if r.random() < .2:
                        c += f" OR {self.cond(2)}"
                    return [f"PERFORM {after}VARYING I{i} FROM {r.randint(0, 2)} BY {by} UNTIL {c}"] + self.ind(body) + ["END-PERFORM"]
                if k < .7:
                    n = r.randint(3, 6)
                    return [f"PERFORM {after}VARYING I{i} FROM {n} BY -1 UNTIL I{i} = {r.randint(0, 2)}"] + self.ind(body) + ["END-PERFORM"]
                if k < .85:
                    return [f"PERFORM {r.choice([str(r.randint(0, 5)), 'I3', 'GA'])} TIMES"] + self.ind(body) + ["END-PERFORM"]
                claim = [body.pop(0)] if body[0].startswith("INVARIANT") else []
                body = claim + [f"ADD 1 TO I{i}"] + body
                return [f"MOVE 0 TO I{i}", f"PERFORM {after}UNTIL I{i} >= {r.randint(1, 6)}"] + self.ind(body) + ["END-PERFORM"]
            if x < .97 and self.inputs and not self.loops and not self.inpara and not self.indefer:
                v = r.choice([v for v in self.vars if not v.usage and not v.scale and not v.signed] or [None])
                if v is None:
                    return self.mark()
                self.stdin.append(str(r.randint(0, 10 ** v.digits - 1)).zfill(v.digits) if r.random() < .95 else "")
                return [f"ACCEPT {v.name}", f"IF {v.name} IS NOT NUMERIC MOVE 1 TO {v.name} END-IF"]
            return self.mark()
        finally:
            self.depth -= 1

    def call(self, which=None):
        r = self.r
        name, takes, gives = which or r.choice(self.routines)
        args = []
        for v in takes:
            if v.kind == "text":
                args.append(f'"{self.word(v.digits)}"' if r.random() < .5 else r.choice(self.text).name)
            else:
                a = self.num()
                a = a if self.scale(a) <= v.scale else self.lit(v)
                args.append(r.choice([self.lit(v), self.lit(v), f"({self.lit(small=True)} + {self.lit(small=True)})", a]))
        if gives.kind == "text":
            back = r.choice(self.text).name
        else:
            big = [v for v in self.vars if v.digits - v.scale >= gives.digits - gives.scale and v.scale >= gives.scale and v.signed >= gives.signed]
            t = self.target()
            if self.scale(t) < gives.scale:
                t = "SHOW"  # a RETURNING item has no ROUNDED
            back = r.choice(big).name if big and r.random() < .8 else t
            self.last = back if "(" not in back else self.last
        out = f"PERFORM {name} USING {' '.join(args)} RETURNING {back}"
        if name not in self.raising:
            return [out]
        # RAISE isn't for a ROUTINE's own paragraphs or a DEFER, and makes this one raise too
        if r.random() < .3 and not self.inpara and not self.indefer:
            return [out + " OR RAISE"]
        out = [out, "    ON ERROR", f"        MOVE {self.lit(small=True)} TO {self.target()}"]
        return out + (["    NOT ON ERROR"] + self.ind(self.ind(self.mark())) if r.random() < .5 else []) + ["END-ERROR"]

    def defer(self):
        """A DEFER at the top of a body: not in a loop, sometimes in an IF, so perhaps never reached."""
        r = self.r
        self.indefer, self.deferred = True, True
        try:
            if r.random() < .3:
                out = [f"DEFER MOVE {self.lit(small=True)} TO {self.target()}"]
            else:
                out = ["DEFER"] + self.ind(self.block(r.randint(1, 2)) + (self.mark() if r.random() < .6 else [])) + ["END-DEFER"]
        finally:
            self.indefer = False
        if r.random() < .3:
            return [f"IF {self.cond(2)}"] + self.ind(out) + ["END-IF"]
        return out

    def files(self):
        """Write a file and read it back."""
        r = self.r
        n = r.randint(0, 3)
        out = [r.choice(["OPEN OUTPUT FF OR RAISE", "OPEN OUTPUT FF"])]
        for _ in range(n):
            out += [f"MOVE {self.lit(small=True)} TO FN", f'MOVE "{self.word(2)}" TO FX', r.choice(["WRITE FR OR RAISE", "WRITE FR"])]
        later = r.random() < .5
        out += ["CLOSE FF", "OPEN INPUT FF OR RAISE"] + (["DEFER CLOSE FF"] if later else [])
        out += ["MOVE 88 TO FN", "MOVE 0 TO I3", f"PERFORM UNTIL I3 >= {r.randint(1, 5)}", "    ADD 1 TO I3"]
        out += r.choice([
            ["    READ FF AT END MOVE 9 TO I3 END-READ OR RAISE"],
            ["    READ FF", "        ON ERROR MOVE 7 TO I3"] + (["        NOT ON ERROR"] + self.ind(self.ind(self.ind(self.mark()))) if r.random() < .6 else []) + ["    END-ERROR"],
            ["    READ FF", '    IF FS-FF NOT = "00" EXIT PERFORM END-IF'],
            ["    READ FF"],
        ])
        self.last = "FN"
        if later:
            self.deferred = True
            return out + self.ind(self.mark()) + ["END-PERFORM"] + self.mark()
        return out + self.ind(self.mark()) + ["END-PERFORM", "CLOSE FF"] + self.mark()

    def routine(self, name):
        """A ROUTINE with its own data under the names the program uses too."""
        r = self.r
        self.vars, self.text, self.tables, self.names, self.paras = [], [], [], [], []
        data = self.declare()
        own = [v for v in self.vars if v.name.startswith("N")]
        takes = r.sample(own, r.randint(1, 2)) + (r.sample(self.text[:2], 1) if r.random() < .3 else [])
        if r.random() < .35:
            self.raising.add(name)
        gives = r.choice([v for v in own + self.text[:2] if v not in takes] or own)
        b = []
        n = next(v for v in takes if v.kind != "text")
        if r.random() < .5:
            if r.random() < .3:
                b.append(f"REQUIRES {n.name} < {10 ** (n.digits - n.scale) // 2}")
            b.append(f"ENSURES {self.cond(2)}" if r.random() < .4 else f"ENSURES {n.name} = OLD {n.name}")
        if r.random() < .4:
            b += ["CHANGES GLOB", f"MOVE {r.choice([self.lit(small=True), n.name if not n.signed and not n.scale and n.digits <= 4 else '7'])} TO GLOB"]
        # its data is new at every PERFORM, whatever the last one left there
        again = r.random() < .5
        if again:
            b += self.mark() + ["MOVE T0 (1) TO TC", "MOVE 5 TO T0 (1)", f'MOVE "Z" TO {self.text[0].name}', "MOVE 4 TO KA IN K1"]
        if r.random() < .4:
            b += self.defer()
        if name in self.raising:
            b += [f"IF {self.cond(2)} RAISE \"no\" END-IF"]
        b += self.block(r.randint(0, 1) if again else r.randint(1, 4))
        if r.random() < .3:
            b += self.defer()
        if r.random() < .3:
            b += [f"IF {self.cond(2)} GOBACK END-IF"] + self.block(1)
        if gives.kind != "text" and r.random() < (.8 if again else .5):
            rd = self.rounding(0) if not again and n.scale > gives.scale else ""
            b += [f"COMPUTE {gives.name}{rd} = {'TC' if again else n.name + ' + 1'}", "    ON SIZE ERROR", f"        MOVE 0 TO {gives.name}", "END-COMPUTE"]
        if r.random() < .4:
            b += ["PERFORM P0", ".", ("A", "P0.")] + self.block(2)
        using = " ".join(v.name for v in takes)
        out = [("A", f"ROUTINE {name}."), ("A", "DATA DIVISION."), ("A", "LOCAL-STORAGE SECTION.")] + [("A", x) for x in data]
        out += [("A", f"PROCEDURE DIVISION USING {using} RETURNING {gives.name}.")] + b + [".", ("A", f"END ROUTINE {name}.")]
        self.vars, self.text, self.tables, self.names = [], [], [], []
        self.routines.append((name, takes, gives))
        return out

    def program(self):
        r = self.r
        self.inpara = True
        routines = []
        for p in range(r.choice([0, 1, 1, 2])):
            routines += self.routine(f"F{p}")
        data = self.declare() + ["01 GLOB PIC 9(4) VALUE 0."]
        self.vars.append(Var("GLOB", "9(4)", "", 4))
        code = []
        bodies = []
        for p in range(r.randint(0, 2)):
            b, name = [], f"P{p}"
            if r.random() < .5:
                v = r.choice([v for v in self.vars if not v.name.startswith("R")])
                lim = 10 ** (v.digits - v.scale)
                if r.random() < .7:
                    b.append(f"REQUIRES {v.name} < {r.choice([lim // 2, lim])}")
                b.append(f"ENSURES {self.cond(2)}" if r.random() < .3 else f"ENSURES {v.name} >= OLD {v.name}")
                if r.random() < .8:
                    b.append(f"ADD 1 TO {v.name}")
            b += self.block(r.randint(1, 3))
            if r.random() < .2:
                b.append(f"IF {self.cond(2)} EXIT PARAGRAPH END-IF")
                b += self.block(1)
            bodies.append((name, b))
            self.paras.append(name)
        self.inpara = False
        main = self.block(r.randint(3, 8)) if not self.focus else [x for _ in range(r.randint(2, 5)) for x in self.stmt() + self.mark()]
        self.deferred = False
        if r.random() < .3:
            # between statements: before them or after them
            main = self.defer() + main if r.random() < .5 else main + self.defer()
        if self.file:
            self.vars.append(Var("FN", "9(3)", "", 3))
            main += self.files() + self.block(1)
        if self.routines and r.random() < .7:
            f = r.choice(self.routines)
            twice = self.call(f) + self.call(f) + self.mark()
            main = twice + main if r.random() < .5 else main + twice
        if r.random() < .3:
            main += [f"IF {self.cond(1)} GO TO SKIP-TO END-IF"] + self.block(2) + [".", ("A", "SKIP-TO.")]
        # GOBACK runs what main deferred, STOP RUN doesn't
        code = main + self.mark() + ["GOBACK." if self.deferred and r.random() < .8 else "STOP RUN."]
        for n, b in bodies:
            code.append(("A", n + "."))
            code += b + ["."]
        code += routines
        out = ["IDENTIFICATION DIVISION.", "PROGRAM-ID. FZ IS STRICT."]
        if self.file:
            out += ["ENVIRONMENT DIVISION.", "INPUT-OUTPUT SECTION.", "FILE-CONTROL.", "    SELECT FF ASSIGN TO \"ff.tmp\"",
                    "    ORGANIZATION IS LINE SEQUENTIAL FILE STATUS IS FS-FF."]
        out += ["DATA DIVISION."] + (["FILE SECTION.", "FD FF.", "01 FR.", "   05 FN PIC 9(3).", "   05 FX PIC X(2)."] if self.file else [])
        out += ["WORKING-STORAGE SECTION.", "01 FS-FF PIC XX."] + data
        out += ["PROCEDURE DIVISION.", "MAIN."]
        for c in code:
            out.append(c[1] if isinstance(c, tuple) else "    " + c)
        return [">>SOURCE FORMAT FREE"] + out, "\n".join(self.stdin + [""] * 3) + "\n"


def run(cmd, **kw):
    try:
        return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, errors="replace", timeout=kw.pop("t", 8), **kw)
    except subprocess.TimeoutExpired:
        return None


def verify(d, name, lines, effort):
    f = d / f"{name}.cobpp"
    f.write_text("\n".join(lines) + "\n")
    p = run([COBOLPP, "verify", f, "--json", "--effort", effort])
    if p is None:
        return f, None
    if not p.stdout.startswith("{"):
        return f, p.stderr
    return f, json.loads(p.stdout)


def build(d, name, f, *flags):
    cob = d / f"{name}.cob"
    p = run([COBOLPP, f, "-o", cob, *flags])
    if p is None or p.returncode:
        return None, "translate: " + (p.stderr if p else "timeout")
    p = run(["cobc", "-x", "-o", d / name, cob])
    if p is None or p.returncode:
        return None, "cobc: " + (p.stderr[-800:] if p else "timeout")
    return d / name, None


def literal(text):
    t = text.strip()
    if t.startswith("["):
        return '"' + t[1:-1] + '"'
    if not re.fullmatch(r"[+-]?\d*\.?\d+", t):
        return None
    return t.lstrip("+")


def one(seed, keep, effort, asserts):
    lines, stdin = Gen(seed).program()
    problems = []
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(keep) / str(seed) if keep else Path(tmp)
        d.mkdir(parents=True, exist_ok=True)
        (d / "stdin").write_text(stdin)
        f, v = verify(d, "p", lines, effort)
        if v is None:
            return seed, "slow", [], {}
        if isinstance(v, str):
            return seed, "refused", [v], {}
        exe, err = build(d, "all", f)
        if err:
            return seed, "broken", [err], {}
        a = run([exe], input=stdin, t=5, cwd=d)
        if a is None:
            return seed, "endless", [], {}
        stats = {k: v[k] for k in ("proved", "fails", "not_proved", "never_reached")}
        if v["stopped"]:
            return seed, "stopped", [v["stopped"]], stats
        if a.returncode not in (0, 2):
            problems.append(f"the checked program ended with {a.returncode}: {a.stderr[-300:]}")
        m = re.search(r"panic: p\.cobpp:(\d+): (.*)", a.stderr)
        if m:
            for c in v["checks"]:
                same = c["line"] == int(m[1]) and m[2].startswith(c["check"])
                if same and c["result"] in ("proved", "never reached"):
                    others = [o for o in v["checks"] if o["line"] == c["line"] and o["check"] == c["check"] and o["result"] not in ("proved", "never reached")]
                    if not others:
                        problems.append(f"called {c['result']}, but it failed: {m[0]}")
        elif "ACCEPT" not in "\n".join(lines) and v["fails"]:
            c = next(c for c in v["checks"] if c["result"] == "fails")
            if a.returncode == 0:
                problems.append(f"line {c['line']} should fail but the program ran: {c['check']} when {c['when']}")
        exe2, err = build(d, "few", f, "--leave-out", "--effort", effort)
        if err:
            problems.append(err)
        else:
            b = run([exe2], input=stdin, t=5, cwd=d)
            if b is None or (a.returncode, a.stdout, a.stderr) != (b.returncode, b.stdout, b.stderr):
                problems.append("without the proved checks the program does something else")
        seen = re.findall(r"^#(\d+) ([A-Z0-9]+(?: IN \w+| \(\d(?: \d)?\))?) (.*)$", a.stdout, re.M)
        rnd = random.Random(seed)
        rnd.shuffle(seen)
        # what was just computed is the most interesting
        seen.sort(key=lambda x: f"*>LAST {x[1]}" not in lines[next(i for i, l in enumerate(lines) if l.strip() == f"*>MARK {x[0]}") + 1])
        done = 0
        for k, name, val in seen:
            x = literal(val)
            if x is None or done >= asserts:
                continue
            done += 1
            at = next(i for i, l in enumerate(lines) if l.strip() == f"*>MARK {k}")
            alt = lines[:at] + [f"    ASSERT NOT ({name} = {x})"] + lines[at:]
            g, w = verify(d, f"a{done}", alt, effort)
            if isinstance(w, str):
                problems.append(f"a{done}.cobpp is refused: {w}")
            if not isinstance(w, dict) or w["stopped"]:
                continue
            mine = [c for c in w["checks"] if c["line"] == at + 1 and c["kind"] == "assert"]
            if len(mine) != 1:
                problems.append(f"a{done}.cobpp: the report doesn't have the ASSERT on line {at + 1}")
            for c in mine:
                if c["result"] in ("proved", "never reached"):
                    problems.append(f"{c['result']}: line {at + 1}: {name} is never {x}, but it was (a{done}.cobpp)")
    return seed, "wrong" if problems else "ok", problems, stats


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", default="1-100")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--seconds", type=float, help="start no new program after this long")
    ap.add_argument("--keep")
    ap.add_argument("--effort", default="2")
    ap.add_argument("--asserts", type=int, default=5)
    ap.add_argument("-v", action="store_true")
    o = ap.parse_args()
    a, _, b = o.seeds.partition("-")
    total, sums, bad = {}, {}, 0
    end = time.time() + (o.seconds or 1e9)
    with ThreadPoolExecutor(o.jobs) as ex:
        for seed, how, problems, stats in ex.map(lambda s: one(s, o.keep, o.effort, o.asserts) if time.time() < end else (s, "out of time", [], {}), range(int(a), int(b or a) + 1)):
            total[how] = total.get(how, 0) + 1
            for k, n in stats.items():
                sums[k] = sums.get(k, 0) + n
            if how in ("wrong", "broken") or o.v and how not in ("ok", "out of time"):
                print(f"seed {seed}: {how}")
                for p in problems[:4]:
                    print("   ", p.strip().replace("\n", "\n    "))
            bad += how in ("wrong", "broken")
    print("programs:", ", ".join(f"{n} {k}" for k, n in sorted(total.items())))
    print("checks:  ", ", ".join(f"{n} {k.replace('_', ' ')}" for k, n in sums.items()))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
