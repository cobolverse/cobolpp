// Small helpers shared by the cobolverse project sites (each repository keeps its own copy).

export const $ = (sel, root = document) => root.querySelector(sel);
export const $$ = (sel, root = document) => [...root.querySelectorAll(sel)];
export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);

const WORDS = new Set(`ACCEPT ADD ADVANCING AFTER ALL AND ARE ASCENDING ASSIGN AT AUTHOR BEFORE BINARY BLANK BY CALL CASE CHANNEL CAPACITY CLOSE COMP COMP-1
COMP-2 COMP-3 COMP-4 COMP-5 COMPUTE CONFIGURATION CONTENT CONTINUE CONVERTING COPY CORRESPONDING COUNT DATA DECLARATIVES DELIMITED DELIMITER DEPENDING DESCENDING
DISPLAY DIVIDE DIVISION DOWN ELSE END END-ADD END-CALL END-COMPUTE END-EVALUATE END-IF END-MATCH END-PERFORM END-READ END-RECEIVE END-SELECT END-STRING
ENVIRONMENT EQUAL EVALUATE EXIT FALSE FD FILE FILE-CONTROL FILLER FROM FUNCTION GIVING GO GOBACK GREATER IDENTIFICATION IF IN INDEXED INITIALIZE INPUT
INPUT-OUTPUT INSPECT INTO IS JUSTIFIED KEY LEADING LESS LINE LINKAGE LOCAL-STORAGE LOW-VALUES HIGH-VALUES MATCH MOVE MULTIPLY NEXT NOT NUMERIC
OBJECT-COMPUTER OCCURS OF ON OPEN OR ORGANIZATION OUTPUT OVERFLOW PACKED-DECIMAL PERFORM PIC PICTURE POINTER PROCEDURE PROGRAM PROGRAM-ID READ RECEIVE
REDEFINES REFERENCE REMAINDER RENAMES REPLACING RETURNING RETURN-CODE ROUNDED ROUTINE RUN SECTION SELECT SEND SENTENCE SEQUENTIAL SET SIGN SIZE SPACE SPACES
STATUS STOP STRING SUBTRACT TAGGED TALLYING TEST THAN THEN THROUGH THRU TIMES TO TRUE UNION UNSTRING UNTIL USAGE USING VALUE VALUES VARYING WAIT
WAIT-GROUP WHEN WITH WORKING-STORAGE WRITE YIELD ZERO ZEROS EXPECT TESTCASE TESTSUITE BEFORE-EACH`.split(/\s+/));
const TOKEN = /(\*>.*$)|("(?:[^"]|"")*"?|'(?:[^']|'')*'?)|([A-Za-z0-9][A-Za-z0-9-]*)|([^A-Za-z0-9"'*]+|\*)/g;

/** One line of COBOL as HTML. */
export function cobolLine(line) {
  if (/^.{6}[*/]/.test(line)) return `<span class="c">${esc(line)}</span>`;
  return line.replace(TOKEN, (m, com, str, word) => {
    if (com) return `<span class="c">${esc(com)}</span>`;
    if (str) return `<span class="s">${esc(str)}</span>`;
    if (!word) return esc(m);
    if (WORDS.has(word.toUpperCase())) return `<span class="k">${word}</span>`;
    return /^\d+$/.test(word) ? `<span class="n">${word}</span>` : word;
  });
}

/** COBOL as HTML, one block per line, so a line can carry a class: mark(lineNo) -> class or "". */
export const cobol = (text, mark = () => "") => text.replace(/\n$/, "").split("\n")
  .map((l, i) => `<span class="ln ${mark(i + 1) || ""}" data-l="${i + 1}">${cobolLine(l)}</span>`).join("");

/** Turns an empty element into an editor. onChange runs a moment after the last keystroke. */
export function editor(el, { label, onChange, wait = 180 }) {
  el.classList.add("editor");
  el.innerHTML = `<div class="in"><pre aria-hidden="true"></pre><textarea spellcheck="false" autocapitalize="off" autocomplete="off" autocorrect="off" wrap="off"></textarea></div>`;
  const pre = $("pre", el), area = $("textarea", el);
  area.setAttribute("aria-label", label);
  let mark, timer;
  const paint = () => { pre.innerHTML = cobol(area.value + "\n ", mark); };
  area.addEventListener("input", () => { mark = undefined; paint(); clearTimeout(timer); timer = setTimeout(() => onChange(area.value), wait); });
  return {
    area, pre,
    get text() { return area.value; },
    set(text) { area.value = text; mark = undefined; paint(); el.scrollTo(0, 0); clearTimeout(timer); onChange(text); },
    mark(fn) { mark = fn; paint(); },
    line(n) { return $(`[data-l="${n}"]`, pre); },
    show(n) { const l = this.line(n); if (l) el.scrollTo({ top: l.offsetTop - el.clientHeight / 3, behavior: "smooth" }); },
  };
}

/** A Rust module built from site/wasm: JSON in, JSON out. */
export async function loadWasm(url) {
  const { instance } = await WebAssembly.instantiate(await (await fetch(url)).arrayBuffer(), {});
  const e = instance.exports, enc = new TextEncoder(), dec = new TextDecoder();
  return (request) => {
    const bytes = enc.encode(JSON.stringify(request)), p = e.alloc(bytes.length);
    new Uint8Array(e.memory.buffer, p, bytes.length).set(bytes);
    e.run(p, bytes.length);
    return JSON.parse(dec.decode(new Uint8Array(e.memory.buffer, e.out_ptr(), e.out_len())));
  };
}

/** CPython in the browser. */
export async function loadPython() {
  const base = "https://cdn.jsdelivr.net/pyodide/v0.27.7/full/";
  const { loadPyodide } = await import(base + "pyodide.mjs");
  return loadPyodide({ indexURL: base });
}

export const json = async (url) => {
  const r = await fetch(url);
  if (!r.ok) throw new Error(`${url}: ${r.status}`);
  return r.json();
};
