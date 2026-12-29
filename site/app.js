import { $, esc, cobol, editor, json, loadWasm } from "./kit.js";

const [site, cobolpp] = await Promise.all([json("data/site.json"), loadWasm("cobolpp.wasm")]);
$("[data-commit]").textContent = site.commit.slice(0, 7);
$("[data-commit]").href = `https://github.com/cobolverse/cobolpp/commit/${site.commit}`;

// ---- the translator
const out = $("#out"), view = $("#view"), said = $("#said");
let program, made = "", showing = "cobol";
const NAMES = { cobol: "COBOL", output: "what it prints", report: "what verify says" };
const ASKS = { cobol: "the COBOL", output: "its output", report: "what verify says" };
const next = () => (showing === "cobol" ? "output" : showing === "output" && program.report ? "report" : "cobol");
function show() {
  $("#tab").textContent = NAMES[showing];
  view.textContent = `Show ${ASKS[next()]}`;
  out.innerHTML = showing === "cobol" ? cobol(made) : esc(program[showing]);
  out.classList.toggle("wrapped", showing === "report");
  out.scrollTo(0, 0);
}
view.onclick = () => { showing = next(); show(); };
const src = editor($("#src"), {
  label: "COBOL++ source",
  onChange(text) {
    const start = performance.now(), r = cobolpp({ source: text, path: program.file, copybooks: program.copybooks });
    const ms = Math.max(1, Math.round(performance.now() - start));
    view.hidden = text !== program.source;
    if (view.hidden) showing = "cobol";
    said.className = r.errors ? "bad" : "";
    if (r.errors) {
      const lines = new Set(r.errors.map((e) => Number(/:(\d+):\d+: /.exec(e)?.[1])));
      said.textContent = r.errors.join("\n");
      src.mark((n) => (lines.has(n) ? "hit" : ""));
      return;
    }
    src.mark();
    made = r.cobol;
    const count = (s) => s.trimEnd().split("\n").length;
    said.textContent = `${count(text)} lines of COBOL++ to ${count(made)} lines of COBOL in ${ms} ms.`;
    show();
  },
});
const pick = $("#pick");
pick.innerHTML = site.programs.map((p, i) => `<option value="${i}">${esc(p.title)}</option>`).join("");
pick.onchange = () => { program = site.programs[pick.value]; $("#file").textContent = program.file; showing = "cobol"; src.set(program.source); };
pick.onchange();

$("#promise").innerHTML = cobol($("#promise").textContent);

// ---- the belt: the order of "produce N" and "consume N" in that program's output
const steps = [...site.programs[0].output.matchAll(/(produce|consume) (\d+)/g)].map((m) => [m[1], m[2]]);
const belt = $("#belt"), box = (x, name, word) => `<g transform="translate(${x} 22)"><rect width="190" height="76" rx="12" fill="#7fd8e8"/><text x="95" y="33" text-anchor="middle" fill="#0d1f2b">${name}</text><text x="95" y="57" text-anchor="middle" fill="#0d1f2b" class="${word}"></text></g>`;
belt.innerHTML = `<path d="M190 60H910" stroke="#7fd8e8" stroke-width="3" stroke-dasharray="4 8"/><rect x="400" y="18" width="300" height="84" rx="14" fill="#16384a" stroke="#7fd8e8" stroke-width="3"/>
  <g class="tokens"></g>${box(0, "PRODUCER", "says-p")}${box(910, "CONSUMER", "says-c")}`;
const tokens = $(".tokens", belt), waiting = [];
let at = 0;
function place() {
  waiting.forEach((t, i) => { t.style.transform = `translate(${650 - i * 90}px, 60px)`; });
}
function step() {
  if (at === steps.length) { at = 0; tokens.innerHTML = ""; waiting.length = 0; }
  const [what, n] = steps[at++];
  if (what === "produce") {
    const g = document.createElementNS("http://www.w3.org/2000/svg", "g");
    g.innerHTML = `<circle r="29" fill="#ff7a4d"/><text text-anchor="middle" y="6" fill="#0d1f2b">${n}</text>`;
    g.style.cssText = "transition: transform .45s ease-in-out; transform: translate(150px, 60px)";
    tokens.append(g);
    g.getBoundingClientRect();
    waiting.push(g);
    $(".says-p", belt).textContent = `produce ${n}`;
  } else {
    const g = waiting.shift();
    if (g) { g.style.transform = "translate(960px, 60px)"; setTimeout(() => g.remove(), 460); }
    $(".says-c", belt).textContent = `consume ${n}`;
  }
  place();
}
for (let i = 0; i < 3; i++) step();
if (!matchMedia("(prefers-reduced-motion: reduce)").matches) setInterval(() => { if (!document.hidden) step(); }, 750);
