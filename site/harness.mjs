// Opens a built site in Chrome and fails on any script error, failed request, sideways
// scrolling on a phone, or failed step. Used by check.mjs. SHOTS=dir keeps screenshots;
// PYODIDE_DIR=dir serves Pyodide from an unpacked npm package instead of the CDN.
import { createServer } from "node:http";
import { readFile, mkdir } from "node:fs/promises";
import { createRequire } from "node:module";
import { join, extname, normalize } from "node:path";
import assert from "node:assert/strict";

const require = createRequire(import.meta.url);
const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".mjs": "text/javascript", ".css": "text/css", ".json": "application/json",
  ".wasm": "application/wasm", ".svg": "image/svg+xml", ".woff2": "font/woff2", ".jpg": "image/jpeg", ".png": "image/png" };

export async function check(dir, steps) {
  let chromium, options = {};
  try { ({ chromium } = require("playwright")); } catch { ({ chromium } = require("playwright-core")); options = { channel: "chrome" }; }
  const server = createServer(async (req, res) => {
    let path = decodeURIComponent(new URL(req.url, "http://x").pathname);
    if (path.endsWith("/")) path += "index.html";
    try {
      const body = await readFile(join(dir, normalize(path)));
      res.writeHead(200, { "content-type": TYPES[extname(path)] || "text/plain; charset=utf-8" }).end(body);
    } catch { res.writeHead(404).end(); }
  }).listen(0);
  const url = `http://localhost:${server.address().port}/`;
  const browser = await chromium.launch({ ...options, args: ["--use-gl=angle", "--use-angle=swiftshader", "--enable-unsafe-swiftshader"] });
  const { SHOTS, PYODIDE_DIR } = process.env;
  if (SHOTS) await mkdir(SHOTS, { recursive: true });
  let failed = 0;
  try {
    for (const [name, viewport] of [["desktop", { width: 1280, height: 800 }], ["phone", { width: 390, height: 844 }]]) {
      const page = await browser.newPage({ viewport });
      const problems = [];
      page.on("pageerror", (e) => problems.push(`script error: ${e.message}`));
      page.on("console", (m) => m.type() === "error" && problems.push(`console: ${m.text()}`));
      page.on("response", (r) => r.status() >= 400 && problems.push(`${r.status()} ${r.url()}`));
      if (PYODIDE_DIR) await page.route("https://cdn.jsdelivr.net/pyodide/**", async (route) => {
        const file = route.request().url().split("/").pop();
        await route.fulfill({ body: await readFile(join(PYODIDE_DIR, file)), contentType: TYPES[extname(file)] || "application/octet-stream", headers: { "access-control-allow-origin": "*" } });
      });
      try {
        await page.goto(url);
        await steps(page, name, assert);
        const over = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
        if (over > 0) problems.push(`the page scrolls sideways by ${over}px`);
      } catch (e) { problems.push(e.message); }
      if (SHOTS) await page.screenshot({ path: join(SHOTS, `${name}.png`), fullPage: true });
      console.log(`${name}: ${problems.length ? "FAILED" : "ok"}`);
      for (const p of problems) { failed++; console.log(`  ${p}`); }
      await page.close();
    }
  } finally { await browser.close(); server.close(); }
  process.exit(failed ? 1 : 0);
}
