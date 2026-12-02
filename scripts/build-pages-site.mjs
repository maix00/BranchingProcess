import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const repositoryRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const siteDirectory = path.join(repositoryRoot, "docs/visualizer");
const manifestPath = path.join(siteDirectory, "manifest.json");
const siteUrl = "https://maix00.github.io/BranchingProcess/";
const repositoryUrl = "https://github.com/maix00/BranchingProcess";
const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));

function escapeHtml(value) {
  return String(value ?? "").replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;").replaceAll("'", "&#39;");
}

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

assert(manifest.site.repository === repositoryUrl, "manifest repository URL does not match this site");
assert(Array.isArray(manifest.objects) && manifest.objects.length > 0, "manifest has no selected declarations");
for (const item of manifest.objects) {
  assert(item.status === "verified", `${item.id} is not marked verified`);
  assert(item.leanName && item.source && item.summary && item.statement, `${item.id} is missing API index metadata`);
  assert(fs.existsSync(path.join(repositoryRoot, item.source)), `source file is missing for ${item.id}: ${item.source}`);
}

const entries = manifest.objects.map((item) => {
  const source = `${repositoryUrl}/blob/main/${item.source}`;
  const dependencies = (item.dependencies ?? []).map((name) => `<li><code>${escapeHtml(name)}</code></li>`).join("");
  return `
      <article class="api-entry" id="${escapeHtml(item.id)}">
        <p class="api-kind">${escapeHtml(item.kind)} · ${escapeHtml(item.status)}</p>
        <h2>${escapeHtml(item.title)}</h2>
        <p class="lean-name"><code>${escapeHtml(item.leanName)}</code></p>
        <p>${escapeHtml(item.summary)}</p>
        <p><strong>Statement sketch</strong></p><pre><code>${escapeHtml(item.statement)}</code></pre>
        <p class="api-module">Module: <code>${escapeHtml(item.module)}</code></p>
        <a href="${escapeHtml(source)}">Open Lean source ↗</a>
${dependencies ? `        <details><summary>Dependencies named in the manifest</summary><ul>${dependencies}</ul></details>` : ""}
      </article>`;
}).join("\n");

const apiHtml = `<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <title>Selected Lean API — BranchingProcess</title>
    <meta name="description" content="Source-linked Lean declarations selected from the BranchingProcess manifest. Each entry includes its Lean name, module, statement sketch, dependencies, and source file.">
    <meta name="robots" content="index,follow">
    <link rel="canonical" href="${siteUrl}api/">
    <meta property="og:title" content="Selected Lean API — BranchingProcess">
    <meta property="og:description" content="Manifest-selected definitions and theorems with links to their Lean source.">
    <meta property="og:url" content="${siteUrl}api/">
    <link rel="icon" href="../favicon.svg" type="image/svg+xml">
    <link rel="stylesheet" href="../site.css">
    <style>
      .api-entry { padding: 28px 0; border-top: 1px solid var(--site-line); }
      .api-entry h2 { margin: 0 0 5px; font-size: 25px; }
      .api-entry > p { color: var(--site-muted); font-size: 14px; }
      .api-kind { color: var(--site-teal) !important; font-size: 11px !important; font-weight: 700; letter-spacing: .1em; text-transform: uppercase; }
      .api-entry .lean-name code, .api-entry pre { overflow-wrap: anywhere; }
      .api-entry pre { padding: 13px; overflow-x: auto; background: #e9efeb; color: #234d56; font-size: 12px; line-height: 1.55; white-space: pre-wrap; }
      .api-module { font-size: 12px !important; }
      .api-entry details { margin-top: 16px; color: var(--site-muted); font-size: 12px; }
      .api-entry details ul { display: grid; gap: 5px; padding-left: 20px; overflow-wrap: anywhere; }
    </style>
  </head>
  <body>
    <a class="skip-link" href="#main">Skip to content</a>
    <header class="site-header"><a class="wordmark" href="../">Branching<span>Process</span></a><nav aria-label="Main navigation"><a href="../mathematics/">Mathematics</a><a aria-current="page" href="./">Lean API</a><a href="../lab/">Interactive lab</a><a href="${repositoryUrl}">GitHub ↗</a></nav></header>
    <main id="main" class="document-page wrap">
      <p class="eyebrow">Selected declarations · generated from manifest.json</p>
      <h1>Lean API index</h1>
      <p class="lede">A curated, source-linked index of the definitions and theorems used by the project’s interactive examples. The Pages workflow checks each declared Lean name before publishing. This is a selected index, not exhaustive generated API documentation.</p>
      <p class="page-nav"><a href="../">Project overview</a><span>/</span><a href="../mathematics/">Mathematical index</a><span>/</span><a href="../lab/">Interactive lab</a></p>
${entries}
    </main>
    <footer class="site-footer wrap"><a class="wordmark" href="../">Branching<span>Process</span></a><p>Lean 4 · Mathlib · Apache-2.0</p><div><a href="${repositoryUrl}">Repository</a><a href="../mathematics/">Theorem map</a></div></footer>
  </body>
</html>
`;

fs.mkdirSync(path.join(siteDirectory, "api"), { recursive: true });
fs.writeFileSync(path.join(siteDirectory, "api/index.html"), apiHtml);
fs.writeFileSync(path.join(siteDirectory, "robots.txt"), `User-agent: *\nAllow: /\n\nSitemap: ${siteUrl}sitemap.xml\n`);

const routes = ["", "mathematics/", "api/", "lab/"];
const sitemapEntries = routes.map((route) => `  <url><loc>${siteUrl}${route}</loc></url>`).join("\n");
fs.writeFileSync(path.join(siteDirectory, "sitemap.xml"), `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${sitemapEntries}\n</urlset>\n`);

function localTarget(fromFile, target) {
  const url = new URL(target, `${siteUrl}${path.relative(siteDirectory, fromFile).replaceAll(path.sep, "/")}`);
  if (url.origin !== new URL(siteUrl).origin) return null;
  const siteBasePath = new URL(siteUrl).pathname;
  assert(url.pathname.startsWith(siteBasePath), `local link escapes the project site: ${target}`);
  const relative = decodeURIComponent(url.pathname.slice(siteBasePath.length));
  const destination = path.join(siteDirectory, relative);
  return url.pathname.endsWith("/") ? path.join(destination, "index.html") : destination;
}

const htmlFiles = [
  path.join(siteDirectory, "index.html"),
  path.join(siteDirectory, "mathematics/index.html"),
  path.join(siteDirectory, "api/index.html"),
  path.join(siteDirectory, "lab/index.html")
];
for (const file of htmlFiles) {
  assert(fs.existsSync(file), `missing page: ${path.relative(siteDirectory, file)}`);
  const html = fs.readFileSync(file, "utf8");
  assert(/<title>[^<]+<\/title>/.test(html), `missing title in ${path.relative(siteDirectory, file)}`);
  assert(/<meta name="description" content="[^"]+"/.test(html), `missing description in ${path.relative(siteDirectory, file)}`);
  assert(/<meta name="robots" content="index,follow"/.test(html), `missing indexable robots directive in ${path.relative(siteDirectory, file)}`);
  assert(/<link rel="canonical" href="https:\/\/maix00\.github\.io\/BranchingProcess\//.test(html), `missing canonical in ${path.relative(siteDirectory, file)}`);
  for (const [, target] of html.matchAll(/(?:href|src)="([^"]+)"/g)) {
    const resolved = localTarget(file, target);
    if (resolved) assert(fs.existsSync(resolved), `broken local link in ${path.relative(siteDirectory, file)}: ${target}`);
  }
}

const homeHtml = fs.readFileSync(htmlFiles[0], "utf8");
assert(homeHtml.includes("Lean 4 + Mathlib") && homeHtml.includes("Galton"), "homepage is missing its core project description");
const robots = fs.readFileSync(path.join(siteDirectory, "robots.txt"), "utf8");
assert(robots.includes(`Sitemap: ${siteUrl}sitemap.xml`), "robots.txt does not reference the sitemap");
const sitemap = fs.readFileSync(path.join(siteDirectory, "sitemap.xml"), "utf8");
for (const route of routes) assert(sitemap.includes(`<loc>${siteUrl}${route}</loc>`), `sitemap is missing route ${route}`);
console.log(`Generated API index (${manifest.objects.length} declarations), robots.txt, and sitemap.xml.`);
