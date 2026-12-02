import "./build-proof-pages.mjs";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const repositoryRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const siteDirectory = path.join(repositoryRoot, "docs/visualizer");
const manifestPath = path.join(siteDirectory, "manifest.json");
const siteUrl = "https://maix00.github.io/BranchingProcess/";
const repositoryUrl = "https://github.com/maix00/BranchingProcess";
const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
const simulationDataPath = path.join(siteDirectory, "data/nbrw-frontier.json");
const simulationData = JSON.parse(fs.readFileSync(simulationDataPath, "utf8"));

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

const observations = [...simulationData.observations].sort((left, right) => left.scaled_time - right.scaled_time);
const parameters = simulationData.parameters;
assert(simulationData.schema_version === 1, "unsupported N-BRW simulation data schema");
assert(observations.length >= 2, "N-BRW simulation page needs at least two observation times");
assert(parameters.replicates >= 2, "N-BRW simulation page needs repeated trajectories for error estimates");
for (const observation of observations) {
  assert(Number.isFinite(observation.scaled_time) && Number.isFinite(observation.generation), "invalid N-BRW observation time");
  assert(Number.isFinite(observation.mean_scaled_frontier) && Number.isFinite(observation.normal_approx_95_half_width), "N-BRW observation is missing summary statistics");
  assert(observation.scaled_frontier_positions.length === parameters.replicates, "N-BRW replicate count does not match the parameter record");
}

const format = (value, digits = 3) => Number(value).toFixed(digits);
const chartWidth = 900;
const chartHeight = 470;
const plot = { left: 82, right: 858, top: 34, bottom: 366 };
const maximumTime = Math.max(...observations.map((item) => item.scaled_time));
const allYValues = observations.flatMap((item) => [
  item.mean_scaled_frontier - item.normal_approx_95_half_width,
  item.mean_scaled_frontier + item.normal_approx_95_half_width,
  item.theoretical_limit
]);
allYValues.push(-parameters.a, maximumTime - parameters.a);
const ySpan = Math.max(...allYValues) - Math.min(...allYValues);
const yMinimum = Math.min(...allYValues) - Math.max(0.06, ySpan * 0.12);
const yMaximum = Math.max(...allYValues) + Math.max(0.06, ySpan * 0.12);
const chartX = (value) => plot.left + (value / maximumTime) * (plot.right - plot.left);
const chartY = (value) => plot.bottom - ((value - yMinimum) / (yMaximum - yMinimum)) * (plot.bottom - plot.top);
const yTicks = Array.from({ length: 5 }, (_, index) => yMinimum + (yMaximum - yMinimum) * index / 4);
const yGrid = yTicks.map((value) => `<g><line class="chart-grid" x1="${plot.left}" y1="${chartY(value)}" x2="${plot.right}" y2="${chartY(value)}"/><text class="chart-label" x="${plot.left - 12}" y="${chartY(value) + 4}" text-anchor="end">${format(value, 2)}</text></g>`).join("");
const xTicks = [0, ...observations.map((item) => item.scaled_time)];
const xAxisLabels = [...new Set(xTicks)].sort((a, b) => a - b).map((value) => `<g><line class="chart-tick" x1="${chartX(value)}" y1="${plot.bottom}" x2="${chartX(value)}" y2="${plot.bottom + 5}"/><text class="chart-label" x="${chartX(value)}" y="${plot.bottom + 23}" text-anchor="middle">${format(value, 2)}</text></g>`).join("");
const theoryLine = `<line class="chart-theory" x1="${chartX(0)}" y1="${chartY(-parameters.a)}" x2="${chartX(maximumTime)}" y2="${chartY(maximumTime - parameters.a)}"/>`;
const observationMarks = observations.map((item) => {
  const x = chartX(item.scaled_time);
  const lower = chartY(item.mean_scaled_frontier - item.normal_approx_95_half_width);
  const upper = chartY(item.mean_scaled_frontier + item.normal_approx_95_half_width);
  const meanY = chartY(item.mean_scaled_frontier);
  return `<g><line class="chart-error" x1="${x}" y1="${lower}" x2="${x}" y2="${upper}"/><line class="chart-error" x1="${x - 7}" y1="${lower}" x2="${x + 7}" y2="${lower}"/><line class="chart-error" x1="${x - 7}" y1="${upper}" x2="${x + 7}" y2="${upper}"/><circle class="chart-point" cx="${x}" cy="${meanY}" r="6"><title>t=${format(item.scaled_time, 2)}: mean ${format(item.mean_scaled_frontier)}, normal-approximation half-width ${format(item.normal_approx_95_half_width)}</title></circle></g>`;
}).join("");
const simulationChart = `<svg class="simulation-chart" viewBox="0 0 ${chartWidth} ${chartHeight}" role="img" aria-labelledby="simulation-chart-title simulation-chart-description"><title id="simulation-chart-title">Repeated N-BRW frontier measurements and the t minus a reference</title><desc id="simulation-chart-description">Each point is the mean scaled minimum across ${parameters.replicates} independent trajectories. Vertical bars show 1.96 standard errors. The dashed line is the asymptotic reference t minus a.</desc>${yGrid}<line class="chart-axis" x1="${plot.left}" y1="${plot.bottom}" x2="${plot.right}" y2="${plot.bottom}"/><line class="chart-axis" x1="${plot.left}" y1="${plot.top}" x2="${plot.left}" y2="${plot.bottom}"/>${xAxisLabels}${theoryLine}${observationMarks}<text class="chart-axis-title" x="${(plot.left + plot.right) / 2}" y="${chartHeight - 16}" text-anchor="middle">scaled time t = n / log³ N</text><text class="chart-axis-title" x="22" y="${(plot.top + plot.bottom) / 2}" text-anchor="middle" transform="rotate(-90 22 ${(plot.top + plot.bottom) / 2})">scaled minimum Mₙ / log N</text><line class="chart-theory" x1="${plot.left + 12}" y1="${chartHeight - 44}" x2="${plot.left + 44}" y2="${chartHeight - 44}"/><text class="chart-legend" x="${plot.left + 52}" y="${chartHeight - 40}">reference t − a</text><line class="chart-error" x1="${plot.left + 180}" y1="${chartHeight - 51}" x2="${plot.left + 180}" y2="${chartHeight - 37}"/><line class="chart-error" x1="${plot.left + 174}" y1="${chartHeight - 51}" x2="${plot.left + 186}" y2="${chartHeight - 51}"/><line class="chart-error" x1="${plot.left + 174}" y1="${chartHeight - 37}" x2="${plot.left + 186}" y2="${chartHeight - 37}"/><circle class="chart-point" cx="${plot.left + 180}" cy="${chartHeight - 44}" r="5"/><text class="chart-legend" x="${plot.left + 193}" y="${chartHeight - 40}">mean ± 1.96 SE</text></svg>`;
const resultRows = observations.map((item) => `<tr><th scope="row">${format(item.scaled_time, 2)}</th><td>${item.generation}</td><td>${format(item.mean_scaled_frontier)}</td><td>± ${format(item.normal_approx_95_half_width)}</td><td>${format(item.sample_standard_deviation)}</td><td>${format(item.theoretical_limit)}</td></tr>`).join("");
const replicateHead = observations.map((item) => `<th scope="col">t = ${format(item.scaled_time, 2)}</th>`).join("");
const replicateRows = Array.from({ length: parameters.replicates }, (_, index) => `<tr><th scope="row">${index + 1}</th>${observations.map((item) => `<td>${format(item.scaled_frontier_positions[index], 4)}</td>`).join("")}</tr>`).join("");
const scaledTimes = observations.map((item) => format(item.scaled_time, 2)).join(" ");
const simulationHtml = `<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <title>N-BRW Monte Carlo simulation — BranchingProcess</title>
    <meta name="description" content="A reproducible, offline Monte Carlo illustration of the N-branching random walk frontier, with fixed seeds, repeated trajectories, uncertainty summaries, and downloadable data.">
    <meta name="robots" content="index,follow">
    <link rel="canonical" href="${siteUrl}simulation/">
    <meta property="og:title" content="N-BRW Monte Carlo simulation — BranchingProcess">
    <meta property="og:description" content="Precomputed, reproducible N-branching random walk frontier samples and uncertainty summaries.">
    <meta property="og:url" content="${siteUrl}simulation/">
    <link rel="icon" href="../favicon.svg" type="image/svg+xml">
    <link rel="stylesheet" href="../site.css">
    <style>
      .simulation-page { max-width: 980px; padding-block: 64px 90px; }
      .simulation-page h1 { max-width: 800px; margin-bottom: 17px; font-size: clamp(40px, 6vw, 62px); font-weight: 500; letter-spacing: -.05em; line-height: 1.05; }
      .simulation-page h2 { margin: 44px 0 12px; font-size: 25px; font-weight: 600; }
      .simulation-page p, .simulation-page li { color: var(--site-muted); line-height: 1.7; }
      .simulation-page .lede { max-width: 780px; margin-bottom: 18px; font-size: 18px; }
      .simulation-callout { padding: 17px 20px; border-left: 3px solid var(--site-teal); background: var(--site-white); }
      .simulation-callout strong { color: var(--site-ink); }
      .simulation-chart-wrap { margin: 28px 0 12px; padding: 15px 12px 8px; border: 1px solid var(--site-line); background: var(--site-white); }
      .simulation-chart { display: block; width: 100%; height: auto; overflow: visible; }
      .chart-grid { stroke: #e3e9e6; stroke-width: 1; }
      .chart-axis, .chart-tick { stroke: #83928e; stroke-width: 1; }
      .chart-label { fill: #657572; font: 12px system-ui, sans-serif; }
      .chart-axis-title { fill: #304440; font: 13px system-ui, sans-serif; }
      .chart-theory { stroke: #425954; stroke-width: 2; stroke-dasharray: 7 6; }
      .chart-error { stroke: #167a74; stroke-width: 2; }
      .chart-point { fill: #167a74; stroke: #fff; stroke-width: 2; }
      .chart-legend { fill: #52635f; font: 12px system-ui, sans-serif; }
      .simulation-page figure { margin-inline: 0; }
      .simulation-page figcaption { margin-top: 9px; color: var(--site-muted); font-size: 12px; line-height: 1.6; }
      .simulation-table-wrap { overflow-x: auto; margin: 18px 0; }
      .simulation-table { width: 100%; border-collapse: collapse; font-size: 14px; }
      .simulation-table th, .simulation-table td { padding: 10px 12px; border-bottom: 1px solid var(--site-line); text-align: right; white-space: nowrap; }
      .simulation-table thead th { color: var(--site-muted); font-size: 11px; letter-spacing: .05em; text-transform: uppercase; }
      .simulation-table th:first-child, .simulation-table td:first-child { text-align: left; }
      .simulation-page details { margin: 20px 0; }
      .simulation-page summary { color: var(--site-teal); cursor: pointer; font-weight: 650; }
      .simulation-page pre { padding: 15px; overflow-x: auto; background: #e9efeb; color: #234d56; font-size: 12px; line-height: 1.6; white-space: pre-wrap; }
      .simulation-meta { display: flex; flex-wrap: wrap; gap: 8px 18px; padding: 14px 0; color: var(--site-muted); font-size: 12px; }
      .simulation-meta strong { color: var(--site-ink); }
      @media (max-width: 600px) { .simulation-page { padding-top: 44px; } .simulation-chart-wrap { margin-inline: -12px; padding-inline: 2px; } .chart-label { font-size: 19px; } .chart-axis-title { font-size: 19px; } .chart-legend { font-size: 15px; } .simulation-table { font-size: 12px; } .simulation-table th, .simulation-table td { padding: 8px 9px; } }
    </style>
  </head>
  <body>
    <a class="skip-link" href="#main">Skip to content</a>
    <header class="site-header"><a class="wordmark" href="../">Branching<span>Process</span></a><nav aria-label="Main navigation"><a href="../mathematics/">Mathematics</a><a href="../api/">Lean API</a><a href="../lab/">Interactive lab</a><a aria-current="page" href="./">N-BRW simulation</a><a href="${repositoryUrl}">GitHub ↗</a></nav></header>
    <main id="main" class="simulation-page wrap">
      <p class="eyebrow">Offline Monte Carlo · precomputed for GitHub Pages</p>
      <h1>N-branching random walk frontier</h1>
      <p class="lede">This page reports a small, fixed-seed Monte Carlo experiment for the non-Poisson model in the dissertation appendix. The simulation runs offline; this static page only displays its committed results.</p>
      <p class="simulation-callout"><strong>Scope.</strong> A finite-size experiment illustrates the predicted scale. It is not proof of the asymptotic theorem, and its error bars describe Monte Carlo variation across the listed independent trajectories.</p>
      <h2>Model and scaling</h2>
      <p>Start with ⌊N<sup>a</sup>⌋ particles at position 0. Each parent has 1 + B children, where B is Bernoulli with q = exp(1/π²) − 1. Child displacements are independent Normal(2/π², 2/π²) variables, independent of B. At each generation, retain the N leftmost children when more than N are present.</p>
      <p>For each scaled time t, the observation is the minimum position M<sub>⌊t log³ N⌋</sub> divided by log N. In this parameter choice, the theorem's reference value −a + (π²/2)σ²t simplifies to t − a.</p>
      <div class="simulation-meta"><span><strong>N</strong> ${parameters.N.toLocaleString("en-US")}</span><span><strong>a</strong> ${parameters.a}</span><span><strong>replicates</strong> ${parameters.replicates}</span><span><strong>master seed</strong> ${parameters.seed}</span><span><strong>Python</strong> ${escapeHtml(simulationData.randomness.python_version)}</span><span><strong>run time</strong> ${format(simulationData.cost.elapsed_seconds, 2)} s on the data-producing host</span></div>
      <figure><div class="simulation-chart-wrap">${simulationChart}</div><figcaption>Points are replicate means. Bars show mean ± 1.96 standard errors, a descriptive normal approximation rather than an exact finite-sample confidence interval. The same trajectories are measured at each t, so the plotted time points are correlated.</figcaption></figure>
      <h2>Precomputed observations</h2>
      <div class="simulation-table-wrap"><table class="simulation-table"><thead><tr><th scope="col">Scaled time t</th><th scope="col">Generation n</th><th scope="col">Mean Mₙ/log N</th><th scope="col">Approx. 95% half-width</th><th scope="col">Sample SD</th><th scope="col">Reference t − a</th></tr></thead><tbody>${resultRows}</tbody></table></div>
      <details><summary>Show all scaled frontier values by replicate</summary><div class="simulation-table-wrap"><table class="simulation-table"><thead><tr><th scope="col">Replicate</th>${replicateHead}</tr></thead><tbody>${replicateRows}</tbody></table></div></details>
      <h2>Reproduce the data</h2>
      <p>Run the standard-library Python CLI from the repository root. It checks a conservative upper bound of 2 × N × max(n) × replicates candidate positions before starting; the default budget is 50 million. The recorded seed and Python version identify the random streams and implementation used here.</p>
      <pre><code>python3 scripts/simulate_nbrw_frontier.py --N ${parameters.N} --a ${parameters.a} --t ${scaledTimes} --replicates ${parameters.replicates} --seed ${parameters.seed} --output docs/visualizer/data/nbrw-frontier.json</code></pre>
      <p><a href="../data/nbrw-frontier.json">Download the precomputed JSON data</a> · <a href="https://github.com/maix00/BranchingProcess/blob/main/scripts/simulate_nbrw_frontier.py">Simulation source</a> · <a href="https://github.com/maix00/BranchingProcess/blob/main/Probability/BranchingRandomWalk/Selection/NSelection/EndpointDeviation/Endpoint/Sequence/L2Limit.lean">Formal endpoint theorem source</a></p>
      <p class="page-nav"><a href="../">Project overview</a><span>/</span><a href="../mathematics/">Mathematical index</a><span>/</span><a href="../lab/">Interactive lab</a></p>
    </main>
    <footer class="site-footer wrap"><a class="wordmark" href="../">Branching<span>Process</span></a><p>Open source Lean formalization · Apache-2.0</p><div><a href="${repositoryUrl}">Repository</a><a href="../mathematics/">Theorem map</a></div></footer>
  </body>
</html>
`;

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
    <header class="site-header"><a class="wordmark" href="../">Branching<span>Process</span></a><nav aria-label="Main navigation"><a href="../mathematics/">Mathematics</a><a aria-current="page" href="./">Lean API</a><a href="../lab/">Interactive lab</a><a href="../simulation/">N-BRW simulation</a><a href="${repositoryUrl}">GitHub ↗</a></nav></header>
    <main id="main" class="document-page wrap">
      <p class="eyebrow">Selected declarations · generated from manifest.json</p>
      <h1>Lean API index</h1>
      <p class="lede">A curated, source-linked index of the definitions and theorems used by the project’s interactive examples. The Pages workflow checks each declared Lean name before publishing. This is a selected index, not exhaustive generated API documentation.</p>
      <p class="page-nav"><a href="../">Project overview</a><span>/</span><a href="../mathematics/">Mathematical index</a><span>/</span><a href="../lab/">Interactive lab</a><span>/</span><a href="../simulation/">N-BRW simulation</a></p>
${entries}
    </main>
    <footer class="site-footer wrap"><a class="wordmark" href="../">Branching<span>Process</span></a><p>Lean 4 · Mathlib · Apache-2.0</p><div><a href="${repositoryUrl}">Repository</a><a href="../mathematics/">Theorem map</a></div></footer>
  </body>
</html>
`;

fs.mkdirSync(path.join(siteDirectory, "api"), { recursive: true });
fs.writeFileSync(path.join(siteDirectory, "api/index.html"), apiHtml);
fs.mkdirSync(path.join(siteDirectory, "simulation"), { recursive: true });
fs.writeFileSync(path.join(siteDirectory, "simulation/index.html"), simulationHtml);
fs.writeFileSync(path.join(siteDirectory, "robots.txt"), `User-agent: *\nAllow: /\n\nSitemap: ${siteUrl}sitemap.xml\n`);

const routes = ["", "mathematics/", "api/", "lab/", "simulation/", "proofs/", "proofs/endpoint/", "proofs/single-root/", "proofs/speed/"];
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
  path.join(siteDirectory, "lab/index.html"),
  path.join(siteDirectory, "simulation/index.html"),
  ...["", "endpoint/", "single-root/", "speed/"].map(route => path.join(siteDirectory, "proofs", route, "index.html"))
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
const simulationPage = fs.readFileSync(path.join(siteDirectory, "simulation/index.html"), "utf8");
assert(simulationPage.includes("N-branching random walk frontier") && simulationPage.includes("normal approximation"), "simulation page is missing its model or uncertainty explanation");
assert(!/<script\b/i.test(simulationPage), "precomputed simulation page must remain readable without JavaScript");
const robots = fs.readFileSync(path.join(siteDirectory, "robots.txt"), "utf8");
assert(robots.includes(`Sitemap: ${siteUrl}sitemap.xml`), "robots.txt does not reference the sitemap");
const sitemap = fs.readFileSync(path.join(siteDirectory, "sitemap.xml"), "utf8");
for (const route of routes) assert(sitemap.includes(`<loc>${siteUrl}${route}</loc>`), `sitemap is missing route ${route}`);
console.log(`Generated API index (${manifest.objects.length} declarations), N-BRW simulation page, robots.txt, and sitemap.xml.`);
