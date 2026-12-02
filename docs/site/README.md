# Catalogue, distribution and experiment embedding

Build all static pages with `node scripts/build-pages-site.mjs`. No simulation,
package installation, model API, browser or network access is used by that build.

## Add mathematical content

`catalogue.json` owns the topic vocabulary and explicit classifications for
selected declarations from `docs/visualizer/manifest.json`. Readable-proof records
in `docs/proofs/pilot.json` own their full `leanName`, topic ids and selected
catalogue dependencies. Add a proof record and reviewed source/TeX metadata, then
build: the homepage counts, topic/result pages, search index and sitemap follow
automatically. There is no featured-theorem list in homepage code.

Multiple topics are allowed. Missing classifications, unknown topics, empty
topics and unresolved catalogue dependencies fail the build. Topic membership
and selected dependency edges are editorial metadata, not semantic inference or
a complete kernel dependency graph. Published-main declarations and pinned
preflight mathematical snapshots retain different status/version labels.

Primary flow: Home → topic → result → readable proof or formal declaration.
Result/proof pages expose cross-topic links and selected dependencies. Proof
symbol links use explicit scope and link to the generic parameter glossary and
back to using steps/diagrams. Global Find a result searches the small static
index; with no JS all entries remain searchable through browser Find. Install
and use is one global-navigation link away. The old `/lab/` and `/simulation/`
HTML pages are intentionally deleted and return 404; no replacement standalone
simulation page or archive is generated.

## Independent numerical tools and portable artifacts

The Python package is `simulation/`, not part of website runtime/build. Its core
wheel has no runtime dependencies. Matplotlib is an optional plotting extra.
`branchingprocess-compare-a` emits `research-experiment-v1` JSON, its schema and
optionally an SVG. The producer ships the authoritative artifact schema as a
package resource. Experiments include a question, model conditions, units,
parameters, source/package versions, master and replicate seeds, repetitions,
uncertainty, limitations, raw runs and a reproduction command.

Copy a completed artifact directory to `docs/visualizer/experiments/`; register
its relative JSON path and topic/proof associations in `catalogue.json`.
`scripts/docs/experiment-embed.mjs` consumes that data and renders the table,
metadata and lazy static image; it never imports or executes the Python package.
An optional video asset uses controls and `preload=none`, no autoplay. A static
SVG/table is the no-JS/reduced-motion fallback. No figure is used as a proof.

The delivered numerical component asks about the early-time transient from a
deterministic zero initial condition, compared with the strictly positive-time
endpoint reference. It has two actual seeded cases (N=256, a=0 and 0.5; twelve
repeats each), twenty precomputed SVG frames, raw observations and descriptive
uncertainty. Time coordinates use realized integer generations; requested times
and rounding remain separately recorded. It does not estimate infinite-time
speed or prove a rate. Its model checks are analytic, not a Lean-verified bridge.

`frontier-trajectory-v1` is a numerical contract owned by the simulation producer.
`scripts/docs/numerical-trajectory.mjs` adapts its model, units, seeds, uncertainty,
raw summaries and frames to HTML. The generic `sequence-embed.mjs` / native
`sequence-player.js` supply only frame presentation: explicit Play/Pause,
Previous/Next, keyboard slider, no autoplay, and manual navigation under reduced
motion. Without JS each numerical case shows its complete final trajectory and
retains the full numerical table. Every animation frame is already computed;
there is no browser simulation.

Proof diagrams remain separate mathematical content. The entrance argument uses
a static two-panel SVG in `docs/proofs/figures/`, mapped to the reviewed proof
and its parameter guide. A numerical trajectory is not used as a proof diagram.
Animation is optional for proofs only when the changing mathematical relation
itself is more informative than the static view; sequential reveal alone is not
a reason to animate.

`node scripts/export-math-sequence.mjs --input ARTIFACT_DIRECTORY --output
component.html` exports numerical frames, methods, raw-data links, CSS and player
into a single offline HTML file. The website supplies a downloadable ZIP of that
file. It can be opened directly or embedded by iframe in another document without
the website or Python package. No external resources are fetched on load.
The old small error-bar comparison is retained under the package's examples as
an installation diagnostic and is not published as a research figure.

## Source/derived-file boundaries

```
Algebra/, Analysis/, Combinatorics/, Probability/, ...  Lean public source roots
BranchingProcessTest/, LiteratureProofTest/           required/advisory proof tests
simulation/src/branchingprocess_sim/                   independent numerical package
  cli.py, trajectory.py, artifacts.py                 model, question, export layers
  *.schema.json                                       portable producer contracts
docs/site/                                            catalogue/release metadata and guide
docs/proofs/                                          reviewed prose, source snapshots, parameters
scripts/build-pages-site.mjs                          build/validation entry point
scripts/build-proof-pages.mjs, build-catalogue.mjs     content adapters/generators
scripts/docs/                                         reusable HTML, math, annotations, experiment UI
scripts/docs/merlean_vendor/                           pinned licensed lexical extractor
scripts/docs/math-renderer/                            optional pinned KaTeX regeneration tool
docs/visualizer/                                       deployable static tree
  topics/, results/, proofs/, api/, search/, install/   generated HTML/metadata
  experiments/, downloads/                            copied versioned package artifacts
  site.css, catalogue.css, local-time.js, search.js     presentation/progressive enhancement
```

Generated HTML and download copies are checked in for Pages and review; edit
the source records, not both source and generated copies. `topics/` and `results/`
are generator-owned and cleaned on build, so removed classifications leave no
stale pages. Existing unrelated static assets and reproducible data are retained.
No Lean import/module or public API is moved to match the website taxonomy.
Future major Lean reorganization needs a separate import/consumer migration plan.

## Time display

Only explicit instants use `<time data-local-time datetime="...Z">`. The native
HTML fallback says UTC; the original UTC/source timestamp remains in attributes.
`local-time.js` uses the visitor's Intl device time zone and includes its name
and UTC offset. Calendar dates are never inferred or converted. The source
snapshot date is not a claim about deployment time or mathematical discovery.

## Validation

The required full check also runs the static build/link checks and Node component
regressions; all existing Lean build, proof regression, import and style checks
remain in place. For optional browser QA, install Playwright in a separate test
environment and run `python scripts/verify-docs-browser.py --base SITE_URL
--chromium PATH_TO_CHROMIUM`. It covers all sitemap routes at desktop/mobile
widths without JavaScript, keyboard glossary navigation, search, the embedded
artifact, removed URLs, and winter/summer device-zone offsets in Taipei, Paris
and New York. It is not a runtime or package dependency.
