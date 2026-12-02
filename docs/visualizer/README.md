# BranchingProcess static website

The deployable static tree is generated with:

```sh
node scripts/build-pages-site.mjs
```

See [the catalogue author guide](../site/README.md) for explicit topic
classifications, result/proof source records, the navigation model, portable
experiment schema, directory boundaries and validation commands.

The site uses `/BranchingProcess/` as its project prefix. To preview it locally,
serve a parent directory containing a `BranchingProcess` symlink to this
`docs/visualizer` directory, then open `/BranchingProcess/` on that server.
The global navigation exposes Topics, Find a result, and Install and use.
All core text, formulas, links and experiment tables are static HTML.

`manifest.json` selects formal declarations and dependencies. The required
`scripts/check-visualizer-manifest.mjs` check asks Lean to `#check` every selected
declaration. `docs/site/catalogue.json` explicitly classifies these declarations;
`docs/proofs/pilot.json` adds reviewed proofs and their classifications. The
build generates the homepage, topics, results, search, installation guide,
proof/API pages and sitemap from those sources.

The standalone `/lab/` and `/simulation/` HTML routes have been permanently
deleted. Their old JavaScript and reproducible JSON data are retained as assets
for reuse; they do not provide a second navigation or executable web simulation.
The numerical package lives independently under `simulation/`. It generates
versioned precomputed JSON/SVG artifacts; the generic HTML component consumes
copies under `experiments/` without importing or running the producer. No
experiment is a substitute for a mathematical proof.

Only marked timestamps are enhanced to the visitor's device zone. Without
JavaScript they explicitly display UTC; calendar dates are not converted.
