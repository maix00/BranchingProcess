# BranchingProcess Lab

This directory is a static, manifest-driven visual documentation prototype for
the Lean library. It keeps three layers separate:

- `manifest.json` selects the definitions and theorems shown by the site.
- `app.js` renders the selected declarations and runs seeded browser demos.
- `scripts/check-visualizer-manifest.mjs` asks the pinned Lean project to
  `#check` every selected declaration before a Pages build.

The browser demos are executable illustrations. They are not substitutes for
measure-theoretic proofs or for the open asymptotic theorems recorded in the
formalization checklist.

## Local preview

From the Lean package directory (`lean/` in this repository and the repository
root in the standalone package):

```sh
node scripts/check-visualizer-manifest.mjs
python3 -m http.server 4173 --directory docs/visualizer
```

Open <http://localhost:4173> for the static project overview. The interactive
lab is at <http://localhost:4173/lab/>. Query parameters can select a surface
directly in the lab:

```text
lab/?page=library&object=walk-position
lab/?page=simulation&demo=corridor&object=m2-energy
```

To add another page entry, add an object to `manifest.json`, include its exact
Lean name and module, then optionally attach it to a demo's `objects` list.
The library index, inspector, dependency list, and source link are generated
from the same entry.

The Pages workflow runs `node scripts/build-pages-site.mjs` after checking the
Lean declarations. It generates the selected declaration index at `/api/`,
the precomputed N-BRW Monte Carlo page at `/simulation/`, plus `robots.txt` and
`sitemap.xml`; run it locally after changing the manifest or simulation JSON to
preview the same files. The simulation page never executes the Monte Carlo in
the browser. Regenerate its committed data offline with the standard-library
CLI from the repository root:

```sh
python3 scripts/simulate_nbrw_frontier.py --N 1000 --a 0.5 --t 0.2 0.4 0.6 \
  --replicates 24 --seed 20261202 \
  --output docs/visualizer/data/nbrw-frontier.json
python3 -m unittest scripts.test_nbrw_simulation -v
```

The experiment reports variation across independent trajectories; it is an
illustration, not theorem evidence. The JSON records the model, parameters,
seed derivation, Python version, sample standard deviation, standard error,
descriptive normal-approximation interval, candidate-position count, and local
elapsed time.

The current site is generated through `scripts/build-pages-site.mjs` from the
catalogue and proof records. See `docs/site/README.md` for the directory boundary
and authoring workflow. The standalone lab and simulation HTML routes have been
retired; existing code/data assets are retained for reuse, not linked as a gallery.
