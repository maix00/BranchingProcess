# Verification

Run from this repository root with the pinned Lean toolchain.
`python3 scripts/check.py` selects affected modules and required API regressions.
Use `--scope full` for public interfaces, dependency changes and integration;
`--dry-run` inspects the selected plan without compiling.

Full checks run tooling tests, the production build, registered Lean regressions
with axiom verification, import boundaries and Mathlib style checks. Lake builds
the selected test dependency closure before the fresh Lean/axiom checks.

Literature reproductions and native checks of externally supplied presentation
metadata belong to BranchingProcessResearch, which pins this library by full Git
SHA. Website rendering and simulation verification run in their owning
repositories. They are not prerequisites for a local mathematical proof edit.
The core library never imports those downstream repositories.
