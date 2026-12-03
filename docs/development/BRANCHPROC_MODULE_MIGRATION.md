# Coordinated BranchProc module-root migration

Status: local migration acceptance completed, 2026-12-03; remote CI/main publication is separate. Main integration was accepted through
[PR #18](https://github.com/maix00/BranchingProcess/pull/18), merge commit
`8ae10892936c1ec8d12a3a76bc6c06a318cbade1`, tree
`863d088f2ea304fe62e53ece2ac18c143da80641`. Its required build and independent
literature checks passed; the tree exactly matches the reviewed integration
head `25c086df5ab1ac3734632bad3284e43406eca2f3`. Nine clean historical Web/CI
worktrees and their merged local/remote branches were removed after checking
ancestry; their commits remain reachable from main. The original mathematical
worktree and dirty f4e8 checkout were retained. The independent preparation
branch now includes this main commit. Four additional local preflight checkpoint
branches were removed only after confirming each was an ancestor of main; remote
tracking references were pruned. Historical non-ancestor branches remain pending
content review, as do the active proof and preparation branches. In particular,
`codex/preflight-cache-bridge`, `codex/preflight-sync-30bbcc0f`,
`codex/subtree-preflight-20261019` and `codex/theorem-1-1-1-2` are ancestors of
the active thesis-root `codex/noncentered-model-laws` branch, but not main. Their
mixed thesis/library history is not interchangeable with the standalone main
history; retaining these references does not claim unmerged Lean results.

The coordinator confirmed the frozen source checkpoint `3eadb77a3` and
standalone preflight `97d4032389372c47a025a7cba4b34a890ea6668b`; their Lean trees
match. The proof owner stopped writing old paths. The preparation branch merged
that checkpoint as `9d0943b3`, retained the fixed public Git dependencies and
module-system conversions, and passed the pre-move production, test-library and
literature-library builds. `cff5af78` saves the mechanical move, not an accepted
release. The migration owner completed the local checks recorded below before handoff. No frozen thesis source or PDF is part of this work.

The repository and Lake package remain `BranchingProcess`. Move the eight
production roots Algebra, Analysis, Combinatorics, LinearAlgebra, MeasureTheory,
Order, Probability and Topology below `BranchProc/`. The public root module is
`BranchProc.lean`. Keep BranchingProcessTest, LiteratureProofTest, simulation and
website ownership independent. Module moves and declaration renames require
separate explicit maps. All library-added public declarations receive the
`BranchProc` namespace prefix,
including generic extensions currently in natural Mathlib namespaces. Only an
external interface that genuinely requires an exact name may remain outside;
record each exception and its necessity. Do not modify Mathlib itself. No
hypothesis or proof strategy changes. No old-module aliases. Imported upstream
declarations are not renamed merely because the importing file moves.

## Rewrite boundaries

Build the complete owned-module set before moving files. Rewrite a Lean import
only when its parsed module name belongs to that set: `M` becomes `BranchProc.M`,
including `public import` and `import all`. Mathlib/TauCeti/BrownianMotion imports
are unchanged. Never globally replace `MeasureTheory.` or `Probability.`: module
names and mathematical declaration names are different namespaces, and the former
prefix is also a common mathematical namespace.

Review explicit `_root_.` escapes at declaration sites as well as uses: an
outer `namespace BranchProc` does not move a declaration that escapes to `_root_`.
For example, this library's `_root_.Asymptotics.IsSmallDeviationScale` extensions
move, whereas Mathlib's `_root_.map_sum` does not. Absence from the exported map
does not establish upstream ownership: the privately declared
`MeasureTheory.IsLevyMeasure.integral_unitTime_uncompensated_split` is present
only in the internal inventory. An `open _root_.MeasureTheory` may need both
the upstream namespace and the migrated library namespace; do not replace it
blindly. Local notation and imported scopes likewise retain their actual owner.

Renaming extensions of native types also changes field-notation resolution. A
probe on the pinned toolchain confirms that a theorem in
`BranchProc.MeasureTheory.Measure` is not found by `μ.theoremName` on the native
`MeasureTheory.Measure` type, even after opening both namespaces. Rewrite such
uses to the mapped declaration applied to `μ` (for example,
`BranchProc.MeasureTheory.Measure.theoremName μ`) and recompile. Do not add old
namespace aliases, duplicate type abbreviations or a field-notation shim to hide
this change. Extensions on library-owned types must be checked separately,
because their type namespace moves together with their methods.

Use the frozen build's `.ilean` reference records to locate actual callers by
the pair `(defining module, declaration name)`, including occurrences written in
short form. Save the source file hash with each source range. The pinned
toolchain emits reference format version 5; do not silently reinterpret another
format. A same-spelled reference with a different defining module requires
review, not automatic rewriting. These ranges identify resolved symbols, but do
not by themselves supply an expression rewrite for field notation; reconstruct
and recompile the relevant application. Cover tests, literature and documentation
separately rather than claiming production `.ilean` records cover those callers.

For JSON/YAML/catalogue records, distinguish module/path fields from declaration
names. Axiom registry entry paths move only for production-owned files; expected
`#print axioms` names change only through the separately reviewed declaration map. Preserve source references and
line-based web links by regenerating them, not by silently reusing old positions.

Review Lake production globs/targets, the root entry, import graph ownership,
header-parser tests, style invocation, source-proof records and hashes, site
catalogue/search/result generation, documentation source links, literature
manifests, Palomar Solution imports and generated nested-project paths. Challenge
statements should remain independent of BranchProc just as they are independent
of the current production roots. Documentation examples must use `import
BranchProc...` and keep the package requirement named BranchingProcess.

In particular, migrate `scripts/check.py`'s `PRODUCTION_ROOTS` and both its
affected-module and explicit-module filters (`n.split('.')[0]`), the import-boundary
script's required-root classification, and the style runner's `SOURCE_ROOTS`.
Verify a narrow changed-leaf dry run still selects that leaf and its dependents;
a successful full build cannot detect an affected planner that silently selects
zero modules. Preserve the fixed-Git `.lake/packages/mathlib` revision reader,
and regenerate the visualizer manifest and source catalogue from their owners.

Before applying: save all active work, record exact source and dependency SHAs,
and inventory literal old paths in tracked text. After applying: compare every
mapped production file against the exact module and declaration transformations;
review remaining literal references by semantic role. Do not modify frozen
thesis sources or PDFs to satisfy a repository text search.

## Acceptance evidence

1. Full production build; all required regressions, their mapped declaration
   axiom inventories, import boundaries and style checks.
2. Independent literature compilation/axiom checks, kept advisory.
3. Website regeneration, component tests and existing browser checks; source
   links, hashes and catalogue module paths must resolve to moved files.
4. A clean downstream Lake package requiring this package at the candidate SHA,
   importing `BranchProc` and representative narrow modules, with `#check` on
   mapped mathematical declarations. Verify both build and transitive axioms.
5. Palomar local fixture rebuild/comparison after mapping Solution imports and exact proof references;
   no project-specific source enters the Challenge's import closure.
6. Verify no owned Lean file lacks `module`, no source exceeds Palomar's line cap,
   no production import points at a deleted root, and no compatibility modules
   remain. Preserve history and submit the coordinated change without force push.

A source scan alone is not acceptance. Record real process exit codes and exact
checked commits. Keep the dependency Git migration separately reviewable from
this root move so failures can be attributed and independently recovered.

## Declaration classification before application

Record each proposed rename as old full declaration name, new full name, object
owner, source module, dependent declarations and exact axiom inventory. Start with
library-owned `StepLaw`, state-tree/branching kernels, selection populations and
spine structures. A similarly named mathematical concept in Mathlib is not proof
that the object is identical. Conversely, lemmas about native `Measure`, `Kernel`,
`Filtration`, `IsStoppingTime` or other Mathlib objects also receive the library
prefix unless an explicit external-interface exception is proved necessary.
`IsLevyProcess` and custom càdlàg/path
structures require classification as owned objects unless an actual upstream
replacement is proved equivalent. The final public namespace shape is a reviewed
owner decision, not a string substitution of `ProbabilityTheory`.

Classify all library-added public declarations, including generic extensions,
not just model structures. Private proof helpers and
test-only fixtures are reviewed by their own owners; imported upstream
declarations are never renamed.

For renamed declarations, update theorem references, `#print axioms` names,
registry expected names, source correspondence records and catalogue declaration
keys using this exact map. Distinguish these changes from the independent module
map. Acceptance compares the two complete maps, not just text counts, and proves
no old alias or duplicate mathematical implementation survives.

## Reproducible pre-move inventory

`scripts/branchproc_inventory.lean` uses Lean's native compiled-data APIs, not a
namespace or source-text ownership heuristic. Its default imported exported view
gives public-name proposals. `--private` reads each owner's `.olean`,
`.olean.server` and `.olean.private` together with `readModuleDataParts`, without
merging hidden dependency environments. Global internal imports can introduce
duplicate names not present in an ordinary client's environment. Neither mode edits sources
or checks their proofs. An `axiom_or_erased_body` record in the exported view is
not evidence of an axiom: exported module data can erase theorem bodies. Continue
using the existing named axiom checks for proof verification.

After building the frozen pre-move checkpoint, generate the owned module input
from Lake's production globs and Git's tracked sources:

```sh
python3 - <<'PY' > .lake/branchproc-owned-modules.txt
import pathlib, subprocess, tomllib
config = tomllib.loads(pathlib.Path('lakefile.toml').read_text())
roots = {g.split('.')[0] for lib in config['lean_lib']
         if lib['name'] == 'BranchingProcess' for g in lib['globs']}
paths = subprocess.check_output(['git', 'ls-files', '*.lean'], text=True).splitlines()
modules = sorted(p[:-5].replace('/', '.') for p in paths
                 if p[:-5].replace('/', '.').split('.')[0] in roots)
print('\n'.join(modules))
PY
lake env lean --run scripts/branchproc_inventory.lean \
  < .lake/branchproc-owned-modules.txt > .lake/branchproc-public-map.in-progress
lake env lean --run scripts/branchproc_inventory.lean --private \
  < .lake/branchproc-owned-modules.txt > .lake/branchproc-internal-map.in-progress
```

Only consume an output after its command exits successfully. Record the source
SHA, dependency pins, public-name injectivity and coverage alongside the completed
files; the inventory order is not significant. Internal rows are keyed by
`(module, name)`: compiled files can contain regenerated equations or constructor
simplification lemmas with the same name in several files. In particular,
serialized `Fin.cast.eq_1` does not make Mathlib's `Fin.cast` a library-owned
definition. Such auxiliary proposals must be reviewed against their parent
declaration and regenerated, not renamed by their compiled file location.
For each input module `M`, the physical
map is `M.lean` to `BranchProc/M.lean` (dots denote directory separators).
There is no old umbrella: `BranchProc.lean` is a separately reviewed new entry.
Private-name proposals use Lean's own `privateToUserName` and `mkPrivateNameCore`
to account for both the module prefix and user namespace. Match them against the
actual post-move environment rather than assuming generated names are stable.
Map registry names only by the declaration they reference: upstream names and
test-local fixtures do not receive the production prefix. The CLI `main` is an
explicit external-name exception required by `lean --run`; it is not a library
mathematical entry.

## Live sources versus immutable documentation snapshots

The six live API visualizer records follow the new module/source/declaration
map and are checked against the current library. Readable-proof bundles under
`docs/proofs/` instead carry an immutable commit, source text, hashes, source
anchors and a successful CI link; their pages explicitly identify that older
preflight version. Keep those fields together. Prefixing only their paths or
declaration names would create false source links and mismatched provenance.
Likewise retain the versioned simulation/tool distribution's original SHA and
installation instructions. These historical JSON/text records are not Lean
compatibility modules or parallel public interfaces.

## Accepted local baseline and handoff

The tested code is `92cf9b4613573a0c4bea20d1f7d574c6fcdc75e3`.
The subsequent receipt/documentation commit preserves that mathematical tree.
The [machine-readable receipt](branchproc-migration-receipt.json) records actual
exit statuses, commands, input/log hashes and the module census. The
[compressed declaration map](branchproc-declaration-map.tsv.gz) gives all 9,904
exported before/after names and defining modules. Exact native expression-type
comparison has zero missing, additional or changed signatures. It preserves
argument order, implicit/explicit binder kinds and every hypothesis; binder
names, metadata, universe-parameter names and audited constants are normalized.
This is not a claim of byte-identical proof terms. The full Lean build and named
axiom regressions verify the relocated proofs.

The thirteen [generated-name exceptions](branchproc-generated-name-exceptions.json)
are five automatically named local instances (all remain under BranchProc) and
eight `congr_simp` auxiliaries regenerated for unchanged upstream parents.
There are no legacy mathematical aliases. The CLI root `main` is a separate
external tool-interface requirement of `lean --run`.

The old 1,997 source modules map bijectively to `BranchProc.M`. The public
umbrella adds no declarations and does not directly re-export Lemmas modules.
Full required checks passed: 83 tooling tests, production build, six visualizer
objects, all 193 regressions and exact named axiom inventories, import boundaries
and style on 1,998 modules including the umbrella. All 17 advisory literature
entries passed separately. A clean narrow-speed plan selects that leaf, the
umbrella and two related tests. Independent downstream Leaf/Umbrella builds pass
after preserving old compiled roots outside Lean's search path; importing an old
module fails as intended.

Website generation and desktop/mobile browser QA pass. All 23 sitemap URLs and
curated IDs are unchanged. Live Lean source links use their own exact snapshot,
`a0182c7c46fa32930ce221b019e88eea05035d72`; every Git commit:path was checked.
Simulation/tool and readable-proof snapshots retain their independent original
revisions and matching installation instructions.

The independent local Mogulskii workflow fixture builds with an unchanged
Challenge, and Comparator, Lean's default kernel and NanoDa accept the adapter.
The macOS Comparator run is explicitly unsandboxed, not official Palomar
verification. Noncentered research candidates still await the raw-to-normalized
hypothesis transport and final limit assembly.

To reproduce the signature audit, build the frozen pre-move checkpoint and new
tree in separate worktrees, run the native inventory CLI on each owned module
list, and use the baseline private inventory to map hidden constants:

```sh
python3 scripts/verify-branchproc-migration.py \
  --before BEFORE_PUBLIC.jsonl --after AFTER_PUBLIC.jsonl \
  --private-before BEFORE_PRIVATE.jsonl \
  --output AUDIT.json --map-output DECLARATIONS.tsv.gz
```

Resume mathematical work in a new standalone worktree from the published
migration commit, with `import BranchProc...` and `BranchProc...` declarations.
Keep the frozen thesis-root checkout untouched: do not switch that root to a
standalone library commit or copy its old Vendor-based Lake configuration back.
Main publication uses protected PR checks, without force push or changed branch
protection.

Publication is tracked in [PR #19](https://github.com/maix00/BranchingProcess/pull/19).
The first remote advisory run was rejected before job creation because its
checkout retained an empty `with:` after submodule removal. Removing that empty
block passed native `actionlint` across all workflows and all 83 tooling tests;
no Lean source or mathematical interface changed. Remote CI for the corrected
workflow must be observed separately from the successful local receipt.
