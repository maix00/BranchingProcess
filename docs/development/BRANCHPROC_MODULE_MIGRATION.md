# Coordinated BranchProc module-root migration

Status: plan only, 2026-12-03. Do not move production files until the original
mathematical workstream has saved its checkpoint and the integration coordinator
has confirmed the common base. One workstream owns the mechanical migration.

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

For JSON/YAML/catalogue records, distinguish module/path fields from declaration
names. Axiom registry entry paths move only for production-owned files; expected
`#print axioms` declaration names do not change. Preserve source references and
line-based web links by regenerating them, not by silently reusing old positions.

Review Lake production globs/targets, the root entry, import graph ownership,
header-parser tests, style invocation, source-proof records and hashes, site
catalogue/search/result generation, documentation source links, literature
manifests, Palomar Solution imports and generated nested-project paths. Challenge
statements should remain independent of BranchProc just as they are independent
of the current production roots. Documentation examples must use `import
BranchProc...` and keep the package requirement named BranchingProcess.

Before applying: save all active work, record exact source and dependency SHAs,
and inventory literal old paths in tracked text. After applying: compare every
mapped production file to its old contents after *only* import transformation;
review remaining literal references by semantic role. Do not modify frozen
thesis sources or PDFs to satisfy a repository text search.

## Acceptance evidence

1. Full production build; all required regressions, their unchanged declaration
   axiom inventories, import boundaries and style checks.
2. Independent literature compilation/axiom checks, kept advisory.
3. Website regeneration, component tests and existing browser checks; source
   links, hashes and catalogue module paths must resolve to moved files.
4. A clean downstream Lake package requiring this package at the candidate SHA,
   importing `BranchProc` and representative narrow modules, with `#check` on
   unchanged mathematical declarations. Verify both build and transitive axioms.
5. Palomar local fixture rebuild/comparison after changing only Solution imports;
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
