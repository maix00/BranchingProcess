# Lean/Mathlib 4.36.0 isolated compatibility audit

This slice starts at Core `a8ed86b239a5562700d5cd4fcdbb0dc910f9f979`
and Research `4af56a7993222aa7ab09fa77063912770b98a584`. It is separate from
`codex/mallein-stable-rate`; no main, mathematical checkpoint, frozen thesis
or PDF is changed. The table records candidates, not a claim of completed
compatibility. Acceptance requires actual full checks in both repositories.

## Release and source evidence (2026-12-04)

* Official [Lean v4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
  and [Mathlib v4.36.0 release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)
  exist. The Mathlib tag resolves to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
  its `lean-toolchain` is `leanprover/lean4:v4.36.0`.
* Original Mathlib pin is `26573066084e6e2aa8526ea358bc43b66d96f970`,
  Lean `v4.36.0-rc2`. The release comparison changes 307 files overall,
  including 12 under `Mathlib/MeasureTheory` or `Mathlib/Probability`.
* [BrownianMotion upstream](https://github.com/RemyDegenne/brownian-motion/tree/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f)
  HEAD is `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`, still on rc2.
  The pinned fork `baaa2468da869e15e1654cbe416e55a5dc9d08b5`
  differs from that upstream by exactly three dependency revisions in
  `lake-manifest.json` (Mathlib, importGraph, batteries). There is no Lean
  source difference. This candidate therefore replaces the fork with the
  exact upstream commit, with the release Mathlib selected explicitly by Core.
  A dependency's old toolchain file is not evidence of source compatibility;
  the full Core build must establish compatibility of its imported modules.
* [kolmogorov_extension4](https://github.com/RemyDegenne/kolmogorov_extension4/tree/159dbd754decb32fd4b0f87420b03d5d965bc647)
  HEAD `159dbd754decb32fd4b0f87420b03d5d965bc647` states its theorem has
  been upstreamed and users should use Mathlib. Its toolchain is v4.35.0.
  Neither Core nor current BrownianMotion imports its external module.
  BrownianMotion's `Gaussian/ProjectiveLimit.lean` already imports
  `Mathlib.MeasureTheory.Constructions.KolmogorovExtension`. The old Core
  lock entry is stale: neither direct dependency declares this package.
  Remove the stale entry rather than upgrading or duplicating its theorem.
* Mathlib's eight prescribed transitive pins are copied from that exact
  release's manifest. The extra BrownianMotion tooling dependencies
  `subverso` and `checkdecls` retain their existing fixed SHAs. In particular
  checkdecls HEAD is already the locked `3d425859...` (toolchain v4.18.0).
  subverso HEAD `f13cb82886998149d661a9a4000c473f79c131c1` is still on
  v4.36.0-rc2, while the locked `52b9dfbd...` remains sufficient for the
  imported BrownianMotion closure; its upgrade is not part of this slice.
  No floating HEAD is introduced and there is no blanket `lake update`.

## Locked dependency changes

| Package | Checkpoint SHA | Candidate SHA |
| --- | --- | --- |
| mathlib | `26573066084e6e2aa8526ea358bc43b66d96f970` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| BrownianMotion | `baaa2468da869e15e1654cbe416e55a5dc9d08b5` | `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f` |
| plausible | `129d1ba9a16bc0660f46c79e9fb041ef5d5d80de` | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `c61286b7b63cbfd563b28e11e81d0a18233a044a` | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `e5d5639bedc7feecfbcb98e30b3bf26463d9f722` | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| proofwidgets | `16259c0d07d61ee37d999d05b5cf96338b8daa11` | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| aesop | `7d11bfa88558f8d3d90afdf6bd877ed70001498d` | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `b0256621cb88178e9ad932a53633077b3029e621` | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| batteries | `4af7237d146261353907b06a01b6f3fc06cfa067` | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| subverso | `52b9dfbd2658408e37ae6e8b72601ddeaaa25a0c` | `52b9dfbd2658408e37ae6e8b72601ddeaaa25a0c` |
| checkdecls | `3d425859e73fcfbef85b9638c2a91708ef4a22d4` | `3d425859e73fcfbef85b9638c2a91708ef4a22d4` |
| kolmogorov_extension4 | `7d76e184c3d2138a2741baf923b57e9a01b9cf25` | removed: unused upstreamed package |
| Cli | `c09cb1e4f1e6e1c231a1175a12b681b075054a1b` | `50810f72af7618bee62fe9800dc26e806c188703` |

## Native replacement review

The probability change in this release is a citation correction in
`Mathlib/Probability/Kernel/Deterministic.lean`; it adds no new random-walk,
spine, stopping-line or branching theorem. The relevant new measure-theory
entries are `IsRightContinuous.measurable` and
`IsRightContinuous.stronglyMeasurable`, with left-continuous duals, in
`Constructions/BorelSpace/Order.lean` and
`Function/StronglyMeasurable/Basic.lean`. They concern deterministic functions
on second-countable linear orders. Searches of Core's right-continuity,
CadlagPath and Levy modules found no parallel self-implemented theorem with
that statement to remove. Existing dense-evaluation embeddings, random-path
measurability and independent-increment regularization have different
conclusions; these additions do not replace them. They are available for
future callers without adding a local wrapper. The related new topology
entries `IsRightContinuousOn.separableSpace_image` and
`IsRightContinuous.separableSpace_range` supply separability of a deterministic
image/range. Core's càdlàg compact-range and dense-evaluation results additionally
control compactness or the measurable embedding of a whole path space; their
conclusions are not supplied by these separability entries. No parallel local
separability theorem was found to replace.

The release also makes `MeasurableSet.of_mem_nhdsGT_aux` private, changes
strong-measurability import visibility and adjusts a few measure-theory
names/proofs. No Core caller uses that private auxiliary theorem. Full
compilation, rather than a text search alone, checks the import changes.
The first build found that `Topology/Cadlag/UniformLimit.lean` had relied on
Cadlag imports for `CompleteSpace` and metric Cauchy lemmas. Adding the explicit
`Mathlib.Topology.MetricSpace.Cauchy` import makes the unchanged source proof
compile independently; a fresh complete verification follows this repair.
The first attempt, stopped after reproducing that import failure, is retained
in `.lake/upstream-4-36-first-attempt/`; its nonzero/interrupted build is not
counted as a successful check. The final verification reuses the valid partial
artifacts from that attempt, so its wall time is not a clean-build benchmark.

Kolmogorov extension is already reused through Mathlib, so this slice removes
only the obsolete external dependency. It adds no new abstract probability
interface and no new mathematical assumptions.

The paired warm benchmark fixes `LEAN_NUM_THREADS=2` for both toolchains;
the full release validation uses four Lean worker threads and two independent
regression workers. These are distinct workloads and are reported separately.

## Validation status

Core verification completed successfully; downstream Research verification is
pending. Neither main nor the accepted mathematical branch is merged or changed.

### Core verification

`LEAN_NUM_THREADS=4 python3 scripts/check.py --scope full --jobs 2 --output-dir .lake/upstream-4-36-final`
completed with every step exiting zero. The report records:

| Step | Wall seconds | Child CPU seconds |
| --- | ---: | ---: |
| tooling | 45.90 | 39.94 |
| build | 1153.64 | 5157.80 |
| regressions | 416.07 | 1080.18 |
| imports | 6.33 | 5.50 |
| style | 30.05 | 75.31 |

This includes all 203 fresh required regressions with named axiom checks,
68 tooling tests, complete production build, import boundaries and Mathlib
style. The release Mathlib cache was installed first; Core/Brownian proof
artifacts in this isolated worktree were initially absent. This build timing
is not comparable to the earlier warm-cache checkpoint build.

Paired warm checks run `lake env lean <source>` three times per version,
sequentially after the full check, without a LEAN_PATH override or concurrent
build. Logs and child-CPU samples are in `.lake/upstream-4-36-final/benchmark.json`.

| Proof | rc2 median wall seconds | Release median wall seconds | Ratio |
| --- | ---: | ---: | ---: |
| `BranchingProcessTest/Branching/PathContinuation.lean` | 1.719 | 2.307 | 1.342 |
| `BranchProc/Probability/BranchingRandomWalk/Spine/Path/Continuation.lean` | 2.668 | 1.919 | 0.719 |
| `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Law/Causal/Restarted/Threshold.lean` | 2.260 | 1.987 | 0.879 |

These samples check representative proof-compilation performance, not a
universal performance guarantee or a clean-build speed comparison. The sole source compatibility repair explicitly imports
`Mathlib.Topology.MetricSpace.Cauchy` in `Topology/Cadlag/UniformLimit.lean`,
after upstream narrowed the imports of `Topology/Order/Cadlag.lean`. The
uniform-limit proof body and mathematical signature are unchanged. Research must now pin the public
Core commit below and verify its own sources.

Research validation also completed, public commit `1fa98a67bc2414b951f2b7a64260fd61a6b7565a`.
Its audit records the exact Core pin, full build, 51 fresh literature
modules and named axiom checks, original-model interfaces and tooling. Both
repositories remain on isolated branches; no main merge has been performed.

### Alternating performance recheck

The initial three-sample screen above had first-run wall outliers and
version-order sensitivity (including a 1.342 wall ratio on PathContinuation).
It is not sufficient evidence of a persistent regression. After *all* Core
and Research checks and compilation had ended, each version was explicitly
warmed twice for each file. Seven further samples per version alternate
version order, with `LEAN_NUM_THREADS=2` throughout, no concurrent build and
no LEAN_PATH override. Full wall/child-CPU samples and compiler logs are in
`.lake/upstream-4-36-final/benchmark-alternating.json`.

| Proof | rc2 wall median (s) | Release wall median (s) | Wall ratio | CPU ratio |
| --- | ---: | ---: | ---: | ---: |
| `BranchingProcessTest/Branching/PathContinuation.lean` | 1.659 | 1.859 | 1.120 | 1.119 |
| `BranchProc/Probability/BranchingRandomWalk/Spine/Path/Continuation.lean` | 1.777 | 2.224 | 1.251 | 1.238 |
| `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Law/Causal/Restarted/Threshold.lean` | 2.014 | 2.273 | 1.128 | 1.129 |

These finite samples give the observed cost of these three checked proof
files, not a guarantee for all proofs. No proof optimization or mathematical
change was introduced to improve the measurements. The entire upgrade
remains an isolated candidate; no main merge was performed.

### Integration disposition

The explicitly warmed alternating recheck shows wall-median increases of
12.0%, 25.1% and 12.8% in these three files; child-CPU increases are 11.9%,
23.8% and 12.9%. Compatibility, regression and axiom checks pass, but these
measurements do not clear the performance gate. Keep this release upgrade
as an isolated candidate until that cost has been investigated and reviewed.
Do not merge it into main on the basis of compatibility alone. The accepted
rc2 mathematical checkpoint and its original dependency pins remain unchanged.
