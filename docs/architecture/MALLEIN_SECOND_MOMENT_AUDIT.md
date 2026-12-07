# Mallein Lemma 3.4 second-moment migration audit

Source result: B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p. 11 (reflected `exp(-position)`
convention).

Research repository: `https://github.com/maix00/BranchingProcessResearch`,
revision `567071f` (merge of `audit/research-stable-20261206`).

## Dependency revision

Research pins the Core dependency at

```
BranchingProcess  c963f6ee94f860f831fdd1e7acd141e7ed259f8c
```

That revision is an ancestor of this branch; the branch is 113 commits ahead, so
every Core module the Research proofs use is present here. This was checked
directly: the `LiteratureProofTest` tree has 96 Lean files and 198
`public import BranchProc.…` lines, and every one of those modules exists in
this repository. No Research module references the four Core leaves that were
deleted or renamed after the pinned revision
(`RandomWalk/SmallDeviation/Entrance/Robust/Lemmas/*`,
`Entrance/Robust/Measurability` → `Entrance/Measurability`).

## Migrated modules

The marked-count second moment was developed in Research as four modules of
`LiteratureProofTest/Mallein2018Stable` and is now Core mathematics, owned by

```
BranchProc/Probability/BranchingRandomWalk/Spine/Additive/SecondMoment/
  MarkedCountLaw.lean      relative-count observation and law, immigration count
  SpinalEvent.lean         spinal corridor condition and event, measurability,
                           on-ray characterization, spinal count decomposition
  SpinalNumerical.lean     normal-root exponential-weight integral and finiteness
  SpinalSecondMoment.lean  descendant integral bound, transport through the
                           tree/generation law, marked-count second moment and
                           the probability ratio
```

Provenance is mechanical: after removing blank lines, `public import` lines,
namespace/`end` lines and `#print axioms` lines, the Core files and the Research
files are line-identical (127, 343, 303 and 1235 comparable lines respectively,
zero diff). The only edits were the namespace prefix, the import paths and the
`namespace BranchProc` wrapper required by this repository's convention.

The migrated statements are those of the source, with no added hypothesis: the
second moment keeps the complete spinal event `P(A)` and the per-generation
`ξ`-cutoff `R`, and the probability ratio is derived from an explicit finite
positive denominator rather than assuming a moment bound.

## Statements that were *not* replaced

Two public groups in Core look similar to parts of the migrated chain but are
not covered by it, so they are kept (and their regression lines are kept too):

| Core statement | Hypotheses | Conclusion | Why the chain does not cover it |
| --- | --- | --- | --- |
| `Path/SecondMoment/Immigration.ae_normalRoot_expWeight_sum_le` | almost-sure `ξ_k ≤ log (1 + exp R)` and `L (k+1) ≤` spinal position, `q ≡ 1` | pointwise `Σ_firstEntrance expWeight ≤ Σ_k exp (U - L (k+1) + R)` | the chain gives an integrated bound with a general `q` and an event factor; an integral inequality does not imply a pointwise one |
| `…Immigration.ae_normalRoot_payoff_sum_le` | as above, plus a tree-dependent payoff dominated by the exponential weight | pointwise sum bound | no counterpart in the chain |
| `…Immigration.sum_range_expWeight_le` / `_of_min` | numerical: `q ≤ 1` and `L ≥ 0` resp. `Lmin ≤ L (k+1)` | `n · exp (U + R)` resp. `n · exp (U - Lmin + R)` | no counterpart in the chain |
| `SecondMoment/SiblingContribution.ae_markedStateTreePathPayoff_tsum_le_exp_mul_totalWeight` | pointwise, any address of length `≤ n` | `Σ_v marked (u ++ v) ≤ exp U · addressWeight · totalWeight` | the chain's `tree_descendant_integral_bound` is an integral statement with a corridor indicator and a `q` factor |
| `…SiblingContribution.ae_spineSibling_expWeight_sum_le` | pointwise, one split generation, `Fin.snoc` addresses | bounded by the sharp cutoff constant | the chain bounds the integrated normal-root sum, not the per-generation pointwise sum |
| `…SiblingContribution.setLIntegral_immigrationAddressContinuation_le` | any `Root`, state space and alphabet, any remaining depth `m`, stopped event `E` | integral of `addressWeight · totalWeight` bounded by `addressWeight` | the chain's version is `ℕ`-specific, carries the corridor event and replaces `totalWeight` by `q` |
| `…SiblingIntegration.*` (address identity, role lemmas, sibling sum) | combinatorial | address/role facts | the chain uses its own `stateAt_generations` route |

The only genuine synonym found is the `private` helper `rootMean`, present in
both `Path/SecondMoment/Immigration.lean` and `SecondMoment/SpinalNumerical.lean`
(the latter specialized to `ℕ`). It is private in both files, so it is not part
of the public surface; unifying it is optional follow-up work.

## Regression

`BranchingProcessTest/Branching/MalleinSpinalSecondMoment.lean` checks the
twenty migrated declarations against the axiom allowlist
`[propext, Classical.choice, Quot.sound]`; `MarkedCorridorProbability` checks 56
declarations including the statements kept above; `SpineDensity` checks 37.

## Open item

Research cannot pin a Core revision that contains the migrated modules until
those commits are published (they currently exist only on the local branch
`deepseek/mallein-stable-20261206`). Until then the Research tree is unchanged:
no proof is removed and no `formalization.yaml` is created.
