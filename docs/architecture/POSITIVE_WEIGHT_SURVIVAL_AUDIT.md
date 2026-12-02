# Positive-weight survival from the original homogeneous law

Scope: 2026-12-02, after `de54f118`. This closes the raw-survival obligation
of the stopping-line criterion. Thesis sources, PDFs, main and dependency pins
are unchanged.

## Source assumptions and exact generalization

A. E. Kyprianou, *Martingale convergence and the stopped branching random
walk* (2000), introduction p. 405 and Theorem 9, pp. 414–415,
DOI 10.1007/s004409900036,
https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/K2000.pdf,
uses iid supercritical reproduction with a.s. finite families. Every present
child's additive factor `exp(-θ·ζ_i)/m(θ)` is strictly positive. Consequently
physical survival supplies a positive-weight infinite ray in that source
model. With arbitrary zero weights this inference requires a different count.

The new theorem
`LocalBias.not_ae_no_weightedRay_of_supercritical_positiveWeightCount` assumes
only a probability family law `μ`, measurable nonnegative weights `r(ξ,i)`,
zero weight at absent children, countable measurable child slots, and

```
E_mu Σ_i 1_{r(ξ,i) != 0} > 1.
```

The mean may be infinite and each family may be countably infinite. No
expected-weight normalization, finite expected weight, logarithmic moment,
additive state space, finite family, no-extinction assumption or supplied
spinal independence is required. The conclusion, under the actual native
homogeneous generation-path law, is the negation of a.s. extinction of all
rays of nonzero ancestral products. As in the preceding line criterion, it
uses the a.s. formulation and makes no unproved measurability assertion about
an uncountable existential ray event.

When `r(ξ,i)=0 iff ξ i=none` almost surely, the positive-weight count equals
the physical offspring count almost surely. The named required regression
`HomogeneousSpineExamples.weightedRay_of_physical_supercriticality` proves this
reduction from the original supercriticality, with no extra normalization,
family-size or moment premise. Thus the source's locally finite strictly
positive case is covered, and the survival step itself does not need its
local-finiteness assumption.

## Proof and reused law

No applicable general Galton–Watson nonextinction theorem was found in the
pinned native Mathlib or the repository's existing Galton–Watson modules.
The latter supply first/second moments and finite-horizon bounded growth, not
the required infinite-ray assertion. Rather than introduce a second process
or duplicate those recursions, the proof uses the existing homogeneous UI
criterion and spine:

1. Tonelli writes the positive-child mean as a sum over child slots. Native
   `tsum_eq_iSup_sum` yields a finite slot set `F` with
   `m_F=Σ_(i in F) P(r_i!=0)>1`. Since each summand is at most one,
   `m_F≤#F<infinity` even when the original mean or family is infinite.
2. Set `a_i(ξ)=m_F^(-1) 1_{i in F,r_i(ξ)!=0}`. These auxiliary factors are
   measurable, supported at present children, have unit expected sum, take
   only values zero and `c=1/m_F<1`, and have bounded full-family sum.
3. The private bounded-constant calculation derives the hypotheses of the
   **existing** homogeneous sufficient criterion: finite selected negative
   log moment, selected mean log factor `log c<0`, and finite family
   `Y log⁺Y` from the deterministic family bound. It does not assume any of
   these moments for the original `r`.
4. That criterion proves UI for the auxiliary density martingale. The existing
   RN theorem gives global absolute continuity of the auxiliary erased-tree
   marginal with respect to the original state-tree law. The existing biased
   tree has its actual unique infinite spine with positive auxiliary ancestral
   products. The new deterministic `addressWeight_ne_zero_of_density`
   transports positivity of those products from `a` to `r`, since `a_i!=0`
   implies `r_i!=0` and the eligible domains agree.
5. If all original weighted rays terminated a.s., absolute continuity and the
   unique spine would give a contradiction. Native
   `State.treeKernel_generations` transports the original generation-path
   statement to the existing tree representation. This inverse observation
   already existed; no second path law or law-transport proof is added.

Only the auxiliary bias changes. The original offspring kernel remains
`Kernel.const S μ` throughout, including normal subtrees and all nonselected
children. This is an absolutely continuous change of measure on the same
original law, not a replacement of the random model by an independently
assumed surviving branching process.

The sufficient UI proof reused here is Russell Lyons, *A Simple Path to
Biggins' Martingale Convergence for Branching Random Walk* (1997), corrected
20 April 2012, p. 5, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. No old
reference proof is removed or replaced by a parallel algorithm.

## Exact counterexample when zero weights are allowed

`LocalBias.exists_supercritical_normalized_no_weightedRay` constructs an actual
homogeneous probability law, with measurable supported factors, for which

```
E physical-child count = 2,
E total weight = 1,
all positive-weight rays terminate a.s.
```

Every physical family has two children. With probability one half its two
states are `false` and both weights are zero; otherwise both states are `true`,
the first child's weight is two, and the second child's weight is zero. Thus
only the first child can continue a positive-weight ray. Its continuation
probability is one half at each generation; the mean positive-child count is
one half, despite physical count two and unit expected weight.

The formal proof computes the actual family moments, then reuses the existing
positive-log-mean zero-density-limit theorem (`E_bias log r_I=log 2>0`). A
positive ancestral product in this example is at least one; an infinite
positive ray would keep every generation's total density at least one,
contradicting its zero limit. No independent survival/extinction proof or
assumed stochastic comparison is supplied.

This refutes physical supercriticality and normalization as sufficient
hypotheses even **together** in the general zero-weight model. It does not
refute Kyprianou's source model, whose present-child weights are all positive.
The pre-existing conserved-unit-weight examples continue to distinguish the
separate zero-log-increment degeneracy of the ordinary moment criterion.

## Stopping-line integration and information boundary

`StoppingLine.exists_line_martingale_limit_iff_homogeneous_moments` now accepts
the raw supercritical positive-child count instead of an assumed weighted-ray
survival condition and a separate nonzero-log condition. Both are derived
from that count, using the new survival theorem and the existing moment
nondegeneracy theorem. The rest of the actual model and proof is unchanged:
finite selected negative log moment, normalized expected weight, optionality,
generation observability, increasing lines, original-law ray coverage and
weighted node escape. Original UI and unit line means are conclusions, not
inputs. The weaker necessary-direction entry retains its structural weighted
survival premise because it does not need full supercriticality or simplicity.

The remaining source-convention boundary is unchanged and independently
proved: inclusive **own-life reproduction** information is not interchangeable
with birth-state information. The life-information counterexample remains
valid. The general optional-line predicate and its state-observation hypotheses
are explicit; the result is not advertised for arbitrary own-life decisions
or for arbitrary optional lines without generation observability.

## Ownership and nonduplication

`Homogeneous/Survival` contains the complete ray-survival theorem with private
finite-subfamily calculations; `Homogeneous/Examples` contains the complete
counterexample with private construction support. Both are independent useful
results, so neither is hidden in `Lemmas`. Deterministic positive-support
transport belongs to `Weight/Concatenation` and has no measure assumptions.

The homogeneous directory would exceed eight direct modules after these
additions. Its four genuine convergence peers (`LogSlope`,
`UniformIntegrability`, `Degeneracy`, `Criterion`) are therefore grouped under
`Homogeneous/Convergence`. The root now has six direct modules and the group
four. Namespaces and mathematical declarations are unchanged; all owned
imports and maintained current links are updated. No old-path aliases or
compatibility modules are retained. Sampling/observation tools remain at the
homogeneous root rather than being misclassified as proof-only support.

## Scope qualifications and verification

Supercritical positive-child mean is a sufficient general survival condition,
not a claimed necessary condition for every law: a deterministic single
positive child also has an infinite positive ray. The zero-weight counterexample
shows that physical supercriticality plus normalization is insufficient as a
universal replacement; it does not assert that every critical retained law
becomes extinct. The source's nondegenerate moment criterion continues to
exclude conserved-unit-weight exceptions explicitly or through its count input.

The stopping-line iff retains pointwise ancestral increase for its native
stopped filtration, generation observability, ray coverage and weighted node
escape. These are stated hypotheses, not inferred merely from the source's
name “stopping line”. Arbitrary a.s.-only order requires a representative or
completed-filtration argument and is not newly certified by this reduction.
The previously proved own-life information counterexample is unchanged.

`python3 scripts/check.py --public-api --output-dir
.lake/positive-weight-survival-full` passed: 12,173 production tasks, 170
required Lean regressions, 67 check-tooling tests, all central reviewed-axiom
reports, import boundaries and native Mathlib style. The homogeneous-spine
regression now reviews 55 named declarations. It includes the source physical-
count reduction, and an actual deterministic countably infinite family with
infinite expected total weight and no supplied moment or normalization.
The normalized zero-weight counterexample and new product-support theorem
are both covered by reviewed axiom reports. The unchanged weighted-escape
regression also checks the strengthened stopped-line criterion signature.

Full-check wall time was 287.05s and summed child CPU time 492.86s; production
build 5.99s and required regressions 237.31s. Separate
`python3 scripts/check.py --scope literature --output-dir
.lake/positive-weight-survival-literature` passed all ten preserved proofs in
69.64s. Toolchain: `leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. Existing build caches were retained;
no dependency pin, axiom allowlist or check requirement was weakened.
