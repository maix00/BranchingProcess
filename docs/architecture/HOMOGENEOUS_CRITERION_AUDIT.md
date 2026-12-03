# Homogeneous Biggins criterion and covering-line convergence

Subsequent stopping-line converse, combined iff and observation boundary:
[STOPPING_LINE_CRITERION_AUDIT.md](STOPPING_LINE_CRITERION_AUDIT.md). The
remaining-boundary list below records the scope of the initial submission.

Scope: 2026-12-02; this supersedes the ordinary-iff and sufficient-line-limit
obligations in the chronological optional-line audit. Thesis sources and PDFs
are frozen. No dependency pin or process realization is changed.

## Source statements and normalization

Russell Lyons, *A Simple Path to Biggins' Martingale Convergence for Branching
Random Walk* (1997), corrected author version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf, pp. 1–2, 4–5, states four
equivalent assertions. This change proves the normalized counterparts of
(ii)–(iv), including the UI formulation, not (i), the identification of the
zero set with physical extinction.

A. E. Kyprianou, *Martingale convergence and the stopped branching random
walk* (2000), Theorem 1, p. 406; Corollary 8, p. 413; Theorem 9, pp. 414–415,
https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/K2000.pdf,
DOI 10.1007/s004409900036, assumes supercritical homogeneous reproduction,
a.s. finite families, finite weighted projected first moment, increasing
ordinary-a.s.-dissecting lines tending to infinity. Theorem 9 identifies their
mean-convergent martingale limit with the ordinary limit iff the family
logarithmic moment is finite and the strict drift condition holds.

For its additive notation set `r_i=exp(-θ·ζ_i)/m(θ)` on present children and zero
otherwise. Then `Y=Σ_i r_i=W_1(θ)` and

```
E_bias log r_I = E_μ Σ_i r_i log r_i
              = θ·∇m(θ)/m(θ) - log m(θ).
```

Thus our negative mean is the source's positive strict drift. Finite weighted
projected absolute first moment supplies our negative-log integrability.
The source's positive weights at every present child and mean physical count
above one supply the nonzero-log condition via the new moment theorem and a
required regression. This is an explicit mathematical reduction; no additive
law adapter or physical-extinction theorem is claimed to have been added.

## Exact proved ordinary iff and weakened sufficient input

For the actual native homogeneous state-tree law `Q=Kernel.const S μ`, the
same family density `r(ξ,i)`, measurable slots, `E_μY=1`, and support only at
present children, let

```
N = E_μ Σ_i r_i (-log r_i)⁺ < infinity,
A = E_μ Σ_i r_i |log r_i| != 0,
F = E_μ[Y log⁺Y],
a = E_μ Σ_i r_i log r_i.
```

`Homogeneous/Convergence/Criterion` proves

```
not (W_infinity = 0 a.s.)  <=>  UI(W_n)  <=>  E W_infinity = 1
                          <=>  (F < infinity and a < 0).
```

All quantities use the existing actual tree law and its terminal ENNReal
density. The finite value of `A` is not an extra premise: `log⁺r_i≤log⁺Y`
shows `A≤N+F`. The sufficient entry now asks only for `N<infinity`, deriving
its former absolute-moment input from this inequality. The necessary direction
reuses the infinite-family-log, positive-mean and nondegenerate-zero-mean
zero-limit theorems. Actual spinal independence is derived from the same
family/index path law; it is never an extra hypothesis.

The explicit `A!=0` is a scope restriction of this iff, not a claim that it is
necessary for every possible mean-one martingale. One deterministic positive
unit-weight child conserves density; two physical children with weights `1,0`
do so as well. Therefore physical supercriticality alone does not exclude that
exception when zero weights are allowed. Unit expected weight plus mean
**positive-weight** count above one does exclude it: if `A=0`, every positive
weight is one, and the expected positive count equals `E Y=1`, a contradiction.
Other zero-log cases are outside the iff entry rather than mislabeled as
necessarily conserved or necessarily degenerate.

## General state-kernel stopping-line consequences

`StoppingLine/Limit/Coverage` proves expected line mass one from ordinary UI
and original-law a.s. coverage of all realized infinite rays, for **any** optional
line. The existing RN equivalence transfers coverage to the biased marginal.
Its actual spine is a realized ray, so coverage implies entrance; the existing
arbitrary-optional entrance identity gives `E W_L=1`. No simplicity, homogeneous
reproduction, finite family, coverage of finite terminal branches, or new law
is used. Without UI, original-law coverage cannot silently be transferred to
the biased law.

`Limit/UniformIntegrability` proves a.s. and L¹ convergence to any ordinary a.s.
limit representative when covering optional lines increase, have per-node
weighted escape under the original law, and are generation observable. All
line means and the ordinary limit's integrability and unit mean are derived.
The existing weighted-escape limit identification is reused. The final L¹ step
uses the existing nonnegative lower-approximation/Scheffé theorem with
`min(W_Lj,W_infinity)`; no second line martingale or tree law is constructed.
A required regression constructs the ordinary representative using native
Mathlib martingale convergence, rather than assuming a line limit.

The homogeneous moment sufficient criterion can therefore be fed directly into
this general entry. No homogeneous-only parallel line proof is maintained.
This completes the sufficient limiting step of Theorem 9 under the displayed
information and escape hypotheses. It does **not** certify the full source iff.
The already existing `martingale_optionalMass` supplies martingale status once
the new mean-preservation theorem has been applied.

## Remaining exact boundaries

1. Translate the source's own-life sigma algebras into this repository's
   arrival-state / reproduction observations; do not equate a node's state
   with its own offspring family. Generation observability remains explicit
   for line-limit identification, although it is absent from mean preservation.
2. Complete the stopping-line converse with a justified nonzero starting line
   mass. A positive martingale can be identically zero; the source's
   supercriticality, positive weights and coverage must supply nontriviality,
   rather than having it inferred from the word “positive”. No source error
   is asserted here.
3. Identify the ordinary terminal zero set with physical extinction if the
   full four-way Lyons statement is desired. The proved three-way criterion
   does not require that additional assertion.
4. Cases with infinite selected negative log moment and all zero-log critical
   cases remain outside the current ordinary iff.

## Ownership and reuse

Two complete moment results stay in `Homogeneous/Moments`; the three ordinary
iff entries stay in `Homogeneous/Convergence/Criterion`. Generic coverage and line L¹
convergence stay under `StoppingLine/Limit`. These are reusable mathematical
results, not `Lemmas` support. Homogeneous has eight direct peer files and
StoppingLine/Limit has seven. No new support directory, compatibility alias,
axiom or law is introduced. Existing source proofs are composed, not replaced
by an alternative proof requiring literature-proof preservation.

## Verification

`python3 scripts/check.py --public-api --output-dir
.lake/homogeneous-criterion-verified` passed: 12,165 production tasks, 170
required Lean regressions, 67 check-tooling tests, central axiom review,
import boundaries and native Mathlib style. The two affected regressions
review 51 and 11 declarations respectively, including all seven new public
results. The canonical ordinary-limit regression has no supplied line limit.

Full-check wall time was 229.12 seconds and summed child CPU time was 406.04
seconds (production build 5.91s; required regressions 187.39s). Separate
`python3 scripts/check.py --scope literature --output-dir
.lake/homogeneous-criterion-literature` passed all ten preserved proofs in
54.43s. Toolchain: `leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. Existing caches were retained.

The first full run correctly rejected unqualified `choice` in axiom output:
a regression's global `open Classical` shortened `Classical.choice` when
printing declarations. Restricting that open to its one example restored
qualified output. Neither the allowed-axiom registry policy nor a mathematical
premise was weakened. The final complete rerun above passed.
