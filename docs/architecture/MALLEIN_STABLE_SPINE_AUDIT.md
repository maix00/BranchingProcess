# Mallein stable-spine article: source map and proof obligations

## Source and conventions

The reference for this implementation is Bastien Mallein, *N-branching random
walk with α-stable spine*, **arXiv:1503.03762v2**, 20 pages.
Pinned PDF SHA256:
`d0f7242047e72f440db418d63e5b8fd69e68c27a5ef008900f8e3c4afc1b35a8`.
The paper was published in *Teoriya Veroyatnostei i ee Primeneniya* 62(2)
(2017), 365–392, DOI 10.4213/tvp5117; the English translation is in
*Theory of Probability and Its Applications* 62(2) (2018), 295–318,
DOI 10.1137/S0040585X97T988611. The complete journal PDF has not been
collated. Numbers below are **v2 numbers**, not claimed journal numbers.
The independent interoperability audit at revision `5b0946ea5` is additional
source evidence, not a theorem dependency or an imported proof.

Mallein retains the **rightmost** particles and weights offspring by `exp(ℓ)`.
For comparison with the library's left-selection specialization, reflect
positions: `x=−ℓ`, weight `exp(−x)`. Thus source negative speeds correspond
to positive library speeds. Scale constants must be transported as well.

### Normalization requires an explicit source correction

V2 (1.6) prints `L*(x)=x^(α−2) E[Y² 1{|Y|≤x}]` with **limiting Y**;
(1.7) then builds `bₙ` from this function and asserts equivalence with
attraction of the original increment X. This is not a valid universal
normalizer for X. For Gaussian X with variance 4 and limiting Y with
variance 1, this printed function tends to 1, yielding `bₙ∼√n`; the actual
normalizer for convergence to that Y is `2√n`. This diagnoses the norming
assertion, **not a counterexample to the article's main speed formula**.
The existing Mogul'skii source-law scaling is tied to the increment law,
with the limiting stable law and escape constant specified consistently.
Do not identify these two conventions without a proved scaling relation.
Publication comparison remains open; do not silently substitute X for Y.

## Numbered inventory

“Reusable dependencies” is not a claim of an exact source-level theorem or
of an independent literature regression. Complete article coverage remains
open. Each exact source statement needs its own reviewed regression as its
mathematical bridge is completed.

| V2 result | Role | Current evidence / remaining obligation |
| --- | --- | --- |
| Proposition 2.1 | Biased tree and spine | General `BranchingProcess/Spine/LocalBias` and homogeneous specializations exist. Exact source notation/assumption regression pending. |
| Lemma 2.2 | Many-to-one | General observed-generation/path formulas exist; reflect positions and identify source tilt in the article regression. |
| Theorems 2.3–2.4 | Stable small deviations and functional limit | Mogul'skii stable discrete/continuous-path tools exist; source endpoint and index-one conventions below must be resolved before claiming these exact source versions. |
| Corollary 2.5 | Upper bound uniform over initial positions | Existing stable corridor estimates are dependencies. Exact source supremum statement and normalization need a source regression. |
| Lemma 2.6 | Small deviations with correlated rare marks | Scale-free local loss and arbitrary-horizon returns are proved. Functional block convergence now gives marked true-endpoint return mass, uniformly on the central core; the source floor-clock/global-cutoff specialization is checked. Full sharp stable rate and arbitrary terminal windows/moving boundaries remain open. |
| Theorem 3.1, Remark 3.2 | Near-critical branching survival bounds and regular-variation scaling | Stable branching-barrier assembly open; finite-variance specializations are not the full result. |
| Lemma 3.3 | Upper branching-barrier estimate | Many-to-one and uniform small-deviation dependencies exist; source formula not yet assembled. |
| Lemma 3.4 | Lower branching-barrier estimate | Marked first moment, MRCA second moment and their probability ratio must be assembled with the stable scale. |
| Remark 3.5 | Conditional ODE formulation | Not claimed as an unconditional theorem; source itself conditions this observation on an ODE solution. |
| Lemma 4.1, Corollary 4.2 | Offspring/population/capacity coupling | General selection and actual process-law couplings exist; exact comparison of different reproduction laws needs a source regression. |
| Lemmas 4.3–4.4, Remark 4.5 | Diameter, all-rank common speed, variational expectations | Existing first-moment left-endpoint speed is not automatically the full source diameter/all-rank/inf-sup assertion. Audit each output and source (1.10). |
| Lemma 4.6 | Deterministic path good-time argument | Exact deterministic inequality and regression pending. |
| Lemmas 4.7–4.8 | Selection estimates used for speed bounds | Depend on the stable branching barrier; not proved by the finite-variance endpoint theorem. |
| Theorem 1.1 | Full stable-spine selected speed asymptotic | **Open**. No complete article coverage or general stable restart extension is claimed. |

## Completed local step: rare observations, retained transitions and returns

Owners and exact public entries:

- `Probability/Sequence/Maximal/RareEvents.lean`:
  `measureReal_exists_mem_finset_le_of_hasLaw` and
  `measureReal_sub_sum_le_inter_all_of_hasLaw` use finite prescribed marginals
  and the native finite-union inequality. Independence and identical laws
  are unnecessary here. The retained-event bound needs a finite ambient
  measure; the event itself need not be assumed measurable.
- `Probability/Kernel/Step/Noise/Retention.lean`:
  `pow_apply_restrictNoise_ge_sub_error` proves
  `K^m(x,A).toReal−mν(acceptedᶜ)≤K_restricted^m(x,A).toReal`.
  `eventually_pow_restrictNoise_ge_sub` makes the error smaller than any
  positive ε, uniformly in `m≤lengthₙ`, x and measurable A, from
  `lengthₙν(acceptedₙᶜ)→0`.
- `Probability/Kernel/Survival/Return/NoiseRestriction.lean`:
  `eventually_pow_le_survival_restrictNoise_of_error_tendsto` combines that
  local bound with the **existing** return-kernel iteration. If positive
  block lengths have unmarked return mass at least p uniformly on the
  measurable return set, the marked full-horizon survival mass is at least
  `(p/2)^(⌊H/lengthₙ⌋+1)` for every H and every return state, eventually.
  No finite-variance scale or tail exponent is input. The IID noise may
  determine both the update and its rejection; no mark/update independence
  is required. The noise law is not renormalized after rejection.
- `MeasureTheory/Measure/Tails/Quadratic.lean`:
  `HasVanishingQuadraticTail.tendsto_nat_mul_tail` owns the purely
  measure-theoretic quadratic count×tail specialization. Existing maximal,
  kernel-transition and return-block quadratic theorems now derive from
  these general cores. No parallel production proof is retained.

The state space of the step/prefix-law interfaces now requires only a
measurable space: their six former measurable-singleton premises were unused
or avoidable by the native measurable-target Dirac identity. The endpoint and
survival law identifications keep their actual measurable-target conditions.
This is a genuine interface weakening, not an assumption that every target
set is measurable.

The independent entry
`LiteratureProofTest/Mallein2018Stable/MarkedBlocks.lean` preserves both old
quadratic direct proofs from root `158f67cade0a5f92723c7d5ad772e964f5f5b811`
and proves the source block implication
`κₙν{ξ≥n}→0 ⇒ ⌊Aκₙ⌋ν{ξ>n}→0` for fixed A≥0.
The recovered proofs originally cite the companion arXiv:1510.00602v2,
§2.2; they implement the same local exclusion/return mechanism, not the
complete stable rate of 1503.03762v2 Lemma 2.6.

## Functional block transfer to actual marked returns

`SmallDeviation/Marked/PathLawLower.lean` now connects the existing
`HorizontalTube/EndpointWindow/PathLawTransfer.lean` Portmanteau result to
the new rare-noise interfaces. No new binning, path law, killing mechanism
or Markov framework is introduced.

For joint IID observations of law ν on displacement×mark, assume the
normalized **actual block path**, including its terminal step, converges in
law to Z. Suppose its seven open limiting corridor/window events each have
mass strictly greater than p>0. If block lengths are eventually positive,
spatial scales eventually positive and `bₙν{mark>thresholdₙ}→0`, then:

- `eventually_returnBlockProbability_ge_of_pathLawLimit` gives marked return
  mass at least p/2 from every `x∈[−3εaₙ,3εaₙ]`, with the actual terminal
  position in this same interval. Corridor walls are `lower*aₙ,upper*aₙ`;
  the limiting open corridor is narrowed by `4ε` at each side.
- `eventually_corridorProbability_ge_pow_of_pathLawLimit` gives the marked
  survival bound `(p/2)^(⌊H/bₙ⌋+1)` for every H and every such x, with one
  common eventual index. Thresholdₙ remains the same across all blocks.

The native noise pushforward identifies the unmarked joint-observation
kernel with the scalar displaced walk. Portmanteau and the existing
seven-window geometry supply its uniform return rows; the already-proved
retention and return-product results supply the two marked conclusions.
The unmarked-row adapter is private, used only by these two statements.

These reusable probability statements belong outside `Lemmas/`. There are
three direct files in `SmallDeviation/Marked/`, all peer interfaces. The
existing finite-variance theorem is not replaced by a weaker coarse bound:
it additionally handles drift, different entry/terminal centers, all block
lengths in a fixed multiple interval, and the sharp long-horizon exponent.
Its proof and these results already share the native return/noise machinery;
forcing it through the new fixed-core functional interface would lose that
information or require a new derivation of its input, not remove a duplicate.

`LiteratureProofTest/Mallein2018Stable/FunctionalBlocks.lean` checks the
actual source clock `bₙ=⌊Aκₙ⌋`, κₙ→∞, and condition (2.5) at global n. It
calls the general block theorem after proving block positivity and the
fixed-cutoff error limit; it is explicitly a **source-parameter regression**,
not an independent proof of functional convergence or of the sharp rate.
The older independently recovered direct arguments remain in MarkedBlocks.
The required regression is `RandomWalk/Blocks/MarkedPathLimit.lean`.

The functional convergence and strict limiting masses remain explicit
analytic inputs. They have **not** been inferred from arbitrary raw stable
attraction in this entry, and no tightness/centering target is silently
assumed to have been solved. Stable fixed-clock instantiation, arbitrary
interior entry/terminal windows and the sharp logarithmic cost remain the
next mathematical steps. Terminal-left transfer is not needed for this
local block adapter because the existing functional block path already
contains the true endpoint.

## Remaining local-to-stable bridges and source issues

1. In Lemma 2.6, (2.5) uses the **global** n-cutoff and blocks have length
   `rₙ=⌊Aκₙ⌋`. V2 writes `E_(rₙ)` inside its block display, but then subtracts
   `rₙ P(ξ₁≥n)`. The local retained-step API keeps `acceptedₙ` fixed for every
   shorter time m, matching that loss estimate; it never changes the cutoff
   to m. This source notational discrepancy is recorded, not hidden.
2. Theorem 2.3 explicitly assumes `aₙ→∞`. Lemma 2.6 repeats only
   `aₙ/bₙ→0`. Its proof uses a diverging-width functional limit. Before a
   full sharp-rate declaration, retain the diverging-width condition and
   identify whether it is inherited notation or a missing source premise.
   The scale-free local result needs neither scale condition. For a concrete
   check of the missing premise, take symmetric ±1 increments, zero marks,
   `aₙ=1/4`, a standard Gaussian stable limit and `bₙ∼√n`. Then
   `aₙ/bₙ→0` and (2.5) hold, but the normalized walk from zero leaves
   `[-1,1]` at the first step. The survival probability is zero, not a
   probability with the asserted finite logarithmic rate. This mathematical
   counterexample is recorded here, not claimed as a new Lean regression.
3. The stable discrete entry uses a terminal-left path (endpoint at n−1);
   the v2 event includes all `j≤n`. A genuine last-step/endpoint bridge is
   required. Subtracting o(1) from an exponentially small probability is
   not a valid lower-bound argument.
4. Current raw-source functional-limit entries retain Mogul'skii's index-one
   sine-centering condition. V2 states uncentered attraction to a stable Y.
   Analyze whether a deterministic Cauchy drift is part of Y and transport
   it correctly; do not append sine centering to the paper without proof.
5. After fixed blocks: prove the source's start-uniform interior endpoint
   lower bound, handle the terminal remainder, identify the logarithmic
   cost, then assemble moving boundaries by finite partitions. Only then
   transfer the marked rate to the barrier first/second-moment estimates.

## Restart scope

V2's speed lower-bound proof already uses bounded stopping cycles and resets
an entire N-population to its leftmost position. This is distinct from the
selected-path growth trials used in Wang's finite-variance argument. It is
not an unproved novel construction to be attributed to this formalization.
The general rare-noise return result supplies one stable-compatible local
ingredient, **not** the stable selected-population restart theorem.
The original finite-variance endpoint/speed entries remain proved; their
logarithmic-square correction cannot simply be relabeled as the stable
`L*(log N)/(log N)^α` correction. Source (1.9), the reflected one-child
moment, stable norming and cycle-error expectations must all be checked in
an actual stable extension before claiming any weakened moment theorem.

## Verification boundary

`BranchingProcessTest/Probability/Kernel/RareNoise.lean` checks the general
marginal, measurable-state, correlated-noise and zero-horizon interfaces and
records exact axiom reports. The independent manifested literature entry
records the old route and the global-cutoff block calculation. Required and
literature checks run serially, with actual results retained in
`.lake/mallein-rare-noise-required` and `.lake/mallein-rare-noise-literature`.
No thesis source, PDF, dependency pin or split-repository path is changed.

### Initial rare-noise checkpoint: executed checks

On the pinned Lean/Mathlib workspace, required scope exited 0 in 400.02 s:
12,465 production build jobs (162.31 s), 195 required regression entries
including exact axiom reports (201.59 s), 83 tooling tests, static pages and
components, visualizer manifest, import boundaries, and style on 2,007
production modules. The separate literature scope exited 0 in 109.39 s:
18 independent entries, including the three reports in `MarkedBlocks`.
These are measured warm-workspace wall times, not CI or cache-hit claims.
The reports identify the precommit baseline `158f67ca` with dirty sources.
After required checks, only two production module docstrings/spacing and this
audit were updated; the final literature run and a final style check covered
that prose. No theorem statement or proof changed after the full required run.
Dependency revisions are unchanged. Remote CI has not been claimed as passed.

### Functional marked-block checkpoint: executed checks

The complete required scope exited 0 in 241.04 s: 12,467 build jobs
(6.88 s in the warm workspace), all 196 required regressions and their
reviewed axiom inventories (195.34 s), 83 tooling tests, static pages and
components, visualizers, import boundaries and style on 2,008 modules.
The separate literature scope exited 0 with all 19 entries, including the
new global-cutoff functional-block parameter regression. Production statements
and proofs were frozen throughout both runs. Reports are retained under
`.lake/mallein-pathlimit-required` and `.lake/mallein-pathlimit-literature`;
they identify root baseline `57102dd7` with dirty sources. No remote CI or
new cache-hit claim is made. No thesis/PDF, dependency pin or main change.
