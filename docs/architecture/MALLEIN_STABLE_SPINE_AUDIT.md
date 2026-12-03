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
| Theorems 2.3–2.4 | Stable small deviations and functional limit | Actual scalar attraction now constructs the full discrete path limit at its original norming for α<2, with the explicit index-one sine condition. The general stable α≠1 subrange has a source-assumption regression; strictness is now derived. Gaussian and unrestricted index-one coverage, and the sharp small-deviation statement, remain open. |
| Corollary 2.5 | Upper bound uniform over initial positions | Existing stable corridor estimates are dependencies. Exact source supremum statement and normalization need a source regression. |
| Lemma 2.6 | Small deviations with correlated rare marks | Raw scalar attraction now supplies the functional limit, stable escape constant and strict limiting window masses for marked returns (α<2, explicit index-one condition). The source floor-clock/global-cutoff specialization is checked with its deterministic norming ratio explicit. Full sharp stable rate and general entry/terminal windows/moving boundaries remain open. |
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
four direct files in `SmallDeviation/Marked/`, all peer interfaces. The
existing finite-variance theorem is not replaced by a weaker coarse bound:
it additionally handles drift, different entry/terminal centers, all block
lengths in a fixed multiple interval, and the sharp long-horizon exponent.
Its proof and these results already share the native return/noise machinery;
forcing it through the new fixed-core functional interface would lose that
information or require a new derivation of its input, not remove a duplicate.

The generic `PathLawLower` entry deliberately retains its functional-limit
and limiting-mass inputs. The new original-law specialization below derives
those inputs, rather than assuming the target analytic conclusions. The
required regression of the generic operation remains
`RandomWalk/Blocks/MarkedPathLimit.lean`.

## Scalar attraction to stable marked blocks

`FunctionalLimit/NormalizedStep/BlockLimit.lean` owns the general variable-block
operation: if the normalized full path laws converge to P, `bₙ→∞` and
`B_(bₙ)/aₙ→r` with eventual positive normalizers, then the actual normalized
block paths converge to `(scalePath r)_*P`. Stable laws, moments and a separate
tightness premise are not part of this operation. Its single proof is the
previous native product-with-Dirac/continuous-mapping argument.
`Stable/PathLimit/Block.lean` now only derives its stable base-limit input and
calls this operation; there are no parallel Slutsky proofs in production.
The old direct implementation from root `56ef749e` is preserved independently
in `LiteratureProofTest/Mallein2018Stable/BlockPathLimit.lean`.

`FunctionalLimit/Stable/PathLaw/FromIncrementLaw.lean` owns two further entries:

- `isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain` derives
  regular varying tails and, above index one, integrability and zero mean
  from scalar attraction. The applicable existing tightness regime then
  applies. The source-specific private Mogul'skii raw-input proof in
  `FromIncrementLaw/Stable/Domain.lean` now calls this same core instead of
  repeating its three-regime dispatch.
- `exists_stableClockProcessLaw_of_stableDomain` constructs P and the full
  functional limit at the **original** normalization B and stable law μ.
  Inputs are uncentered scalar attraction to a general stable μ, α<2, and
  `α≠1 ∨ IsMogulskiiIndexOneCentered ν B`. Strict stability is derived by
  the shared zero-centering theorem below. No path law, full-time process,
  tightness, canonical time constant or extra source moment is supplied.
  Reindexing yields B' and the limit `(q·)_*μ`; the proof scales its path
  law by q⁻¹, explicitly proves that the increment law returns to μ, and
  uses `B'ₙ/Bₙ→q⁻¹`. It never assumes that q=1.

`SmallDeviation/Marked/StableBlocks.lean` closes the corresponding analytic
inputs of the horizontal marked-block argument. From the actual joint IID
observation law and the scalar attraction of its displacement marginal,
with two-sided stable mass, it constructs the original μ path law P and
its native negative escape constant C. For every δ>0 there is r₀>0 such
that every fixed r>r₀ and every block family with `B_(bₙ)/aₙ→r` satisfy

`(exp((C/R^α−δ)r^α)/2)^(⌊H/bₙ⌋+1) ≤ Pν(marked corridor through H)`

eventually, uniformly over H and every initial point of the central return
core. Here `R=(upper−lower−8ε)/2`, `bₙ→∞`, scales are eventually positive,
and `bₙν{mark>thresholdₙ}→0`. The functional limit, the stable process and
the seven strict open-window masses are **derived**, not extra inputs.
There is no independence assumption within the displacement/mark pair.
The fixed amplitude r precedes n→∞; it is not an unproved growing diagonal.
This does not yet identify the sharp all-horizon logarithmic rate.

The source-clock entry `exists_corridorClockBlockLowerBound_of_stableDomain`
also derives `d=lim κν(Bₙ)/n>0`, slow variation, and
`B_(⌊Aκν(aₙ)⌋)/aₙ→(dA)^(1/α)` from the same raw scalar attraction. Its
return product therefore has base `exp((C/R^α−δ)dA)/2`. Neither a canonical
clock, a normalization ratio, nor a local error estimate is supplied.
The caller only supplies a diverging spatial scale and the original cutoff
tail `κν(aₙ)ν{mark>thresholdₙ}→0`. The floor-length error is bounded by A
times this tail, with no displacement/mark independence.

`FunctionalBlocks.lean` now uses this source-clock entry. It checks source
(2.5)'s non-strict tail and keeps the global n-cutoff on every shorter block.
The actual increment-based κ is used; this does not certify the printed
limiting-law-based norming (1.6)–(1.7), whose discrepancy remains above.
`FunctionalAttraction.lean` checks v2 Theorem 2.4's α<2, α≠1 subrange
without supplied strictness, tightness or process data; these are
source-assumption regressions, not separate independent proofs of Prokhorov's theorem.
The recovered older direct arguments remain separately manifested.

The index-one sine condition is not asserted to follow from Mallein's
uncentered attraction convention. The unrestricted α=1 drift and discrete
Gaussian-domain endpoint remain open source-coverage obligations. Continuous
Lévy functional-limit results at α=2 are not silently substituted for the
discrete IID path limit. All these probability operations are reusable
interfaces outside `Lemmas/`; only the single-file row adapter is private.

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
   For a shifted Cauchy law with characteristic function
   `exp(−|t|+i b t)` and Bₙ=n, uncentered sums Sₙ/n already have that
   same strictly 1-stable law, whereas
   `n∫sin(x/n)ν(dx)=n exp(−1/n)sin(b/n)→b`. Thus zero sine centering is
   genuinely extra when b≠0; raw attraction cannot supply it. This is a
   mathematical diagnosis, not a claimed new Lean counterexample.
   A prospective proof route (not yet implemented) is to combine tightness
   of normalized scalar sums with a rare-large-increment union bound and
   Chebyshev for centered truncated sums. Their positive-probability
   intersection would force bounded normalized truncated means. That bound,
   instead of convergence to zero, is sufficient in principle for the
   existing short-block estimates and would also address normal-domain
   increments without finite variance. It must be derived, not added to the
   final source theorem as a new hypothesis.
5. The fixed-amplitude horizontal block bound is now obtained from raw
   attraction in the stated index range. Its deterministic clock ratio for
   the actual increment-based κ is now proved as well. Next identify the
   normalized logarithmic cost as the amplitude grows, handle general entry/terminal windows and
   moving boundaries by finite partitions, then apply the result to branching
   barriers. Retain the raw/canonical time factor; the norming issue above
   makes setting it equal to one unjustified.
6. C in `StableBlocks` uses the native **negative half-width-one range**
   convention. Its relation to source (1.8)'s **positive width-one centered**
   constant needs the matching radius/sign/strict-versus-closed comparison.
   Do not identify C with −C* without that calculation.

## Strict stability is derived, not an extra source assumption

`Probability/Distributions/Stable/Attraction/Strictness.lean` proves
`IsInDomainOfAttractionAlong.isStrictlyAlphaStable_of_zeroCenter` for every
stable index, including 1 and 2. Its hypotheses are the original uncentered
attraction `Sₙ/Bₙ⇒μ` and `IsAlphaStable α μ`. No moment, functional
convergence, tightness or sine-centering condition is input.

For each a,b>0, split the IID sum into consecutive independent blocks of
lengths `⌊n a^α⌋` and `⌊n b^α⌋`. The existing norming-ratio theorem and
finite independent-block convergence give the limiting law of `aX+bY` for
independent X,Y of law μ. The combined length gives the limiting law of
`(a^α+b^α)^(1/α)X`. Native uniqueness of distributional limits and the
native `finTwoArrow` measure-preserving equivalence identify these laws:
`(μ⊗μ).map(weightedSum a b)=μ.map(alphaStableScale α a b ·)`.
Thus no translation remains. The public law theorem lives with attraction,
using the existing random-walk finite-block realization only as a private
proof dependency; it exports no new process or second block framework.

The actual-law functional limit, marked stable blocks and their source
regressions now accept a **general stable** limit and invoke this one core.
The non-Gaussian Mogul'skii raw-scale data/path/realization entries and the
normal-domain source data and continuous-boundary entries are weakened in
place as well. The normal-domain source derives strictness before choosing
its centered Gaussian representation. Strong-law definitions of stable
clock processes remain unchanged: without a zero-centered attraction
hypothesis there is no reason to weaken those definitions mechanically.

The required `StableAttractionFunctionalLimit` regression explicitly checks
that the index-one strictness bridge needs no sine condition. Strict
1-stability still permits a shifted Cauchy law with nonzero deterministic
drift; it does **not** resolve the separate sine-centering gap in the
functional tightness argument. The remaining source issues above are not
claimed complete by this bridge.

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

### Raw functional-attraction checkpoint: executed checks

Full required checks exited 0: 12,473 production build jobs (69.16 s),
197 required regressions and exact axiom inventories (207.37 s), 83 tooling
tests, static pages/components, visualizers, import boundaries, and style on
2,011 production modules. The separate literature scope exited 0 with all
21 entries. The additional entries distinguish recovered direct arguments
from partial source-assumption regressions; passing checks do not certify
uncovered parts of the article. Production statements/proofs stayed frozen
throughout these runs. Reports are in `.lake/mallein-raw-attraction-required`
and `.lake/mallein-raw-attraction-literature`, based on dirty root `56ef749e`.
These are warm-workspace local measurements, not remote CI/cache-hit claims.
Dependency pins, thesis/PDF, main and split-repository paths are unchanged.

### General-stable source checkpoint: executed checks

The new zero-centered-attraction strictness theorem and migrated raw-source
interfaces passed the full production build (12,475 jobs). The final full
required scope exited 0 in 240.57 s: all 197 required regressions with exact
reviewed axiom inventories (198.48 s), tooling, static pages/components,
visualizers, import boundaries and style on 2,012 production modules.
The separate literature scope exited 0 in 125.33 s with all 21 entries.
Reports are retained under `.lake/mallein-strictness-required` and
`.lake/mallein-strictness-literature`, based on dirty root `ecf5c693`.
Production statements and proofs were frozen throughout both runs; only
documentation was updated afterward. These are local warm-workspace checks,
not a remote-CI claim. Dependency pins, frozen thesis/PDF files, main and
split-repository paths remain unchanged. The theorem closes the strictness
input gap; the separate remaining article obligations above remain open.

## Raw clock and inverse-norming ownership

`Distributions/Stable/Attraction/Norming/Asymptotics/Inverse.lean` now owns
one inverse proof with an arbitrary positive raw clock d. Its sequential
form covers any integer blocks `mₙ/κν(aₙ)→A>0`; its floor form specializes
to `mₙ=⌊Aκν(aₙ)⌋`. Both give `(dA)^(1/α)`. The prior unit-clock entries
are derived specializations of this proof, retaining their existing
canonical-model role; no second inverse argument remains in production.
The assumptions are divergence, slow variation, `0<α≤2` and the two clock
limits. No attraction, finite variance, moment, global prefix positivity
or stable reference process is needed for this deterministic theorem.
A required regression at α=2 and d=4 checks the non-unit factor `(4A)^(1/2)`.

This checkpoint closes the raw clock assumption in the marked return
product. It does not yet convert that product to the sharp long-horizon
logarithmic rate or solve the separate index-one/Gaussian path-limit gaps.

### Raw-clock checkpoint: executed checks

Full required scope exited 0 in 265.78 s: 12,475 production build jobs,
all 197 required regression entries and exact axiom inventories (223.62 s),
tooling, static pages/components, visualizers, import boundaries and style
on 2,012 production modules. The separate literature scope exited 0 in
99.56 s with all 21 entries. Focused compilation also checked the non-unit
Gaussian-index inverse and the source-global-cutoff clock regression.
Reports are retained under `.lake/mallein-clock-required` and
`.lake/mallein-clock-literature`, based on dirty root `f9ca5c2f`.
Production statements and proofs stayed frozen throughout final validation;
only documentation was updated afterward. No remote-CI, extra cache or
full-article completion claim is made. Frozen thesis/PDF files, dependency
pins, main and split-repository paths remain unchanged.
