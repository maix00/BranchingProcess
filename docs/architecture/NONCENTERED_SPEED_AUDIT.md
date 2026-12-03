# Physical-law speed and the centered boundary core

Audit: 2026-12-03, baseline `30304e74a81c45d244c441af2ce6c2d6688b9961`;
Mathlib `26573066084e6e2aa8526ea358bc43b66d96f970`.
**Current status (2026-12-03): the single ordering-law interface is repaired.**
`MeasurableStepOrdering` now carries a measurable legal domain and requires
orderedness, child coverage and point-measure preservation only there.
`StepLaw` requires that domain a.e. under its raw law. `StepLaw.ranked` supplies
an actual law instance on lower-finite keys, with no finite-weight assumption
beyond a.e. legality. The original finite-Laplace bridge supplies that premise
when available. All affected production callers use this same interface.
Coordinatewise forest-law transport, actual affine covariance and complete
raw/sorted selected-position and endpoint trajectory laws are now proved.
The latest checkpoint below identifies each actual process with the same native
position-kernel trajectory. No recursive tree relabeling, same-old-address
pathwise assertion or inverse-defined numerical endpoint is used. Remaining
work concerns affine hypothesis and asymptotic transfer to the original model.

The following earlier sections preserve the audit chronology; references to
the globally quantified interface describe the baseline before this repair.
The latest implementation and verification scope is recorded at the end.

## Historical blocker: global sorting was impossible on the declared domain

The baseline `MeasurableStepOrdering` in `Step/Ordering/Realization.lean` required
`isOrderedBy`, `covers` and point-measure preservation for **every** raw step,
including configurations outside the support of `StepLaw.raw`. For real
identity potential, the step ξ(n)=some(−n) cannot be covered by a nondecreasing
natural-number enumeration: its slot-zero value would be at most −n for every n.
The contradiction does not involve probabilities, measurability or moments.

The required regression
`BranchingProcessTest/Branching/StepOrderingDomain.lean` proves:

- `no_global_ordering_of_unbounded_potential`: for any measurable mark space
  and potential φ with `∀a∈ℝ, ∃x, φ(x)<a`,
  `¬Nonempty (MeasurableStepOrdering ℕ ℕ X φ)`;
- `no_real_ordering`: the identity potential has this obstruction;
- `no_affine_ordering`: x ↦ θ(x−v*) has it for every θ>0.

The proof chooses raw marks with potential below −n, applies coverage, and
contradicts monotonicity from slot zero. It uses the existing ordering objects;
no alternate model or unproved assertion is introduced. A law supported on
finite or locally finite admissible steps does not fix a **global** quantifier
about other steps. This is a restriction/error in the current formal interface,
not a counterexample to the mathematical speed theorem or to a cited source.

Before affine speed transport, redesign the single ordering/law interface so
that correctness holds on actual admissible inputs, for example μ-a.e. in the
law-level data, with a total measurable map given a harmless fallback elsewhere.
A measurable admissible-domain view may serve deterministic callers, but must
not become a competing second law interface or add irrelevant moment assumptions.
Reuse native a.e. equality and measure-map transport. Do not infer any physical
speed result by eliminating the impossible global-ordering premise.

A direct source inventory finds three production files mentioning
`MeasurableStepOrdering` and forty BRW files mentioning `StepLaw`; this is a
search count, not the full transitive proof impact. The repair therefore needs
one coherent public-interface migration and affected-call audit before the
smaller affine corollary can honestly be advertised. It is not safe to rush
that migration as a ten-line wrapper within this bounded audit.

## Normalization already supplies the almost-sure valid domain

No additional raw-law moment or orderability hypothesis is needed to obtain the
following sufficient domain. With φ(x)=θ(x−v*), define Wφ=Σexp(−φ(Xᵢ)).
The existing normalization gives

\[
 \mathbb E W_\phi=1
 \ \Longrightarrow\ W_\phi<\infty\quad\text{a.s.},\qquad
 \#\{i:\xi_i\text{ present},\ X_i\le a\}
 \le e^{\theta(a-v_*)}W_\phi<\infty\quad(a\in\mathbb R).
\]

The inequality is a deterministic counting bound on each finite-weight sample.
The implemented finite-level conclusion is enough; a new numerical-cardinality
bound is not required for the repair. Exact existing owners are:

| Existing result | Role in the repair |
| --- | --- |
| `HasBoundaryNormalization.ae_totalPotentialWeight_ne_top`, `Assumptions/Structural.lean` | Derives one-step a.s. finite Wφ from the normalization itself. |
| `finite_realized_children_potential_below`, `BranchProc/Combinatorics/BranchingWalk/Step/Measure/ExponentialWeight.lean` | Finite Wφ implies finitely many present slots with φ(Xᵢ)≤b, for every b. For physical X≤a take b=θ(a−v*). |
| `isLowerFiniteBy_of_level_finite`, `BranchProc/Combinatorics/Selection/NSelection/Mechanism/Infinite/Basic.lean` | Converts these finite levels into finite predecessor sets for the value/old-slot lexicographic key; the original natural slot breaks ties without merging equal marks. |
| `measurableSet_lowerFiniteDomain`, `BranchProc/MeasureTheory/Selection/NSelection/Admissible.lean` | Supplies the measurable domain D of lower-finite candidate keys from measurable presence and pairwise key comparisons. |
| `selectFirstNFromSetTotalized` and `measurable_selectFirstNFromSetTotalized` | Already supply measurable finite prefixes, with an empty fallback off D. The fallback need not cover bad configurations. |
| `RootIndexed.stepFieldLaw_all_finitePotentialWeight`, `Step/Field/FiniteWeight.lean` | The entire countable root/address field lies in the sufficient finite-weight domain simultaneously a.s. Nonempty support transfers separately by `stepFieldLaw_ae_all_of_measure_one`. |
| `RootIndexed.stepFieldLaw_mapMarks`, `Genealogy/RootIndexed/Law/Basic.lean` | Already proves the complete independent-field pushforward under a measurable mark map. Reuse it for affine increments; do not rebuild a product law. |

D itself is a weaker deterministic requirement than finite Wφ, so a reusable
ordering construction should be lawful on D rather than bake normalization or
an exponential moment into its definition. The law assigns D full measure by
the existing chain above. Empty finite configurations may belong to D and sort
to the empty step; the model's separate a.s. nonempty assumption ensures
nonempty ordered reproduction. Finite configurations must produce a finite
prefix followed by absent slots; infinite valid configurations must enumerate
all present slots exactly once, including multiplicities.

The implemented constructor reads the rank-n child from the totalized
first-(n+1) prefix, with `none` when that rank is absent. Its proved
`mem_prefix_iff_enumerateBy` identifies every finite first-N prefix with the
returned labels at ranks below N. Existing finite `particleAtRankBy`, measurable rank/optional-lookup
fibres in `BranchProc/MeasureTheory/Selection/NSelection/AtRank.lean`, and measurable
finite-prefix selection supply the building blocks. Prove on D that these
prefixes are nested, exhaust every candidate (its predecessor count is finite),
and give a bijection with present old slots. That bijection gives full
point-measure preservation, not just value coverage. Establish coordinatewise
measurability of the optional sorted marks and choose a measurable empty
fallback off D. `Step.IsOrderable` and the finite-support increasing-enumeration
proof exist, but neither alone supplies this measurable countably infinite
construction; a pointwise classical choice is insufficient.

Finally distinguish affine **mark mapping**, for which the complete field-law
identity already exists, from **sorting/relabeling descendants**. The header of
`Step/Ordering/Realization.lean` correctly warns that local mark coverage and
point-measure equality alone do not give measurable whole-tree lineage
transport. Reuse the deterministic `orderingAddress`/`orderingTransport` if a
full tree relabeling is needed, or the actual selected-process transition-law
identification if it suffices. Do not assert that independently sorting at the
same old addresses automatically performs that recursive relabeling.

This chain establishes the a.s. domain from the requested original assumptions;
the constructor's measurable exhaustive enumeration is now proved. The
single-interface migration remains outstanding. No exceptional raw configuration
needs global coverage, and no extra moment is to be assumed to avoid this issue.

## Original data, assumptions and intended conclusion

Let μ be a probability law on indexed real offspring steps. Sums run only over
present child slots; Xᵢ denotes their physical displacement. Assume a.s. at least
one child. Fix θ > 0 and v* ∈ ℝ and put

\[
 Y_i=\theta(X_i-v_*),\quad W_\theta=\sum_i e^{-\theta X_i},\quad
 W_Y=e^{\theta v_*}W_\theta,\qquad \mathbb E_\mu W_Y=1.
\]

Use the existing spinal intensity measure, not a second bias construction:
νY(A) = Eμ Σᵢ exp(−Yᵢ) 1{Yᵢ∈A}. The normalization makes this a probability.
The genuine moment conditions can be stated as

\[
 \mathbb E_\mu\sum_i |Y_i|e^{-Y_i}<\infty,\quad
 \mathbb E_\mu\sum_i Y_i e^{-Y_i}=0,\quad
 \mathbb E_\mu\sum_i Y_i^2e^{-Y_i}=\sigma_Y^2\in(0,\infty).
\]

Here the signed sum is justified by absolute integrability. Equivalently use
integrability and zero mean of id under νY, and finite positive second moment.
The absolute first moment follows from the second moment and unit mass, so it
need not be an additional independent premise. The native
`IsCenteredSecondMoment νY (sigma^2)` only records two Bochner equalities;
in the speed entry `sigma > 0` forces square integrability, since otherwise
that integral is zero. Do not use the predicate at zero to infer integrability.
These are one-parameter weighted moments, not neighborhood exponential moments.

The existing normalized joint family/child law is

\[
 \widehat Q(d\xi,i)=e^{-Y_i}\,\mu(d\xi),\qquad
 R(\xi,i)=\log W_Y+Y_i=\log W_\theta+\theta X_i.
\]

Require the weak reproductive tail x² Q̂{R > x} → 0 and
Eμ[(minᵢ Xᵢ)⁺] < ∞. A measurable ordered realization on almost every sampled step is needed;
the present globally quantified realization cannot be used for this purpose.
A normalization is not a replacement for valid model data.
`HasSpinalWeightTail` with potential φ(x)=θ(x−v*) already expresses this exact
relative tail, including displacement/family dependence. Its normalization is
the existing joint law, not an independently sampled child. The relative tail
is not a logarithmic-square integrability assumption. See Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Theorem 1.1 (1.9), reflected to left selection; the observation in §1 after
(1.7) discusses affine boundary normalization. The core's stated moment hypotheses are weaker than the source's separate
extremal-moment assumption, but a genuine raw-model strengthening must await
the ordering-domain repair. Merely undoing normalization is not itself a
weakening of moment hypotheses.

For every deterministic nonempty finite initial cloud x of size m ≤ N, the
intended result is original-process a.s. and L¹ speed vN, with

\[
 (\log N)^2(v_N-v_*)\longrightarrow
 \frac{\pi^2\sigma_Y^2}{2\theta},\qquad
 v_N=v_*+\frac{\pi^2\sigma_Y^2}{2\theta(\log N)^2}
       +o((\log N)^{-2}).
\]

A positive θ preserves left selection; the correction therefore has the plus
sign. Existence of suitable θ,v* is an explicit assumption, not a result for
every raw law. No raw positive exponential moment, finite cross-child weight,
higher leftmost moment or separate supercriticality is to be inserted.

## What is already proved and what still needs transport

The principal core is
`BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_logSq_limit`
in `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Limit/Speed.lean`.
It assumes `StepLaw ℕ ℕ ℝ`, raw-law probability, nonempty offspring,
`HasBoundaryNormalization`, `HasSpinalWeightTail`, `HasLeftmostFirstMoment`,
and positive centered finite spinal variance of the sorted potential image.
It derives supercriticality, gives one speed for every deterministic initial
cloud, proves a.s. and L¹ convergence of normalized minima, and proves
(log N)²wN → π²σY²/2. A general `Potential` can already observe Y on raw marks,
but its `sortedPotentialImage` process has Y increments. This does not identify
that process with the original X-increment selected process.

For a physical generation k, the required same-field identities are

\[
 y_i(0)=\theta x_i(0),\quad
 Y_u(k)=\theta\bigl(X_u(k)-kv_*\bigr),\quad
 \mathcal Z_k^Y=\mathcal Z_k^X,\quad
 M_k^Y=\theta(M_k^X-kv_*).
\]

The population equality uses unchanged addresses and tie breaking, not equality
of positions. The initial cloud is scaled by θ; no v* shift is applied at time
zero. For k ≥ 1 and vN=v*+wN/θ,

\[
 \frac{M_k^X}{k}-v_N=\frac1\theta
       \left(\frac{M_k^Y}{k}-w_N\right).
\]

Thus a.s. and L¹ transfer need no extra moments once the process and law
identities are proved. The core quantifies deterministic clouds. A random-root
extension would additionally require the actual joint initial-law/branching
independence interface; L¹ cannot be claimed for arbitrary nonintegrable random
initial positions. No such extension is claimed here.

### Available interfaces and precise restrictions

- `Potential` is an arbitrary measurable scalar observation. It can represent
  x ↦ θ(x−v*) immediately. In contrast, `AdditivePotential.map_displace` in
  `BranchProc/Combinatorics/BranchingWalk/Basic/Position/DisplacementMap.lean` requires an
  additive homomorphism and cannot be applied to this affine increment map.
- `Step.map` and `StepPresentation.map_indexedLaw` already implement mark maps
  and their one-step law pushforwards. Reuse them. `StepLaw` stores raw law,
  potential and a measurable ordering; there is no checked complete affine
  selected-process/law transport entry among the inspected owners.
- `IsFirstNBy.image` in `BranchProc/Combinatorics/Selection/NSelection/Mechanism/Infinite/Basic.lean`
  transfers a selected segment under a strict-key-order-preserving injection.
  With the identity address map it supplies the needed order argument.
  `selectFirstNFromSetTotalized_congr_value` only handles equal keys, so it
  cannot directly replace this step: lower-finite domains and lexicographic
  key orders must also be transported.
- `selectedPopulationTotalized` and `selectedPopulationEndpointWithParameter`
  use the generic totalized selector. They do not define the original model
  by a finite unit-exponential-weight test. The existing ranked batch/run tools
  do use that sufficient condition, so they cannot simply be applied to raw X
  with a new assumption EΣexp(−Xᵢ)<∞. Normalized exponential summability already
  gives the needed physical lower finiteness via the order equivalence.
- Existing `infiniteOffspringRun_shift` shifts initial positions with offspring
  fixed; it is not affine covariance of increments with generation-dependent
  recentering. The root-indexed actual selected process still needs that proof.
- Optional marks on absent edges have zero default value. The affine identity
  for accumulated displacement is false on arbitrary unrealized paths when
  v* ≠ 0: one absent edge has both default sums zero but proposed right side
  −θv*. Prove it on surviving paths and use
  `selectedPopulationTotalized_surviveAlong`. The endpoint zero fallback on
  empty populations likewise requires the actual nonempty-population event.

The normalized leftmost moment is equivalent to the physical one: on nonempty
steps, Ymin=θ(Xmin−v*), with
(Ymin)⁺ ≤ θ((Xmin)⁺+|v*|) and
(Xmin)⁺ ≤ (Ymin)⁺/θ+|v*|. `StepLaw.tiltedPotentialLaw_sortedPotentialImage`
and `sortedPotentialImage_hasSpinalWeightTail_iff` already transfer the spinal
law and tail through sorting. After repairing the ordering domain, what remains is their measurable affine
raw-law specialization, not another bias law or fluctuation estimate.

## Optional log-Laplace reading

If m(s)=EμΣexp(−sXᵢ) is positive finite where used and ψ(s)=log m(s), then
normalization gives v*=−ψ(θ)/θ. Only with justified differentiation of these
expectations can one additionally write

\[
 v_*=-\psi'(\theta),\qquad
 \sigma_Y^2=\theta^2\psi''(\theta),\qquad
 \frac{\pi^2\sigma_Y^2}{2\theta}
       =\frac{\pi^2\theta\psi''(\theta)}2.
\]

Pointwise weighted integrability must not be advertised as differentiation on
a neighborhood. This readable corollary needs its own differentiation hypotheses;
the base physical-law theorem must not inherit them or totalize an infinite
Laplace expectation into a spurious finite logarithm.

## Ownership, bounded implementation plan and remaining-source inventory

No directory movement is justified before the transport proof exists. Keep the
centered speed core and the future physical-law entry in the existing speed
subject (`Frontier/AsymptoticSpeed/Limit/Speed.lean`, or one peer affine module
if its size warrants it), with a directed call to the one centered proof.
Do not add Original/Noncentered/Speed hierarchies or compatibility aliases.
Reusable strict-order covariance belongs with generic selection; surviving-path
affine accumulation belongs with deterministic branching-walk positions;
measurable field/law transport belongs with branching law/process owners.
Only genuinely nonreusable cross-file assembly belongs in their one `Lemmas`
grouping; none of these complete reusable covariance results should be hidden
there merely because they are intermediate to the speed formula.

Implementation estimate: first one coherent ordering-domain/interface repair
with an audit of its roughly forty direct `StepLaw` clients; then three affine
transport stages below, likely 2–4 owner module additions/extensions plus
focused regressions. The affine stage is hundreds rather than tens of Lean
lines. These are scope estimates, not measured runtimes. The foundational repair
has a wider interface impact and must be validated before packaging the corollary:

1. Strict-key-order/totalized-selector covariance and alive-path affine position
   identities; derive actual population and nonempty endpoint covariance.
2. Native step/field-law pushforwards, compatible sorting and initial-cloud
   transport; derive normalized moments/tail from explicit physical conditions.
3. Call the centered core once, transfer a.s./L¹ and the logarithmic limit,
   and expose the genuine physical-law speed theorem. Add a ψ corollary only
   when its differentiation identities are justified.

The missing work is first valid ordering data, then interface transport; it
does not call for a different speed-estimation proof. This round stops after
proving the ordering obstruction and identifying the remaining transport; no theorem assumes its own process
identity or presents an inverse-defined numerical endpoint as the original model.

The current checklist's other source boundaries remain separate: conditioned
survival normalization/analytic evaluation and Tauberian transfer are open and
paused; the historical Theorem 1.3 identifier still needs exact statement
matching; Kyprianou's own-life/birth-information convention and arbitrary
optional-line limit identification retain their stated restrictions. Mogulskii
Theorem 4's relative general-M source rate is now proved, so its old mapping
must not list (38)–(44) or the general-M assembly as open. This inventory refers
to checked entries, not a new claim that every result in BRW.pdf or Shi's book
has been audited or proved. No source conjecture is marked solved by renaming.

## Initial audit verification

The three counterexample declarations compile and use only the reviewed
`propext`, `Classical.choice`, and `Quot.sound` axioms; they are registered in
`scripts/lean-test-registry.json`. The final command
`python3 scripts/check.py --scope full --output-dir .lake/noncentered-speed-ordering-required`
returned exit 0 for all six steps: 67 tooling tests, production build,
visualizer validation, all 188 Lean regressions and their axiom checks,
import boundaries and Mathlib style. `git diff --check` passed. No production
Lean declaration or dependency pin changed, so the existing literature proof
sources were not rerun for this audit; no new speed theorem is certified by
these checks. Chinese thesis sources, PDFs and main remain untouched.

## Completed first repair step: ranked constructor

The follow-up after `37e44c95` adds three subject-level modules without moving
existing files or adding a probability-law interface:

- `BranchProc/Combinatorics/Selection/NSelection/Enumeration.lean` defines `enumerateBy`
  by native finite totalized first-(n+1) selection followed by optional rank
  lookup. Its exact some-fibre counts complete-set strict predecessors. Finite
  prefixes agree with the original first-N selector. Coverage is unique for
  each **old label**, keys strictly increase along present ranks, there are no
  gaps, finite candidates end at their cardinality, and infinite valid sets
  have every rank. `enumerateBy_tsum` reindexes arbitrary topological additive
  commutative monoid sums over original candidate labels; no summability premise
  is needed for this bijective reindexing.
- `BranchProc/MeasureTheory/Selection/NSelection/Enumeration.lean` proves optional-label
  measurability from the existing measurable finite prefixes and rank fibres.
  Labels are countable, with measurable singletons; ordered values need only
  measurable pairwise key comparisons. No samplewise choice of an infinite
  enumeration is used. Classical finite choices in native selectors have
  unique mathematical specifications and proved measurability.
- `BranchProc/Combinatorics/BranchingWalk/Step/Ordering/Ranked.lean` defines `Step.ranked`
  for natural old slots and an arbitrary measurable mark space, using the
  existing `Potential`. Sorted output is always ordered, including the empty
  off-domain fallback. On the lower-finite domain every old present slot
  occurs exactly once with its mark unchanged, and the full `stepPointMeasure`
  is preserved. Equal marks are never identified: proof reindexes old labels,
  then evaluates their Dirac sums. Finite supports terminate exactly at their
  cardinality. The entire optional-step map is measurable without measurable
  singleton or standard-Borel assumptions on the mark space.

This leaves `MeasurableStepOrdering`/`StepLaw` unchanged: its universal coverage
premise remains impossible in the cases proved by the counterexample. The new
constructor supplies the lawful data on the actual domain for the next coherent
migration. It does not assert arbitrary whole-tree lineage relabeling or the
noncentered physical speed theorem. Existing `Step.order h` remains the chosen
algebraic witness for its separate orderability predicate; no duplicate sorting
law or replacement proof of its finite-support theorem is introduced.

All one-file tactical support is private. The complete reusable constructions
and invariants stay outside `Lemmas`; no new proof-support directory is needed.
The required regression covers infinitely many coincident marks (a lower-finite
key domain without finite exponential weight), a finite two-child repeated-mark
step, measurable arbitrary mark spaces, and the actually decreasing invalid
step whose entire output is empty. It also audits every new public declaration.

Follow-up verification command:
`python3 scripts/check.py --scope full --output-dir .lake/ranked-step-ordering-required`.
All six steps returned exit 0: 67 tooling tests, the 12,405-task production
build, visualizer validation, all 189 Lean regressions, import boundaries and
Mathlib style on 1,977 production modules. All 23 new public declarations are
registered for axiom inspection and use only `propext`, `Classical.choice`,
and `Quot.sound`. `git diff --check` passed. No reference proof was replaced,
so unchanged advisory literature proofs were not rerun. No dependency pin,
existing `StepLaw` declaration, thesis source or PDF was changed.


## Finite Laplace expectation and the legal domain (2026-12-03)

The deterministic sorting owner has no normalization hypothesis. The existing
`finite_realized_children_potential_below` is now proved for every exponent
`θ < 0`, not only `-1`: if `Wθ = Σ exp(θ φ(mark))` is finite, then every
potential sublevel is finite because each present slot below `R` contributes
at least `exp(θ R) > 0`. Its existing population/path callers specialize this
one proof at `θ = -1`.

`Step/Ordering/Domain.lean` supplies the probability-law bridge:
finite `∫ Wθ dμ` implies `Wθ < ∞` μ-a.e. and hence lower-finite
potential/old-slot keys μ-a.e. Neither `μ` being a probability measure nor
nonempty offspring is needed. `HasBoundaryNormalization` now derives its
finiteness conclusion from this general theorem. The existing field theorem
also accepts arbitrary `θ` and finite expectation instead of normalization;
its product-law argument is unchanged. The regression composes the domain
with `Step.ranked_pointMeasure` for arbitrary measurable marks and measures.
These reusable statements stay outside `Lemmas`; there is no new ordering-law
interface and no migration of the impossible global `StepLaw` premise yet.

For original real displacements put `θ = -β`, `β > 0`. A finite real
`ψ(β) = log E Σ exp(-β X)` supplies this finite exponential expectation;
no equation `ψ(β) = 0` is needed. The Lean premise uses the nonnegative
extended integral directly: defining `ψ` by first applying `ENNReal.toReal`
to an infinite expectation would incorrectly turn that infinity into zero.
An empty offspring law still has a valid sorting domain although its logarithm
is `-∞`. Conversely finite exponential weight is sufficient, not necessary
for lower-finite keys (the existing infinite repeated-mark regression shows
this).

### Source correspondence and next public-entry boundary

Zhan Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151 (2015),
§1.4, Theorem 1.3, printed pp. 7–9, equations (1.5)–(1.6), states the ordinary
**unselected** BRW result: if `ψ(0) > 0` and `ψ(β) < ∞` for some `β > 0`,
then on nonextinction `min V_n / n → -inf_{s>0} ψ(s)/s` a.s.
The author manuscript is available at
<https://igor-kortchemski.perso.math.cnrs.fr/MAP575/docs/brw.pdf>.
The displayed proof restricts to nonempty offspring and finite offspring
mean; it uses the many-to-one formula, Liggett's subadditive result, and
supercritical embedded block descendants. Its stated full generality requires
the associated truncation/survival reductions. This audit does not claim those
reductions have been implemented merely from the restricted displayed proof.
The attached `BRW.pdf` begins “Fudan University, Fall 2023”; the cached source
text does not identify its author. It is not attributed to Élie Aïdékon without
further bibliographic evidence.

Keep these four statements separate:

1. Finite `ψ(β)` supplies a.e. legal sorting, as just proved.
2. Shi Theorem 1.3 concerns the unselected BRW on survival, not finite-N
   speed or a log-squared correction.
3. Finite-N a.s./L¹ speed and the large-N linear limit require separate source
   checks and original-law interfaces. Finite `ψ(β)` alone does not imply
   an integrable finite-N speed. For example, let every parent have two
   children at the same nonnegative displacement `Z`, with `E Z = ∞` and
   independent families. Then `E Σ exp(-β X) ≤ 2` for all `β > 0`, but
   for `N = 1` the position is the sum of i.i.d. copies of `Z` and its speed
   diverges to infinity by applying the strong law to `Z ∧ A` for each `A`.
   Also, a positive empty-family probability makes a fixed finite-N system
   eventually extinct: each generation has conditional extinction probability
   at least `P(empty)^N`. Neither issue is resolved by a finite Laplace value.
4. The critical correction requires the stronger tangent normalization and
   centering for `Y = β(X-v*)`, positive finite spine variance, the precise weak
   tail condition and leftmost positive first moment. Only after those
   conditions and affine process-law transport are proved can the centered
   core yield `v_N = v* + π² σY²/(2β (log N)²) + o((log N)^(-2))`.
   Differentiability formulas for `ψ` are separate corollaries, not implicit
   additional assumptions of the base statement.

The next interface repair remains law-a.e. sorting correctness with measurable
empty fallback, reusing `Step.ranked`, before raw-law affine selected-process
transport. The current round neither strengthens linear-speed assumptions to
critical ones nor claims the physical speed theorem from the old global
ordering premise.

Verification: `python3 scripts/check.py --scope full --output-dir
.lake/finite-laplace-domain-required` completed with exit 0 for all six steps:
67 tooling tests, the 12,407-task build, visualizers, all 190 Lean regressions
and their registered axiom audits, imports, and Mathlib style on 1,978 production
modules. The four printed declarations in the new regression use only
`propext`, `Classical.choice` and `Quot.sound`. `git diff --check` passed.
No source-specific proof was replaced; unchanged advisory literature proofs
were not rerun. Thesis sources, PDFs and dependency pins were not modified.


## Single legal-domain StepLaw migration (2026-12-03)

The former global fields have been replaced in place, not retained as a second
interface. `MeasurableStepOrdering` stores `domain`, its measurability, and
orderedness, coverage and point-measure preservation on that domain.
`StepLaw.ae_domain` supplies raw-law a.e. legality. The complete ranked map is
still measurable on all configurations and returns the empty step off its
lower-finite domain. Its raw probability law need not exclude invalid inputs
pointwise; it only assigns them zero measure.

`MeasurableStepOrdering.ranked` and `StepLaw.ranked` reuse `Step.ranked` and its
existing full-coverage, orderedness, measurability and counting-measure proofs.
The law constructor accepts a.e. lower-finite keys directly; finite negative
exponential expectation is sufficient, not required. The regression constructs
an actual probability-law instance for infinitely many coincident real marks,
whose total exponential weight is infinite. It also checks the invalid
decreasing input is sent to the empty fallback by that same instance. The
old obstruction tests now reject only a purported full-space legal domain,
not the corrected structure itself.

Existing pointwise `StepLaw` invariants now take an explicit domain-membership
proof. Integrated child counts, nonemptiness probabilities, normalization,
cross weights and the joint spine/total-weight law instead use
`lintegral_congr_ae`, `measure_congr` or `measure_mono_ae` on the full-measure
domain. In particular the supercritical selected-split probability has been
migrated; no caller silently treats null invalid configurations as valid.
The arbitrary-measure ordered-law statement uses a.e. set congruence, not a
finite-measure lemma and not a newly added finiteness premise.

`StepLaw.field_ae_domain` applies the existing countable-coordinate full-measure
field theorem. `StepLaw.field_map_ordering` uses Mathlib's
`Measure.infinitePi_map_pi` twice: for the product over roots and then for the
product over fixed addresses. It identifies the coordinatewise field pushforward
when the raw and ordered slot type is the same, without countability of roots
or addresses. These maps act at fixed addresses. They do not purport to transport
the old descendant attached to a raw slot to its new ordered-slot address.
That random whole-tree relabeling and the selected-process affine covariance
remain explicit next steps; the raw physical speed theorem was not reproved.

The separate `StepPresentation.IsMeasurablyOrderable` remains an existence
property for a specified measurable random function, with pointwise conclusions
at all its samples. Its composition theorem now explicitly requires that
function to take its values in the rule's legal domain. It is neither a second
raw-law interface nor an assumption that all raw configurations can be sorted.
No new `Lemmas` directory or compatibility alias is introduced. All new reusable
constructions stay with their existing ordering owners.

Candidate future route only, not a claimed proof: Shi's general unselected
linear speed lower bound may use first-moment Chernoff and Borel–Cantelli;
the upper bound may use bounded-family/bounded-displacement truncations,
supercritical surviving subtrees and upward conditional-expectation convergence.
The uniform comparison of truncated variational speeds and the survival
amplification need their own proof. They were not pursued in this migration.

Verification: full required checks in `.lake/step-law-domain-required/report.json`
returned exit 0 for all six steps: 67 tooling tests, the 12,407-task production
build, visualizers, all 190 Lean regressions and their registered axiom audits,
import boundaries, and Mathlib style on 1,978 production modules. The separate
advisory `.lake/step-law-domain-literature/report.json` also returned exit 0;
all 17 source-proof entries passed, including the preserved endpoint and speed
proofs. All four new public constructions/theorems are explicitly registered
and audited with only `propext`, `Classical.choice` and `Quot.sound`.
`git diff --check` passed. No thesis source, PDF, dependency pin or main branch
was modified. No old-path or old-interface compatibility aliases were added.


## Actual selected-process affine bridge (2026-12-03)

This stage closes affine mark mapping for the existing physical process,
without claiming the still missing raw/sorted-process identity. No new speed
proof, initial-law extension, source-proof route or moment assumption is added.
The transformed endpoint is the existing
`RootIndexed.selectedPopulationEndpointWithParameter` evaluated on the
transformed root vector and field, not an inverse-defined numerical observable.

The reusable chain is:

1. `selectFirstNFromSetTotalized_congr_key` preserves the totalized selector
   under candidate-key order equivalence, including failure of lower-finiteness.
   It permits different ordered value spaces and constrains only candidates.
   The old equal-value theorem now derives from this single general proof;
   its separate admissibility/finite-selection proof is removed.
2. `displaceWith_affine` proves affine accumulation on realized paths, for
   arbitrary marks and a commutative displacement ring. It needs no order or
   probability. `RootIndexed.position_affine` includes scaled initial roots.
   Survival is essential because absent edges are zero-defaulted rather than
   mapped from zero to the affine intercept.
3. `RootIndexed.selectedPopulationTotalized_map` proves exact covariance under
   arbitrary mark maps with the increment interpretation composed accordingly.
   `selectedPopulationTotalized_affine` then proves equality of actual selected
   addresses under scaled roots and positive affine increments. Both statements
   hold on every field, including the empty inadmissible fallback. The affine
   argument uses candidate survival, generation depth and unchanged lexicographic
   tie indices; it does not apply an affine displacement identity to dead paths.
4. `selectedPopulationEndpointWithParameter_affine` identifies the actual
   generation-n endpoints for roots `a x` and increments `a X+b`, `a>0`:
   `M'_n = a M_n + n b` on nonempty generations, and `M'_n = 0` otherwise.
   `endpointTrajectoryLaw_affine` gives the full joint endpoint law under
   `μ.map (Step.map (a·+b))` as the corresponding pushforward under the original
   actual field law. It uses the existing `stepFieldLaw_mapMarks` and Mathlib
   `Measure.map_map`; no new product law or random address permutation is built.

The trajectory-law theorem assumes only probability of the offspring law and
positive scaling, with a deterministic arbitrary finite-root initial vector.
It needs no normalization, integrability, finite offspring, spinal tail or
ordering assumption. It covers zero capacity and empty initial clouds with
exactly the existing endpoint convention. For critical normalization set
`a=θ` and `b=-θ v*`: roots are `θ x`, with no `v*` shift at time zero, and on
nonempty generations `M'_n=θ(M_n-nv*)`.

### Precise remaining original-speed obligation

The actual process law with unsorted raw offspring `μ` has not yet been
identified with the actual process law with offspring
`μ.map (Step.ranked realPotential)` (or its affine-potential counterpart).
Point-measure preservation at one parent and the fixed-address product-field
pushforward are proved. They do not alone prove the equality of selected
trajectory laws: when a child slot moves, its future raw subtree is attached
to its old address. The new affine mark map does not move slots and therefore
has no such issue.

The shortest next route should first identify one-step **position** transition
laws under local sorting and then propagate finite-dimensional/full trajectory
laws using the existing ranked-environment/causal installation machinery. If
that cannot be completed with the current interfaces, a measurable recursive
address relabeling is an alternative, not an assumed prerequisite. No equality
of old-address sorted trees is silently used here.

Almost-sure speed and `L¹` convergence for the physical raw model will require
this actual raw/sorted law identity before applying the centered core. The
exact affine trajectory law is already strong enough to transport measurable
trajectory events and one-time norm integrals via Mathlib once that identity
and a.e. nonempty generations are supplied. This stage does not insert those
missing conclusions as hypotheses of a purported completed speed theorem.
Without nonemptiness the indicator cannot be dropped: an empty population has
both endpoints zero, whereas the unguarded expression `a M_n + n b` equals
`n b`. The regression tests this empty endpoint, the zero-defaulted missing
edge, and nonzero initial roots under `a=2,b=-6`.

All new results are reusable subject-owned statements outside `Lemmas`.
No source-specific proof was replaced; only the generic equal-value selector
proof now delegates to key-order covariance. Thesis sources/PDFs, dependency
pins and main remain unchanged.

For a precise next target, write `Dμ(initial)` for the law of the actual full
endpoint sequence `n ↦ selectedPopulationEndpointWithParameter m N n
(initial, field)` under `finiteRootStepFieldLaw μ m`. The missing equality is
`Dμ(initial) = D(μ.map (Step.ranked realPotential))(initial)`.
First pursue it under a probability law with a.e. finite real potential
sublevels (finite Laplace expectation at some positive parameter is sufficient),
using the canonical root/address order. This formulation does not need to
assume nonempty offspring merely to compare trajectory laws; nonemptiness and
positive capacity are separate conditions for using a speed theorem without
its empty-population indicator.

The obstruction to a fixed-address samplewise argument is concrete. For one
root and capacity one, give the root children increments `[1,0]`; give the old
child at address `[0]` one increment `0`, and the old child at `[1]` one
increment `100`. The original second-generation endpoint is `100`. Sorting
each step but retaining its old parent address gives second-generation
endpoint `0`. Every local counting measure is preserved. This is a deterministic
counterexample to samplewise fixed-address equality, not to the desired
trajectory-law equality under i.i.d. fields. It explains why one-step transition
laws or a genuine descendant transport still have to be proved.

Verification: `.lake/actual-affine-process-required/report.json` has exit 0
for all six required stages: 67 tooling tests, the 12,417-task production build,
visualizers, all 191 Lean regressions with their registered axiom audits,
import boundaries and Mathlib style on 1,983 production modules. The separate
`.lake/actual-affine-process-literature/report.json` has exit 0 and all 17
source-proof entries passed. The new regression audits all seven new public
results and the refactored equal-value corollary; only `propext`,
`Classical.choice` and `Quot.sound` occur (the displacement/position algebra
uses only `propext` and `Quot.sound`). `git diff --check` passed. No frozen
thesis/PDF, dependency or main-branch changes were made.


## Capped counts and the actual remaining trajectory interface (2026-12-03)

The raw/sorted selected-trajectory equality is **not closed by this stage**.
No raw-model speed entry or almost-sure/L¹ transfer is advertised from the
single-step results below.

The exact common single-step observation is now proved in the existing
first-N framework. If `S` satisfies `IsFirstNBy N value candidates S`, then

`((S.filter (value ≤ a)).card : ℕ∞) = min N {q ∈ candidates | value q ≤ a}.encard`.

The proof includes finite and infinite threshold sets, without a countability,
finite-sublevel, nonempty or full-capacity assumption. Consequently equal
**capped** candidate threshold counts determine selected counts even when
uncapped masses differ. In particular two finite zero-position candidates and
infinitely many zero-position candidates have the same first-two measure.
The two label spaces, their orders and their tie-breaking conventions may differ.

`BranchProc/MeasureTheory/Selection/NSelection/CountingMeasure.lean` uses Mathlib's
`Measure.ext_of_Iic` to identify the entire selected real counting measure.
`selectedCountingMeasure` observes the already-existing totalized first-N
selector by a finite Dirac sum. Its measurability uses the existing measurable
selector, the countable finite-set partition, and native measurable Dirac sums.
`selectedCountingMeasure_map_eq` identifies the law of this observation under
a measurable fresh-batch change when lawful candidate sets have equal capped
threshold counts a.e. It does not assume equality of output measures or laws.
No probability/finiteness hypothesis on the input measure is required.

The new results are complete reusable deterministic/measure-theoretic objects,
so they stay outside `Lemmas`. The finite-threshold proof and the auxiliary
finite-Dirac-sum measurability proof are private in their single owners.

Existing proof reuse is substantive: the approximately hundred-line proof of
`firstNBy_orderKey_thresholdCounts_eq_of_bijectivePartnerSets` has been replaced
by a candidate-threshold subtype equivalence and the general capped-count
formula. Its two exact-cardinality premises have been removed. Its actual
`InitialPopulation/Trajectory/RunBridge.lean` caller no longer passes them.
The bridge still uses full cardinality elsewhere to represent its state as
`Fin N → ℝ`; that condition has not been silently removed from the whole theorem.

### Existing fresh-law infrastructure and the precise obstacle

`Selection/PopulationBatch.lean` already proves
`selectedPopulationRankBatch_hasLaw_generationEnvironment` for the actual
root-indexed field, using the native fresh selected-root sampling machinery.
This result does **not** require rebuilding independence or a tree-address
permutation. `InitialPopulation/Trajectory/RunBridge.lean` already identifies
the actual trajectory with the fixed-size ranked run when all those ranked
batches are good and every selected population has cardinality N.

However, `selectedPopulationRankRoot` currently branches on `population.card = N`.
In the other branch it sends **every** rank to the predetermined address
`(i, List.replicate n 0)`, rather than keeping the actual surviving ranks and
filling only missing ranks. That totalization correctly preserves depth and
injectivity and therefore its i.i.d. batch law; it does not provide the actual
active parents for a smaller population.

Also `Limit/InfiniteOffspring/Repair.lean` defines a repairable batch by finite
negative-exponential weights and one or more children per parent. A bad batch
is replaced by one zero-displacement child per parent. That interface is
appropriate for its nonextinct full-capacity model but cannot stand for the
requested process with empty offspring. For example, from one root at position
1 under the deterministically empty offspring law, the actual first endpoint
is 0 by the existing empty-population convention; the repaired run instead
retains a zero-displacement child and stays at 1. This is a counterexample to
using that repaired run as an arbitrary-law actual process, not a counterexample
to equality of the two **actual** raw/sorted laws (both actual processes die).

One possible connection would retain the true active ranks when
the population has size k≤N, fill only absent ranks with distinct unused/fresh
addresses, and observe the state by its size and optional ranked positions (or
its finite position measure). Reuse the existing selected-root depth,
measurability and i.i.d.-batch law, rather than building a parallel i.i.d. theory.
The new capped-count/common-transition criterion then compares raw and locally
sorted offspring at that same observed state. A conditional-step/finite-prefix
law induction must still connect these transition observations to the whole
actual path law. No new process has been introduced with that missing identity
as an assumption, and no nonempty/full-capacity restriction has been added to
the desired general path-law goal.

The preserved source-proof regressions remain separate. This stage replaces a
generic matching proof and weakens a generic dependency; it does not change a
reference's stochastic proof route. No thesis source or PDF is modified.


A potentially shorter route is already supported by the existing abstract
finite-population branching machinery. In
`Genealogy/Exploration/Abstract/StoppedPopulation/CellFactorization.lean`,
`abstractStoppedPopulation_cell_factorization` accepts an arbitrary adapted
finite population with the required depth property. At a deterministic time,
apply it directly to `RootIndexed.selectedPopulationTotalized`, split by its
finite population cell and then by the finite spatial-rank permutation within
that cell. This supplies the actual active k roots and the k-fold fresh product
law, including k=0, without extending a deficient rank set to N fake parents.
The conditional finite-prefix/path-law induction and its canonical variable-size
position observation still need to be assembled; no such result is claimed here.

Do not directly substitute the concrete
`selectedPopulation_cell_factorization` or
`selectedPopulation_stoppedSubtrees_factorization` from
`Genealogy/Exploration/Selected/CellBranching/` for this adapter without checking
their process. Those declarations concern the older `selectedPopulation`,
which first inspects N slots per parent. That is different from the full
`RootIndexed.selectedPopulationTotalized` on an unsorted raw field. Their
common abstract branching proof can be reused; the concrete finite-prefix
process must not be silently identified with the desired full process.
This finding supersedes treating a change to the fixed-N sampler as mandatory.
It also avoids rebuilding random-cardinality branching or i.i.d. independence.

The first raw/sorted BRW path-law target should retain a.e. finite real
sublevels, or another explicit hypothesis guaranteeing legality of **both**
global child candidate sets, without adding nonempty offspring. The existing
finite-Laplace bridge supplies finite sublevels at any negative exponent.
For general infinite ties, a legal single-parent enumeration alone does not
justify discarding the global totalized selector's admissibility test. The
new capped-count results deliberately retain that test in their transition-law
criterion. They do not claim that an invalid selector represents a physical
first-N transition merely because its input counting measure is known.

Verification: all six stages of `.lake/selection-countmeasure-required/report.json`
returned exit 0: 67 tooling tests, the 12,421-task production build, visualizers,
all 192 Lean regressions with their registered axiom inventories, imports and
Mathlib style on 1,985 production modules. The separate literature report also
returned exit 0 and all 17 preserved proof entries passed. Eight declarations
(the seven new public results and the weakened matching theorem) are audited
explicitly by `SelectionCountingMeasure.lean`; only `propext`,
`Classical.choice` and `Quot.sound` occur. Regressions include infinite equal
values, a below-capacity selection, an empty candidate set, and a nontrivial
fresh-coordinate swap under an arbitrary possibly asymmetric input measure.
`git diff --check` passed. No thesis source, PDF, dependency pin or main branch
was modified. This verification does not upgrade the open full trajectory-law
statement to a completed theorem.


## Actual active batches and locally ordered transitions (2026-12-03)

This stage proves two missing ingredients without changing the selected process.
For `P = stepFieldLaw μ`, `E = A ∩ {population n = s}`, any generation-`n`
measurable past observation `Z`, and `b_s(ω)(p)=ω(p.root,p.address)`,
`RootIndexed.selectedPopulationTotalized_batchLaw_on_cell` proves

```
(P.restrict E).map (Z, b_s)
  = ((P.restrict E).map Z).prod (Measure.pi (fun _ : s => μ)).
```

Here the population is **RootIndexed.selectedPopulationTotalized**, which
considers all children. The only condition on the cell `s` is that its nodes
have depth `n`. Impossible-depth cells have zero probability and can be removed
when assembling the countable partition. The theorem uses the existing fixed
subtree event factorization, projects to root steps, and applies native finite
product measure extensionality. It neither rebuilds independent branching nor
uses the older front-N-slots selected process. There is no full-capacity,
nonempty offspring, finite offspring, normalization, or moment premise.
Zero-probability cells are retained as zero restricted measures, without division.

The deterministic observation `Population.selectedOffspringCountingMeasure`
uses the **existing** totalized first-N selector on *all* optional offspring
in a parent batch. `update p x` may be any measurable real update, not necessarily
addition or the potential used to sort the marks. The common single-step law is

```
(pi L.sorted).map (selectedOffspringCountingMeasure N update)
  = (pi L.raw).map (selectedOffspringCountingMeasure N update).
```

It follows from complete mark-point-measure preservation and the already proved
capped-threshold count theorem. The only domain assumption is finite mass below
every updated real threshold, a.s. for each of the finitely many active parents.
This derives lawful selection on both sides, for arbitrary label tie orders.
The raw and ordered slot types may differ; marks may coincide; empty and
under-capacity selections and countably infinite offspring are included. No
boundary normalization or exponential moment is needed in this theorem.
The existing finite-Laplace result is one sufficient source of finite sublevels
for the additive original-model use, not a necessary premise of this owner.

`StepLaw.selectedOffspringCountingMeasure_jointLaw` retains a random past state
`x` and permits jointly measurable updates `update x p mark`. The past law `ρ`
is arbitrary, including a nonnormalized cell restriction. The sublevel assumption
is only for `ρ`-a.e. state, rather than every possible state. Native product
integration derives this joint identity from the fixed-state theorem. It does
not assume the desired output law as an input. Its proof is not duplicated.
The sample-dependent measurability theorem similarly subsumes the fixed-update
measurability proof. The optional Dirac-sum cardinality formula is now shared by
integer-valuedness and selection, removing the previous internal duplicate count
calculation.

**Not yet proved:** these are not the full raw/sorted actual trajectory laws.
The next obligations are (1) identify the actual successor's finite position
measure with the batch observation using parent/child address extension and
position recursion; (2) identify transitions at equal position observations via
finite parent re-enumeration, preserving repeated positions; (3) perform finite
prefix induction and native product-path measure extensionality. In particular,
equality of the address-valued population-cell laws is neither true nor required.
The common state must retain population size/multiplicity; the zero endpoint of
an empty population alone cannot determine its transition. No physical-law speed
corollary is claimed before that chain is completed. The prior affine trajectory
law and centered speed theorem are unchanged.

Ownership: the batch observation is deterministic/measurable mathematics under
`BranchProc/Combinatorics/BranchingWalk/Population`; law invariance belongs to the existing
`StepLaw` ordering owner; actual selected-process freshness belongs to its process
owner. All local summation and domain helpers are private. The seven direct
ordering modules are peer interfaces of one object, so no additional layer or
`Lemmas` grouping is needed. No thesis source, PDF, dependency or main branch
is modified.

Verification for this stage: the final serial required report
`.lake/offspring-transition-required-serial/report.json` has all six actual
return codes 0: tooling (67 tests, 22.35 s wall/19.90 s child CPU), production
build (12,427 tasks, 25.39/36.14 s), visualizers (1.97/1.92 s), regressions
(all 193 including the new joint-law and empty-population cases, 195.78/393.63 s),
imports (5.18/3.73 s), and style (1,988 modules, 3.59/3.24 s). The independent
literature report `.lake/offspring-transition-literature/report.json` has
return code 0, all 17 entries passing, 312.19 s wall/551.88 s child CPU.
The pinned toolchain is Lean 4.36.0-rc2 and Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`. Nine new declarations are registered
for explicit axiom audit; only `propext`, `Classical.choice` and `Quot.sound`
occur. `git diff --check` passes.

A prior concurrent required build reported a missing
`Cloud/Order/SliceDominatingMap.olean` while the independent literature process
was also building shared dependencies. The serial required rerun above passed
without changing any Lean source after that attempt. The failed/cancelled
attempts are not counted as successful verification. The completed serial run,
not the existence of cached products, is the required-check evidence.


## Successor identification and optional ranked observations (2026-12-03)

Work continues on `codex/noncentered-model-laws`, isolated from the Palomar and
main-integration worktrees. Palomar alone owns the upcoming BranchProc root/import
migration; this checkpoint retains the existing module prefixes and mathematical
namespaces. No dissertation source/PDF or formal external submission is changed.

`RootIndexed.selectedPopulationTotalized_countingMeasure_succ_on_cell` now
identifies the **actual full-candidate successor** with the offspring batch
observation on each current population cell. The map `(parent,slot) ↦ parent++slot`
is injective and covers precisely the surviving child addresses. Its value is
the parent's actual position plus the increment, by the existing position
recursion. Value-preserving candidate bijections give identical first-N counting
measures even when address labels and batch labels resolve ties differently.
Only finite left sublevels of the offspring at each retained parent are assumed;
there is no full-capacity, nonempty-offspring or exponential-moment premise.
The slot-count condition is identified with finite point-measure mass on every
left half-line, including coincident displacements.

`selectedOffspringCountingMeasure_reindex` proves deterministic invariance under
finite parent bijections. The shared batch domain proof and parentwise updated
point-measure congruence now live with the deterministic observation, rather
than as parallel probability-law support. The existing `StepLaw` law proofs
reuse them. The actual field process has not been replaced by front-N-slot
truncation or by a repaired ranked process.

The batch observation now accepts **partial** real observations
`update : Parent → Mark → Option ℝ`; `none` suppresses a candidate. Total real
updates are the `some`-valued case, and all callers are migrated directly.
`Step.filterMap` is the native optional bind on every slot. The old total
`Step.map` retains its native Option.map definition; measurability and its
point-measure mapping theorem are derived from the general partial-map results.
This is useful for absent parents: an inactive parent suppresses its whole batch,
without inventing zero-location particles or modifying the physical offspring law.
No compatibility aliases or second branching-process recursion are added.

`valueAtRankBy?` records both real ordered values and missing ranks. Finite
position counting measures determine the complete optional ranked observation,
including population size and multiplicity. Its measurability uses only the
countable **actual range** of the finite candidate set, without requiring a
countable ambient label type. Joint measurability of a finite Dirac sum has
been moved to its general measure-theoretic owner for arbitrary measurable
location spaces, and the selection owner derives its measurability from it.

The remaining law assembly will retain absent ranks in a bounded optional
position vector. A fixed fresh batch can then be integrated over unused parent
coordinates, which the partial update ignores; no dummy particle or repaired
branch is required. The current checkpoint does not yet assert that this
conditional transition kernel or its finite-prefix induction has been assembled.
Neither the full raw/sorted trajectory law nor the original-model speed formula
is declared complete by these supporting results.

The requested second goal stage is a separate, subsequent source audit and
formalization of Mallein's N-BRW speed article, with independently preserved
literature proofs and a precise restart-method applicability analysis. It is
not claimed as covered by the current generic observation results.


### Validation of this checkpoint

The unchanged Lean sources passed serial required and advisory runs on
Lean `v4.36.0-rc2`, Mathlib `26573066084e6e2aa8526ea358bc43b66d96f970`,
with two jobs and two Lean threads. Commands were
`python3 scripts/check.py --scope full --output-dir .lake/noncentered-observation-required`
and, after it exited zero,
`python3 scripts/check.py --scope literature --output-dir .lake/noncentered-observation-literature`.

All six required steps exited zero: tooling (67 tests, 52.10 s wall,
40.33 s child CPU), production build (12,429 jobs, 553.96 s wall,
1,197.66 s child CPU), visualizer inventory (3.31 s wall, 3.21 s CPU),
193 required Lean regressions and their axiom inventories (391.79 s wall,
753.92 s CPU), import boundaries (7.44 s wall, 6.09 s CPU), and style
(1,989 production modules, 5.46 s wall, 4.85 s CPU).
Required total wall time was 1,014.84 s. The expanded offspring-transition
regression checks 27 explicitly reviewed declarations; the axiom allowlist
is unchanged. All 17 advisory literature entries passed; that independent
step took 136.77 s wall. Local reports and compiler outputs are under the
ignored `.lake/` directories above, not committed artifacts. No cache-hit
claim follows from the task count.


## Actual conditional transitions and full raw/sorted laws (2026-12-03)

The formerly open selected-process law connection is now proved. For an
initial finite family of size at most N, write Xₙ for its complete ordered
position vector in `Fin N → Option ℝ`; absent ranks remain `none`.
For a probability offspring law μ with μ-a.s. finite left sublevels, the actual
pre-sampled process satisfies, for every generation-n past event A and every
measurable B,

\[
 (P|_A)\circ X_{n+1}^{-1}(B)
   =\int_A K_\mu(X_n,B)\,dP.
\]

`Selected/Observation/Transition.lean` proves this first on fixed population
cells using the existing strong branching/fresh-batch law, then sums the
countable partition of finite population values. Invalid cells are empty;
valid cells have the required generation depth and cardinality. Totalized
selection respects capacity also outside its lawful domain. The complete
ordered observation is generation-measurable. No conditioning on a zero-mass
cell, regular conditional distribution, nonempty-offspring or moment hypothesis
is used.

`Law/Transition.lean` defines Kμ using the existing native `Kernel.ofStep`
and full-candidate selector, not a process recursion. For every finite active
population with cardinality at most N, `transitionKernel_eq_activeBatch`
identifies Kμ with the actual independent active-parent batch law. The proof
embeds active parents by spatial rank. Its image is exactly the ranks below
the current cardinality; extra coordinates have no observed offspring and
integrate out by Mathlib's independent-product projection. Parent embedding
invariance is the general result; the previous bijection theorem now derives
from it. The original count and optional-rank observations share a single
point-measure comparison and coordinate-measurability proof.

`Selected/Observation/PathLaw.lean` applies the already existing
`Kernel.eq_trajMeasure`; it does not reimplement finite-prefix induction.
It proves the law of **all generations jointly**, not just separate marginals:

\[
 \mathcal L_P((X_n)_{n\ge0})
   =\operatorname{trajMeasure}(\delta_{X_0},\operatorname{historyKernel}(K_\mu)).
\]

Initial root/address orders may resolve ties differently: equality of their
position counting measures identifies initial ranked values. `Law/Ordering.lean`
proves that a `StepLaw` raw law and sorted presentation have the same Kμ and
therefore the same complete actual ordered-position law. The ordering potential
need not equal physical position; only complete child-multiplicity preservation
and raw physical left local finiteness are used. The raw/sorted theorem itself
requires no root order beyond the existing node orders; an auxiliary root order
is derived inside its proof.

`selectedPopulationEndpointWithParameter_eq_rankZero` identifies the existing
endpoint with rank zero and its existing zero extinction fallback. Consequently
`endpointTrajectoryLaw_sorted` identifies the complete actual endpoint law for
every m≤N, including m=N=0. Finite, extinct, under-capacity and infinite-offspring
fixtures exercise the law interfaces. No altered endpoint, old-slot truncation,
batch repair, or assumed trajectory-law equality occurs in this chain.

This completes the mathematical probability-law gap identified at the original
`30304e74` audit. It does **not** yet finish the requested noncentered public
limit theorem. Next are the raw/affinely normalized weak-tail, spine-moment and
leftmost-first-moment transfers, elimination of the affine extinction indicator
under the actual nonempty law, and assembly of the existing centered L¹ endpoint
and speed limits with drift v* and factor 1/θ. A fixed scaled-time endpoint L¹
limit is distinct from an expected supremum over a time window; no path-uniform
asymptotic is claimed merely from equality of complete path laws. The subsequent
Mallein article/literature-proof stage remains separate and is not counted as
completed here. Palomar's prefix migration and frozen thesis/PDFs remain untouched.


### Validation of the full actual-law checkpoint

The unchanged Lean sources passed the serial commands
`python3 scripts/check.py --scope full --output-dir .lake/actual-position-law-required`
and then
`python3 scripts/check.py --scope literature --output-dir .lake/actual-position-law-literature`.
Lean was `v4.36.0-rc2`, Mathlib was
`26573066084e6e2aa8526ea358bc43b66d96f970`; jobs and Lean threads were both two.

All required exits were zero: 67 tooling tests (23.67 s wall, 20.94 s child CPU),
12,443 production build jobs (145.82 s wall, 306.93 s CPU), visualizer validation
(2.42 s wall, 2.34 s CPU), 193 Lean regressions with exact axiom inventories
(311.31 s wall, 618.75 s CPU), import boundaries (6.80 s wall, 5.13 s CPU),
and style on 1,996 production modules (4.87 s wall, 4.51 s CPU).
Required total wall time was 495.17 s. The expanded offspring-transition
regression reviews 63 named declarations under the unchanged axiom allowlist.
Its concrete cases include under-capacity unsorted reproduction, zero capacity,
all-empty reproduction and genuinely infinite offspring. Both complete position
and existing endpoint law interfaces are exercised.

All 17 advisory literature entries passed independently; the literature step
took 126.01 s wall. Reports and compiler logs remain under the ignored `.lake/`
directories named above. Counts do not establish cache hit rates. No thesis
source, PDF, dependency pin, mathematical namespace or BranchProc prefix is changed.


## Nonextinction and the ordinary affine endpoint law (2026-12-03)

`Selection/NSelection/Law/Nonempty.lean` now proves
`RootIndexed.selectedPopulationTotalized_ae_nonempty` for a probability raw law
with a.s. finite physical left sublevels and μ(nonemptySupport)=1. Positive
capacity and a nonempty finite initial root family suffice, even if the initial
family exceeds capacity. The probability-one event works **simultaneously for
every initial position vector** and all generations. The proof lifts the two
one-step support properties to the countable field and uses the existing
first-N nonempty-candidate theorem. It never prescribes child slot zero,
normalization, supercriticality or an integrability assumption.

The existing `Law/Affine.lean` general covariance retains the zero extinction
convention, so it remains valid without survival assumptions. Its public law
signature no longer asks callers for a measurable structure or countability
instance on finite-root tree nodes: these are internal, canonical proof data.
The new `selectedPopulationEndpointWithParameter_ae_affine` derives the exact
identity on the nonextinct actual process,

\[
 M_n^{aX+b,\,a x}=aM_n^{X,\,x}+nb,
\]

on one probability-one event, for all initial vectors, all a>0, all b, and all n.
`endpointTrajectoryLaw_affine_of_nonempty` gives the complete corresponding
pushforward trajectory law with no extinction indicator. Both derive from the
existing generic affine covariance. They add no branching-process recursion
or inverse-defined endpoint. A regression uses a law whose only present child
is in slot one, so slot zero is absent; it also exercises an initial family
larger than capacity. Existing extinction counterexamples remain in the same
regression, explaining why the indicator cannot be discarded without a
nonextinction premise.

This removes the affine-indicator obligation from the full actual-law
checkpoint above. The raw-to-normalized weak-tail/first-moment/spine hypotheses
and final noncentered L¹/speed assembly are still open. After validating and
saving this checkpoint, work on the old module paths will stop for Palomar's
single BranchProc migration window; no migration is performed in this branch.


### Validation and migration handoff

The unchanged Lean sources passed serial full required and independent
literature checks:
`python3 scripts/check.py --scope full --output-dir .lake/affine-nonempty-required`
and then
`python3 scripts/check.py --scope literature --output-dir .lake/affine-nonempty-literature`.
Lean `v4.36.0-rc2`, Mathlib `26573066084e6e2aa8526ea358bc43b66d96f970`,
two jobs and two Lean threads were unchanged.

All required steps exited zero: 67 tooling tests (23.72 s wall, 20.93 s child CPU),
12,445 production build jobs (6.09 s wall, 3.43 s CPU), visualizer validation
(2.01 s wall, 1.91 s CPU), 193 regressions with exact axiom audits
(212.69 s wall, 423.12 s CPU), import boundaries (5.68 s wall, 4.02 s CPU),
and style on 1,997 modules (3.93 s wall, 3.56 s CPU).
Required total wall time was 254.32 s. The affine regression now checks
11 reviewed declarations; the axiom allowlist is unchanged. All 17 independent
literature entries passed (74.93 s wall). Reports/logs stay ignored under the
named `.lake/` directories; no cache-hit assertion is inferred from job counts.

This is the requested clean migration checkpoint. Further writes to the old
module paths stop here, pending the coordinator's verified BranchProc baseline.
The noncentered raw-model L¹ and speed objective remains incomplete. Resume with
the weak-tail/spinal-moment/leftmost-first-moment transport and final limit
assembly, reusing the now-proved actual raw/sorted and affine path laws.
Do not reinterpret the mark potential β(X−v*) as an absolute-position map:
it is applied to each increment, yielding β(Mₙ−v* n), while root positions
are scaled by β. No derivative or neighborhood exponential-moment premise
has been added. The frozen dissertation/PDFs and main are untouched.


## BranchProc continuation: actual affine law and raw normalization (2026-12-03)

The Lean subtree was synchronized exactly to verified preflight
`41ef393d613335e8247b0b9981b4b5a243f573e2`, tree
`91a65314f5374375c43b5f2ecbdbf0095326c70a`, without changing thesis sources
or PDFs. Local dependency caches were checked against every pinned Git revision;
Mathlib remains `26573066084e6e2aa8526ea358bc43b66d96f970` and BrownianMotion
`baaa2468da869e15e1654cbe416e55a5dc9d08b5`. Former local Vendor checkouts were
preserved under ignored `.lake/pre-migration-vendor`, not deleted or republished.
The actual downstream `Law/Affine` module compiled under the new prefix.

### Completed mathematics and ownership

- `StepLaw.affine` preserves the raw offspring law, legal domain, complete
  ordering and multiplicities, changing only the scalar observation to `a φ+b`
  for `a≥0`. Its sorted scalar law is the original scalar law mapped by that
  affine step map, including absence. It is not a second stochastic process.
- `affine_hasLeftmostFirstMoment` uses
  `(a x+b)⁺≤a x⁺+|b|` on present slots, and zero on absent slots. A finite
  raw measure suffices; there is no extra negative-part or higher-moment input.
- The formerly private proof of almost-sure physical left local finiteness
  after sorting is now the independently reusable
  `StepLaw.sorted_ae_isLeftLocallyFinite` in `Step/Ordering/Support`; its old
  implementation was removed. The actual trajectory-law proof calls it.
- `RootIndexed.endpointTrajectoryLaw_affine_sorted` composes the existing full
  raw/sorted trajectory law with the full affine law. Its left side is the
  actual process under `L.sorted.map (Step.map (a·+b))`, with roots `a initial`;
  its right side is the law of `a M_n+n b` under `L.raw`. Nonempty roots,
  nonempty reproduction, positive slope and the initial capacity bound are
  explicit. The finite auxiliary batch order is chosen in the proof, not
  required from callers. No samplewise old-address tree relabeling is assumed.
- `totalPotentialWeight_affine` is valid even at infinite total weight and gives
  `W_(aφ+b)(θ)=exp(θb) W_φ(θa)`. Consequently, for
  `Φ=∫W_φ(-β)dμ∈(0,∞)`, `hasBoundaryNormalization_affine_logLaplace` proves
  normalization of `βφ+log Φ`. No sign of β is needed for this algebraic fact;
  positive β is needed separately for physical left-selection order.

### Exact remaining obligation

The original-model endpoint L¹ and speed theorems are still open. The new law
bridge and first-moment/normalization results must be instantiated with an
internally constructed real-coordinate ordering. The actual normalized tilted
intensity and its centered second moment/weak family tail must be identified
with the raw `Q_β` formulation; then transport the already proved centered
endpoint and speed conclusions, retaining the time-dependent drift and the
factor `1/β`. An affine identity alone is not the requested limit theorem.
The generalized result does not become novel merely by this change of variables.
Jaffuel (2012), §1 p. 990 supplies the affine mathematical route; the centered
Wang proof and Mallein weak-tail input retain their own provenance and human
versus AI formalization/review status. No registry submission was made.


This checkpoint's new Lean constructions, proof terms and interface design were
AI-assisted. Their elementary affine algebra is not presented as a new BRW
mathematical result. The centered restart/two-stage proof is attributed to
WANG Yiyang's human thesis route and guidance; the weaker-tail model inputs are
attributed to the cited Mallein work. Neither local compilation nor this record
asserts independent human review of every new proof or official Palomar acceptance.


### Verification of the BranchProc affine checkpoint

The focused affine regression compiled with 24 explicitly reviewed axiom
reports. Full checks (`python3 scripts/check.py --scope full --output-dir
.lake/noncentered-affine-final-required`) exited 0: 83 tooling tests, all
12,453 production build tasks, 193 required Lean regressions and exact axiom
audits, static component/page and visualizer checks, import boundaries and
style over 2,001 owned modules. Total wall time was 240.34s;
per-step wall/child-CPU timings are retained in the ignored report directory.
The subsequent serial literature scope (`.lake/noncentered-affine-final-literature`)
exited 0 with all 17 entries; its proof step took 85.57s
wall / 96.38s child CPU. The pinned toolchain is
`leanprover/lean4:v4.36.0-rc2`. No Lean source changed during those final checks.
One earlier full-check invocation was deliberately stopped before final public
entry imports were frozen; only the final successful invocations above are
acceptance evidence. Neither remote CI nor final noncentered limits are claimed
by these local verification results.


## Original-coordinate endpoint and speed assembly (2026-12-03)

### Exact raw assumptions and conclusions

The two original-model public entries accept a raw probability measure `μ` on
`Step ℕ ℝ`, nonempty reproduction and real `β>0`, `v`, `σ_Y>0`, with:

1. `Φ(β)=∫W_real(-β)dμ=exp(-βv)`. This is finite and positive, is equivalent
   to `v=-log Φ(β)/β`, and does **not** assert `Φ(β)=1`.
2. `Q_β=exp(βv) • tiltedPotentialLaw realPotential (-β) μ`, a probability
   measure derived from (1), with `Y=β(X-v)` centered and second moment
   `σ_Y²>0`. The new canonical normalization theorem identifies this `Q_β`;
   it is not an unrelated probability-law input. Positive real second moment
   excludes the nonintegrable/default-zero Bochner case; the probability law
   then also supplies integrability of the first moment. No derivatives or
   neighborhood exponential moments are used.
3. `x² Qhat_raw{log W_β+βX_I>x}→0` under the original unnormalized joint
   family/child tilt. Its finite positive normalization changes this limit by
   only a constant. The whole family and distinguished child remain dependent.
4. The positive part of the actual physical minimum of a raw offspring family
   is integrable, read by the canonical complete rank ordering. The null
   off-domain fallback is harmless. No raw negative-part, fourth, positive
   exponential leftmost moment, or cross-child weight moment is an input.

The rank ordering is constructed internally from the finite Laplace quantity.
The public actual-model entries do not ask for a `StepLaw`, ordered raw slots,
or an assumed raw/sorted process-law equivalence. Nonempty reproduction is
separate from centering; supercriticality is derived inside the existing
centered theorem and is not supplied to the new wrappers.

For `m_N=floor(N^a)`, zero initial positions, `0≤a≤1` and integer horizons
`H_N/log³N→t>0`, the original-law endpoint theorem gives
`(M_(H_N)-v H_N)/log N → (-a+π²σ_Y²t/2)/β` in `L¹`.
This is convergence along the stated endpoint/time sequences, not convergence
of a path supremum or a functional path-space norm.

For each positive capacity and every deterministic nonempty initial vector
of size at most capacity, the original-law speed theorem gives a common
almost-sure and `L¹` speed `v_N`, with
`(log N)²(v_N-v)→π²σ_Y²/(2β)`. The speed at zero capacity is irrelevant to
both quantified initial conditions and the large-capacity limit.

### Reused proof route and API boundaries

- Native measure scalar multiplication and pushforward identify the exact
  one-generation family and scalar laws under `aφ+b`, without normalization,
  finite-family or finite-measure assumptions. The normalized original
  intensity is a native scaled measure, not a parallel spinal definition.
- The relative family mark is `log W_β+βX_I`: its affine shift cancels on
  surviving finite-weight families. Almost-sure finite weight already gives this domain
  under the original joint tilt, without finite expected weight, using its existing family
  marginal and native absolute continuity. General measure-owner lemmas
  transfer quadratic tails under a.e. equality and finite positive scaling;
  no extra family-log moment is inserted.
- The endpoint proof first uses native `IdentDistrib` for complete actual
  endpoint paths, then restricts from countably many roots to the finite
  initial population and reads the specified endpoint. The speed proof uses
  the complete path law to transfer the **a.s.** convergence event; equality
  of separate endpoint laws would not suffice for that step. Native
  `IdentDistrib.eLpNorm_eq` and constant-scalar seminorm identities transfer
  both `L¹` conclusions. No same-old-address tree permutation is assumed.
- Both public entries call the existing centered main theorems. Their short
  canonical-ordering/normalization setup uses the same constructors and law
  identities. There is no second proof of centered restart or branching tails.

### Provenance and unclaimed extensions

The affine route is Jaffuel (2012), §1 p. 990; the centered finite-variance
restart/two-stage mathematics retains WANG Yiyang's unpublished thesis route
and human guidance, and the weak reproductive condition retains Mallein's
arXiv:1503.03762v2 (1.9) provenance. This checkpoint's Lean proof assembly and
interface generalization are AI-assisted; source mathematical authorship,
formalization authorship and independent review remain distinct. This is not
an assertion of novelty of affine normalization or the original centered
result. Aïdékon–Hu arXiv:2512.23266 is a separate original special-case source;
it is not evidence for the full general stable extension.

A variational identity `v=-inf_(s>0) ψ(s)/s`, differentiability corollaries,
random heavy-tailed initial clouds, uniform path `L¹` convergence and the full
Mallein stable-spine speed theorem are **not** claimed here. The read-only
Palomar audit `5b0946ea5` was consulted without importing external proofs or
modifying its independent worktree. It flags the v2 (1.6)–(1.7) normalizer
assertion for exact collation with the journal edition. No norming correction
has been silently imposed. Completing the full Mallein article, independent
source-faithful tests and a rigorous stable-regime restart audit remains a
required next milestone; no external registration was submitted.


The publication collation was retried through the official MathNet tvp5117
record and the English DOI 10.1137/S0040585X97T988611. The MathNet record
identifies the 2017 original edition, pp. 365–392, and the 2018 English edition,
pp. 295–318. An initial web response advertised a PDF, but subsequent retrieval
and page inspection failed; a direct fetch ended in an SSL EOF. Thus no
published formula was actually verified. The arXiv v2 HTML independently retains
`Y` in (1.6) and the `X` attraction assertion in (1.7). These observations do
not authorize substituting an `X`-based normalizer without source collation.
The current finite-variance raw theorems use the directly specified
`σ_Y²` of `β(X-v)` and do not depend on that unresolved stable norming assertion.


### Final acceptance of this assembly

Focused `BranchingProcessTest.Branching.NoncenteredEndpointSpeed` compiled,
including ten named production axiom reports, arbitrary raw laws and original
critical-tilt hypotheses, negative affine slope for the law-only identity,
empty laws for the reproductive-tail equivalence, an absent slot zero with a
present slot one, and the tail equivalence with only almost-sure finite weight.
The last condition was weakened after an earlier successful full run; the
final source uses no finite expected family-weight premise in that general lemma.

Final required command: `python3 scripts/check.py --scope full --output-dir
.lake/noncentered-endpoint-speed-final-required`, exit 0, total wall
231.17s. All 83 tooling tests, static components/pages,
12,461 build tasks, visualizers, 194 Lean regressions with exact axiom audits,
import boundaries and style over 2,005 modules passed. Final serial literature
command: `python3 scripts/check.py --scope literature --output-dir
.lake/noncentered-endpoint-speed-final-literature`, exit 0, all 17 entries;
proof-step wall 72.40s / child CPU
88.47s. Per-step timings and compiler output
are retained in those ignored report directories. No Lean source changed during
the final required/literature runs; subsequent changes were acceptance/status
prose only. Pinned Lean/Mathlib/BrownianMotion revisions are unchanged.
The original-model finite-variance main entries are locally verified; neither
remote CI success, complete Mallein coverage nor official registration is implied.
