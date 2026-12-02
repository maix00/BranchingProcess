# Physical-law speed and the centered boundary core

Audit: 2026-12-03, baseline `30304e74a81c45d244c441af2ce6c2d6688b9961`;
Mathlib `26573066084e6e2aa8526ea358bc43b66d96f970`.
**Status: the reusable lower-finite ranked construction is now proved; the old
ordering-law interface still awaits migration before affine speed transport.**
The centered weak-moment speed declaration is proved conditionally on `StepLaw`,
but its current global ordering data cannot exist for identity or positive
affine potentials on all countable real configurations. The physical-law speed
statement below is not yet a nonvacuous public Lean result. The initial audit added a
required counterexample regression; the follow-up adds the measurable ranked
constructor and its proofs, not a speed proof.

## First blocker: global sorting is impossible on the declared domain

`MeasurableStepOrdering` in `Step/Ordering/Realization.lean` requires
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
| `finite_realized_children_potential_below`, `Combinatorics/BranchingWalk/Step/Measure/ExponentialWeight.lean` | Finite Wφ implies finitely many present slots with φ(Xᵢ)≤b, for every b. For physical X≤a take b=θ(a−v*). |
| `isLowerFiniteBy_of_level_finite`, `Combinatorics/Selection/NSelection/Mechanism/Infinite/Basic.lean` | Converts these finite levels into finite predecessor sets for the value/old-slot lexicographic key; the original natural slot breaks ties without merging equal marks. |
| `measurableSet_lowerFiniteDomain`, `MeasureTheory/Selection/NSelection/Admissible.lean` | Supplies the measurable domain D of lower-finite candidate keys from measurable presence and pairwise key comparisons. |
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
fibres in `MeasureTheory/Selection/NSelection/AtRank.lean`, and measurable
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
`ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_logSq_limit`
in `Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Limit/Speed.lean`.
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
  `Combinatorics/BranchingWalk/Basic/Position/DisplacementMap.lean` requires an
  additive homomorphism and cannot be applied to this affine increment map.
- `Step.map` and `StepPresentation.map_indexedLaw` already implement mark maps
  and their one-step law pushforwards. Reuse them. `StepLaw` stores raw law,
  potential and a measurable ordering; there is no checked complete affine
  selected-process/law transport entry among the inspected owners.
- `IsFirstNBy.image` in `Combinatorics/Selection/NSelection/Mechanism/Infinite/Basic.lean`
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

- `Combinatorics/Selection/NSelection/Enumeration.lean` defines `enumerateBy`
  by native finite totalized first-(n+1) selection followed by optional rank
  lookup. Its exact some-fibre counts complete-set strict predecessors. Finite
  prefixes agree with the original first-N selector. Coverage is unique for
  each **old label**, keys strictly increase along present ranks, there are no
  gaps, finite candidates end at their cardinality, and infinite valid sets
  have every rank. `enumerateBy_tsum` reindexes arbitrary topological additive
  commutative monoid sums over original candidate labels; no summability premise
  is needed for this bijective reindexing.
- `MeasureTheory/Selection/NSelection/Enumeration.lean` proves optional-label
  measurability from the existing measurable finite prefixes and rank fibres.
  Labels are countable, with measurable singletons; ordered values need only
  measurable pairwise key comparisons. No samplewise choice of an infinite
  enumeration is used. Classical finite choices in native selectors have
  unique mathematical specifications and proved measurability.
- `Combinatorics/BranchingWalk/Step/Ordering/Ranked.lean` defines `Step.ranked`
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
