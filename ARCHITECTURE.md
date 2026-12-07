# Mathematical ownership

`BranchProc/` is the sole production root. Deterministic algebra, analysis,
combinatorics, order, topology and linear algebra precede measurable structures
and probability laws. Generic kernels and stopping-time tools precede branching
models; generic branching precedes BRW specializations and selection limits.
Names and hypotheses are unchanged by this repository split.

Keep reusable model theorems here even when first proved in a particular paper.
A source-specific reassembly or preserved historical proof belongs in Research,
which requires an exact Core Git SHA. Core must not import Research, Web or Sim.
The normative module/Lemmas rules remain in CONTRIBUTING and
`docs/development/MODULE_CONVENTIONS.md`.

Original-coordinate N-selection limits are derived from the centered core using
positive affine covariance of the actual raw-law position trajectory. They do
not require the original log-Laplace value to be zero, a supplied sorting map,
or a neighborhood exponential moment. Exact assumptions remain in the public
endpoint and speed signatures; source correspondence is audited in Research.

## Stable attraction and marked return blocks

Raw scalar attraction, intrinsic strict stability, variable normalized blocks,
rare-noise retention and marked endpoint-return bounds remain reusable Core API.
They share the generic path-limit and kernel-return proofs. Source-specific
Mallein reassemblies and historical proof comparisons belong to Research, which
imports these entries rather than maintaining parallel mathematical cores.
The accepted source checkpoint is 497cf64de4239d2ddaf485d01b95cab12ea90ab4.

`Marked/StableLower.lean` owns the horizontal marked full-horizon lower rate.
It derives the sharp width coefficient from the existing clock-block theorem,
using fixed block parameters, margin limits and uniqueness of path laws and
escape constants. It exports no new probability model or parallel inverse.

`StableRangeUpper.lean` owns the translation-invariant arbitrary-block
range upper estimate at the original source clock.
`HorizontalTube/StableUpper.lean` derives its closed-corridor comparison from it; closed intervals
are controlled uniformly over initial positions without mark conditions.
`Marked/StableRate.lean` identifies the canonical marginal path law and
combines this upper bound with `StableLower`, proving positivity before
the logarithmic limit. It introduces neither a second path law nor a
parallel independent-block/Portmanteau proof.

`Kernel/Killed/Moving.lean` realizes time-dependent allowed sets by adjoining
only the deterministic time coordinate to the existing killed additive step.
It works in arbitrary measurable additive commutative monoids, requiring only
measurable time sections, and identifies the actual partial-sum endpoint event.
`Marked/Moving/Basic.lean` reads the original joint displacement/mark law,
restricts every mark by the same threshold, and identifies every kernel power
with the actual IID event (including the final observation). Its local cell
comparison is set inclusion, not an assumed Markov property.
`Marked/Moving/Partition.lean` concatenates these actual transitions through
measurable position cores, with unequal or zero cell lengths permitted. The
finite product derives from `Kernel/Composition/Bounds.lean`; there is no
parallel time-inhomogeneous iterator or path law. This proves the finite
moving-event product, not yet its continuous-boundary energy limit.
The added Moving subdirectory groups the distinct moving-corridor family;
the remaining direct Marked files are peer horizontal/functional interfaces,
with existing support in the single Lemmas directory. The Killed subject
has four direct modules and keeps its additive, rather than generic-kernel,
ownership.

## Continuous marked corridors

Marked/Moving/StableRate is the principal full-grid logarithmic entry.
ContinuousLower follows the finite actual-event product and derives its local
probability bounds from StableEndpointLower. Its deterministic cell/core
geometry is owned by Topology/ContinuousMap/Corridor/Partition; integer cuts,
exact totals and limiting durations by Asymptotics/Scale/Block/Partition/Floor.
The finite sum uses native interval integration through Integral/Interval/UniformGrid;
constant-width energy perturbations reuse the existing continuous-boundary energy
owner. None of these independently reusable facts is hidden in Lemmas.

The unmarked upper comparison uses the shared variable-horizon range products. The existing
raw-source normalization now retains its proved clock, and the finite-corridor
construction retains the scaled stable-law witness instead of discarding it.
A fixed-constant corollary identifies any given original escape witness by
spatial scaling, path-law uniqueness and uniqueness of limits. This is shared
by the continuous unmarked rate and marked squeeze, avoiding an unjustified
identification of two existential constants or a second probability proof.
Horizontal arbitrary-horizon windows remain foundational and also cover horizons
not treated by the curved n-step entry; the latter derives from them, not conversely.

## Uniform starting positions and first crossing

`RandomWalk/Path/Window/ContinuousBoundary` owns the unmarked full-grid event;
the marked event reuses it. `FromIncrementLaw/Path/Uniform` uses the finite
initial cover and widened continuous corridors for an upper bound over every
initial position. Its supremum rate uses the shared ordinary one-start lower
entry, obtained from zero marks, without another probability proof. The former
marked one-start upper proof now delegates to this more general upper bound.

`Spine/Path/Crossing` owns the actual ancestral first-crossing inclusion and
finite first-moment bound. Generic child-pair and continuation estimates have
moved from `Tube/MRCA` to `Path/SecondMoment/{ChildPairs,ChildContinuation}`;
the latter's reusable results no longer sit in Lemmas. Its private calculations
remain private. `Path/SecondMoment/FamilySelection` owns the existing general
selection comparison, reused by the affine estimates without duplicate proofs.
`Path/SecondMoment/Marked` applies the same spinal MRCA theorem to the existing
state-tree marked count, for arbitrary countable child indices and fixed-slot
measurable family marks. Its list/tuple conversion is private support; it does
not construct a second count, tree law or spinal decomposition.
These SecondMoment files are peer interfaces for history counts,
subtree laws, MRCA expansion, child continuations and selection. The relative
exponential-weight identity belongs to deterministic Step/Measure. Its sibling
budget corollary is for the original reproductive law, with no assumed second
moment or selected-law normalization.

## Variable-horizon upper comparisons

`SmallDeviation/StablePartitionUpper.lean` combines disjoint range blocks for
finite closed cells of arbitrary lengths, with no limiting ratio assumption.
`Mogulskii/Stable/Discrete/FromIncrementLaw/Path/VariableUpper.lean` uses these
products and native uniform-grid energy sums for continuous limiting boundaries
and arbitrary outer-approximating boundary functions. It keeps actual endpoints
and the constant spatial scale at the selected horizon, rather than reading
`scale (horizon n)`. The old fixed-grid uniform upper is a special case; its
finite-initial-cover proof is retained independently in Research's UniformStart.
The generic finite-grid event accepts arbitrary deterministic boundary functions.
Continuity is required only for the limiting energy comparison, not finite-grid
measurability. Endpoint rounding is owned by FloorPartition; the uniform outer
cell geometry belongs to ContinuousMap/Corridor/Partition. These reusable
mathematical statements do not belong under Lemmas.

## Critical-scale polynomial prefactors

`Stable/Attraction/Norming/Asymptotics/Critical.lean` owns the polynomial
comparison and logarithmic prefactor consequences of an eventual positive
lower scale-time balance. They need only local finiteness and a divergent
spatial scale, with no attraction, regular variation or global moment.
The pure identity `κ(u)=u²/Vν(u)` has moved from the asymptotic inverse
proof to `Norming/Basic.lean` under the same single declaration name;
no alias or duplicate proof remains. The Critical entry uses only that
basic identity, truncated-second-moment monotonicity and native logarithmic
small-o. The namespace `ProbabilityTheory.StableScaleTime` groups the two
new consequences by their mathematical object. Research uses these for
the growing first-crossing prefactor in Mallein v2 Lemma 3.3.

## Stable linear-barrier survival

`Spine/Barrier/StableUpper.lean` is the single production upper-survival
entry for ordinary BRW under the critical space/time balance. Its shrinking
profile, critical-slope algebra, mesh instantiation and finite crossing sum
are private support of that model theorem. They do not add offspring moments
or build a parallel probabilistic tree. The first-crossing probability bound
is reused from Spine/Path/Crossing; the n prefactor uses the new general
lower-balance logarithmic consequence. The API is exponential, preserving
zero-probability events and avoiding misuse of Real.log(0).

`FromIncrementLaw/Path/Prefix.lean` instead owns an independently reusable
random-walk result for original-time prefixes H_n/n→τ>0. Separation is needed
only on that prefix, and the spatial scale stays a_n. Its single production
proof applies VariableUpper after compact uniform continuity. It is not
hidden under the BRW theorem's support. Research BarrierPrefix preserves
the independent source-time reassembly; BarrierSurvival reassembles the
actual BRW upper using its own first-crossing, energy and finite-sum route,
without calling the complete production survival theorem.

The primitive implicit positive root is specified by
`θ=K w^(−α)−w/(α+1)`, K=−d C 2^α for the actual clock and reference
escape law. Neither a second inverse-function probability model nor an
unproved equality with the printed limiting-law normalization is introduced.

## Marked counts and normal subtree laws

`BranchingProcess/State/Observation/MarkedPaths.lean` observes ancestral states
and arbitrary fixed-slot measurable family marks on the existing state tree.
Its raw-field count identity and complete distributional transport use the
canonical tree kernel, with no finite-family or moment premise. Generation
coordinate measurability is shared with the existing history observations.

`BranchingRandomWalk/Spine/Tilted/RelativeWeight.lean` owns the relative
reproductive score independently of quadratic-tail assumptions; existing tail
and affine callers reuse these declarations, without aliases.
`Spine/Additive/MarkedPaths.lean` transfers the actual relative-mark count to
the additive state kernel under almost surely finite exponential family weight.
Normalization implies this premise but is not required by the bridge itself.
The canonical optional-line normal-subtree theorem remains the sole conditional
law interface. The subsequent countable-index marked MRCA and entrance estimates reuse this
bridge; `Spine/Barrier/StableLower.lean` assembles the actual survival lower bound.

## Full spinal events and actual count partitions

`State.measurable_ancestralObservations` reads the endpoint's inherited state
and all strict ancestors' complete families from its birth information.
`LocalBias/Tree/Immigration/Observation.lean` uses the existing optional-line
censoring theorem to place arbitrary full spinal ancestral events in the
normal-immigration-line information. No new stopped-information interface,
local admissibility or reproductive moment is needed for this observation.

`Combinatorics/UlamHarris/Line/Sum.lean` owns nonnegative node-sum reindexing
at a line, with an explicit unexited term for nonexhaustive cuts. Existing
finite-depth mass support now reuses its covering case rather than maintaining
a second append-map proof. `Spine/Tree/Observation/Immigration.lean` derives
the actual present-generation payoff split into the spinal endpoint and
first-normal descendant sums, under the exact distinguished-ray identification.
The residual calculation uses endpoint presence; no extra prefix-presence or
finite-family premise is imposed.

`Spine/Additive/MarkedPaths.lean` identifies state-only payoffs with the existing
raw BRW path count and removes dominated family restrictions before averaging.
This mean comparison needs neither boundary normalization nor a.e. finite family
weight. Research independently reconstructs the original cutoff-removal route
and instantiates the conditional count law with its concrete full-spine event.
The finite-generation spine-density/MRCA aggregate, marked entrance with floor
rounding and terminal window, and the full Mallein v2 Lemma 3.4 lower bound
remain separate open obligations.


The same `Spine/Tilted/RelativeWeight.lean` observation owner distinguishes the
siblings-only relative sum S from the all-family log score B: on present
finite-weight families, 1+S=exp B. The exact original cutoff is
S≤exp R iff B≤log(1+exp R), with native extended log S=−∞ for no siblings.
The fixed-slot observation and sibling budget do not require normalization;
a.e. identities transfer through the existing joint biased family/child law.
`Spine/Path/SecondMoment/ChildContinuation.lean` derives the relative-log
specialization from the exact sibling budget and integrates actual child means
on a measurable event, retaining its probability and selected-child lower
position. Neither independence of that event nor a finite cross moment is
assumed. This is a one-family contribution bound, not the still-open complete
finite-generation MRCA aggregate or entrance lower bound.


## Actual finite-generation spinal MRCA second moments

`Combinatorics/UlamHarris/Line/RayBoundary.lean` now groups any nonnegative
payoff supported at generation n into its ray endpoint and the finite sum
k=0,...,n−1 of sibling descendant sums. It derives this from the existing
line partition and list/finite-tuple equivalence; it defines no new count,
line or branching process and needs neither countability nor finite families.

`Spine/LocalBias/SecondMoment.lean` applies the existing fixed-generation
many-to-one theorem to g(u,T)C(T), C=Σ_u g(u,T). For measurable 0≤g≤1
supported at generation n and the explicit a.e. per-path density budget
1≤D R_u on g>0, it proves the actual second-moment upper bound
E C²≤D(E_hat A+Σ_(k<n)E_hat[A Σ_siblings Λ(u)]), with A=g(w_n,T) and
Λ(u)=Σ_v g(uv,T) on the same tree. Infinite moments are allowed. This is
not a supplied bound on Λ and assumes no subtree independence for A.
The direct LocalBias entry is a principal peer of its existing many-to-one
and density entries; no new one-theorem directory or parallel count interface
is added. The proof reuses the single generic line-partition route.

`Spine/Path/SecondMoment/Spinal.lean` specializes to the existing additive
raw-law state-tree realization. Counted endpoints≤U yield D=exp U directly
from the endpoint/root ratio telescope and full raw-field tree law. This
specialization needs only a raw offspring probability law and exponential
normalization, without reproductive moments, finite offspring, centering,
variance or tail conditions. Single-module density-budget support stays private.
The second-moment directory has eight direct public peer modules after this
addition, including both unmarked pair decomposition and marked spinal bounds.
Research independently reconstructs the spinal integration and identifies
its address summands with the existing markedPathCount, retaining whole-family
observations. Its probability ratio uses native nonnegative Cauchy–Schwarz.
The numerical ordinary-subtree/tube evaluation and marked entrance required
for the full Mallein Lemma 3.4 are not certified by this integral bound alone.

## Spinal second-moment interfaces

`Spine/Path/SecondMoment/Immigration.lean` owns the numerical sum of
first-normal-root exponential weights under exact sibling cutoffs. The actual
canonical biased law supplies finite family weight and ancestor support; no
additional family-moment premise is introduced. Its private finite-family and
root-sum calculations are not exported as another family/count interface.

The directory's nine direct modules were reviewed at this addition. They
remain genuine peers: general expansion and prefix counts, subtree laws,
child/family continuation bounds, actual spinal second moments and numerical
immigration-root weights. The new entry belongs with the latter two rather
than a new one-theorem directory or the generic state-support owner.
Source-specific proof preservation and incomplete source-rate assembly stay
in Research.

## Stopped IID tails and regenerative marks

`Probability/Sequence/IID/StoppingTime.lean` owns deletion of a finite stopping
prefix under the canonical IID law. It uses native `IsStoppingTime.measurableSpace`:
the entire future sequence has its original law and is independent of every
stopped mark. Natural-valued times need no deterministic bound, topology or
moment. `Blocks/StoppingTime` now derives its finite-cell factorization from
this complete-tail result instead of maintaining a second coordinate proof.
`Blocks/Consecutive` first proves finite-prefix/complete-tail independence;
its existing consecutive finite-block result is an observation of that tail.

`Probability/Independence/Iterate.lean` owns the separate deterministic-map
criterion: a measure-preserving map theta and a measurable mark independent
of theta give mutually independent marks mark(theta^k), all with the original
mark law. Native finite-family independence, finite coordinate restrictions,
measure pushforwards and measure-preserving iterates supply its proof. No
independence of overlapping complete shifted states is claimed. Combining
these two interfaces gives the full stopped-cycle mark IID theorem; actual
BRW stopping and stopped-mark measurability remain model obligations in Research.

Verification of the stopped-tail/iterate checkpoint: the pinned rc2 dependency
closure is unchanged. `.lake/mallein-stopped-tail-final/report.json` records
all full checks exiting zero: 12,583-job build, all 204 fresh required Lean
modules with reviewed axiom reports, tooling, import boundaries and Mathlib
style. Existing finite-block regression examples and their three reviewed
axiom declarations are retained alongside the ten new audits. The full build
and regression wall times were 145.85 s and 219.59 s respectively. The source
BRW cycle application is independently validated in Research; this Core
checkpoint alone is not a completed lower-speed theorem.

## Actual rank coverage and restart moment envelopes

`Selection/PopulationBatch` now exposes the full rank-enumeration image theorem.
It is the existing proof recovered from the private RunBridge helper; the
three former helper uses call this single owner, with no compatibility alias.
Research uses this coverage together with the exact ranked-batch law to identify
true cycle failure with the original all-time selected-population event.

`Selection/InfiniteOffspring/Envelope` owns measurable and moment facts for the
existing `infiniteOffspringBatchSlotZeroNorm`. Its measurable and first-moment
proofs moved from Kingman/Lemmas/ArrayBounds; existing Kingman clients import
the mathematical owner. The run's envelope definition is unchanged. The square
bound E[D_N^2]<=N E[Xi_0^2] and the horizon bound E[(sum_{t<H}D_N,t)^2]
<=H^2*N E[Xi_0^2] use native finite-sum Cauchy–Schwarz and the existing coordinate
marginal laws, with no cross moments or centering. The InfiniteOffspring transition/run/array/envelope interfaces remain peer
mathematical modules rather than one theorem per directory. No source-specific restart is moved into Core.

The declaration-by-declaration IID audit is
`docs/architecture/IID_UPSTREAM_REUSE_AUDIT.md`. It distinguishes notation-only
infinitePi wrappers from genuine tail/regeneration results, compares actual
pinned and 4.36.0 sources, records use sites and deferred thin conveniences,
and removes the exact HasLaw duplicate in favor of the weaker native joint
AEMeasurable interface. The coordinatewise pushforward proof now directly uses
native infinitePi_map_pi; it no longer reconstructs the same product law.


## Marked stable survival below a line

`Spine/Barrier/StableLower` derives the actual original-tree survival lower rate
from the weighted reproductive tail and scalar stable attraction, with the
original increment clock and arbitrary countable child alphabets. The first and
second moments are computed, not supplied as hypotheses. `State/Observation/MarkedPaths`
owns the single address-payoff expansion; `Path/SecondMoment/Marked` and its
marked-corridor modules reuse the general local-bias MRCA and immigration laws.
Pure entrance products live in `RandomWalk/SmallDeviation/Marked/Moving/Entrance`;
unmarked uniform suffix upper bounds in `SmallDeviation/AffineStable`. Stable
marked suffix lower bounds retain the joint law and global cutoff. These are
mathematical interfaces; source statements and clock calibration belong to Research.

The actual selection restart lives in `Selection/NSelection/Restart/`:
`Batch` owns deterministic reset states and comparisons, `StoppedBatch` owns
the strict crossing, clipped periods and joint IID mark law, and `FirstMoment`
owns displacement integrability and the event-tail budget. `Speed` derives
the actual coordinate-speed bound by the mean displacement/duration ratio. These use the
existing selection run, repair and native stopped-tail independence.
`IsGoodInfiniteOffspringBatch` is the single batch domain; no synonymous
repairability predicate is retained. Environment support requires only almost
sure finite family weight and nonempty offspring, with normalization derived
callers passing the corresponding consequence explicitly.

`Restart/BoundedOffspringCost` owns the omitted-parent cost and its expectation:
canonical batch independence factors each positive displacement against the
count from the other parents; Mathlib Hoeffding supplies its exponential rate.
`Restart/FailureCost` applies it to the same actual clipped cycle, without an
independent failure-event premise. Its original-law entry derives the bounded
subfamily using the existing binary-growth cutoff, and the binary-law owner
identifies its real mean; the old private mean-transport proof is removed.
The generic threshold-value implication
belongs to `NSelection/Mechanism/Infinite/ThresholdCount` and also replaces
the former special-case upper comparison in the existing transition norm proof.

## Stable selected speeds and the original increment clock

`Selection/NSelection/Stable/Speed.lean` is the principal two-sided public entry.
`LowerSpeed` combines the actual endpoint bound with its first-moment mean;
`UpperSpeed` uses the same clipped restart and the exponential bounded-subfamily
failure cost. It requires only the leftmost positive first moment, not the
source extremal-child square moment. The public StepLaw accepts arbitrary
countable original child slots; its ranked realization uses natural slots.
`Lemmas/` holds only the logarithmic-capacity specialization, deadline budget,
absorbed-window witnesses, failure-law transfer and deterministic remainder.
These helpers reuse the existing causal window construction, ranked-row law,
ordinary subtree law and stopped cycle; they define no alternative model law.

`Spine/Barrier/StableBounds` and `StableClock` combine the existing lower and
upper estimates using common clock/escape constants, for arbitrary countable
child slots. `Population/Processes/StepSelection/Growth` observes the actual
selected population, reusing the existing normalized bounded-offspring limit;
its public result does not expose binary encoding. `Step/Ordering/Spine` owns
preservation of the full relative-weight tail integral. `StableScaleTime`
owns the general quadratic upper bound for a divergent truncated-moment clock.
The published/source proof route remains independent in Research. Printed-clock
calibration is not silently assumed by the original-increment-clock entry.

Stable-law normalization has a separate owner in
`Stable/Domain/SelfAttraction`: exact normalized-sum laws feed the existing
Gaussian characterization. `Stable/Attraction/Norming/Asymptotics/Comparison`
constructs a diverging unit-clock norming sequence using the existing discrete
threshold inverse, proves its asymptotic uniqueness, and compares clocks via
common norming constants. It does not identify all-positive exact-root infima
with the tail inverse or infer original-increment attraction from the limiting
law's own norming.

`Moments/Truncated/SmallCutoff` proves local continuity, exact positivity and
V(r)/r² → 0 without a global second moment or atomlessness for the last limit.
`Stable/Attraction/Norming/SmallCutoff`, the general positive-fiber inverse
lemma and `Stable/Gaussian/Norming` prove the literal Gaussian small-root
obstruction. `Rescaling/UnitClock` uses existing normalization change and tail
inversion for all stable indices, preserving the zero-threshold distribution
value while scaling the reference law. The arbitrary-centering α < 2 result
remains available and now reuses general eventual-normalization transport.

`EscapeRate/PathLaw/Transfer` constructs the existing iid concatenation when
turning a range rate into a centered rate. `EscapeRate/LongTime` then gives
physical-time open and closed corridor rates from that same unit path law;
width squeeze handles closed boundaries without assuming their probability zero.
