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
These seven direct SecondMoment files are peer interfaces for history counts,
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
