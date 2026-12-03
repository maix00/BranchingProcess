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

`HorizontalTube/StableUpper.lean` reuses the existing arbitrary-block
Mogul'skii upper estimate at the original source clock; closed intervals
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
