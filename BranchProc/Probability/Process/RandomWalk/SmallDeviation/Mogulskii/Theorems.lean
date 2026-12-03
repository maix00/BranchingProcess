/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Gaussian.FiniteVariance
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Rate.Energy
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.Domain
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.FiniteVariance
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Domain
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.PathClass.Rate
public import BranchProc.Probability.Process.Stable.SmallDeviation.PathClass.StepCorridor.Rate

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.PathClass.Rate

namespace BranchProc

/-!
# Main theorem entry points for Mogul'skii small deviations

This is the Lean import entry point for the main results in A. A. Mogul'skii,
“Small deviations in the sample function space,” *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755–765; English translation, “Small Deviations in
a Space of Trajectories,” *Theory of Probability and Its Applications* 19(4)
(1975), 726–736, DOI 10.1137/1119081. The theorem numbers below refer to the
1974 Russian original.

## Public declarations

**Formalization status.** This is the Lean import entry for A. A. Mogul'skii's
four theorems. The entries below identify each source formula, declaration
and explicit hypotheses. Theorem 4 now includes the actual-source finite
partition, finite-union and general relative-M inner/outer rates. The
original right-continuous model is regularized without extra moments; the
terminal-left source convention is identified almost surely, including
nonmeasurable targets through their inner/outer probabilities.

* **Theorem 1, equation (15):** the discrete random-walk small-deviation rate
  in the stable domain of attraction. For $0<\alpha\le2$,
  $0<F_\alpha(0)<1$, $x_n\to\infty$, $x_n/B(n)\to0$, and $G\in\mathfrak M$,
  its source formula is
  $\log\mathbb P(s_n(\cdot)\in G)\sim C H_\alpha(G)n x_n^{-\alpha}L^*(x_n)$.
  Here $C<0$ depends only on the stable law $F_\alpha$.
  The Lean path-class APIs state this under their explicit relative
  approximation and measurability hypotheses. The stable-index range `0 < α < 2` is
  exposed from raw increment-law assumptions by
  `Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Domain`;
  the normal-domain index-two branch is in
  `Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.Domain`.
  The path-class theorem and its explicit approximation and measurability
  hypotheses are stated by
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_discreteStepCorridorRates`, with raw-source wrappers in
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_source_relative_pathClass_rates_of_rawSource`.
  The declaration-level interface is also available in
  `Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.PathClass.Rate`.
* **Theorem 2, equation (16):** the corresponding rate for a strictly stable
  process. For $0<F_\alpha(0)<1$ and $G\in\mathfrak M$, its source formula
  (with the same negative $C$ as Theorem 1) is
  $\log\mathbb P(\varepsilon^{-1}\xi(\cdot)\in G)\sim
  C H_\alpha(G)\varepsilon^{-\alpha}$ as $\varepsilon\downarrow0$.
  Its `M₂`, `M₃`, and approximation-class declarations are
  `BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.stepCorridor_rate`,
  `BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.finiteCorridorUnion_rate`, and
  `BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.approximableSet_measurableRate`,
  in `Probability.Process.Stable.SmallDeviation.PathClass.StepCorridor.Rate`.
* **Theorem 3, Section 4:** in the original statement, the increments have
  mean $0$ and variance $1$, and $x_n\to\infty$ with $x_n/\sqrt n\to0$;
  for $G\in\mathfrak M$, the source path-class formula is
  $\log\mathbb P(s_n\in G)\sim-\frac{\pi^2}{2}H_2(G)n x_n^{-2}$.
  The Lean finite-variance declaration extends this by normalization to
  centered increments with variance $\sigma^2>0$, giving coefficient
  $-\frac{\pi^2}{2}\sigma^2 H_2(G)$. Its declaration is
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.tendsto_scaledLog_sourceProbability_of_finiteVariance`
  in `Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Gaussian.FiniteVariance`.
  The unit-variance normal-domain specialization is
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.centeredUnitVariance_sourceRelativePathClassRate`
  in `Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.FiniteVariance`;
  the continuous-boundary specialization is imported from its semantic module.
* **Theorem 4, Section 5:** for a homogeneous process with stationary
  independent increments and right-continuous paths, whose one-time law is in
  the strictly stable domain of attraction with $0 < \alpha\le2$ and
  $0<F_\alpha(0)<1$, subject to the source centering conditions
  $\mathbb E[\xi(t)]=0$ whenever the expectation exists and, for $\alpha=1$,
  $n\int_{\mathbb R}\sin(z/B(n))\,\operatorname{Law}(\xi(1))(dz)\to0$ (p. 755),
  with $B^*(B(n))/n\to1$ and $B^*(u)=u^\alpha/L^*(u)$, the rescaled path
  $t\mapsto\xi(nt)/x(n)$ has the rate for $G\in\mathfrak M$
  $\log\mathbb P(\xi(n\cdot)/x(n)\in G)\sim
  C H_\alpha(G)n x(n)^{-\alpha}L^*(x(n))$
  with the same $C<0$ as Theorem 1,
  when $x(n)\to\infty$ and $x(n)/B(n)\to0$.
  `BranchProc.ProbabilityTheory.HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction`
  in `Probability.Process.Levy.DomainOfAttraction.PathClass.Rate` proves the
  source statement for `HasRelativeVanishingEnergyGapApproximation α
  terminalLeftPathSpace G`, with a unique positive common approximation
  energy and matching inner/outer rates; target measurability is not assumed.
  `BranchProc.ProbabilityTheory.IsLevyProcess.finiteCorridorUnion_rate` gives the
  finite-union rate from the minimum component energy, and
  `BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_corridorLog_eq_energyRate` gives
  the finite-partition step rate. All are derived from the same source
  centered/endpoint estimates and generic finite-union/relative approximation
  arguments. The native range-escape constant uses half-width one, so the
  full-width energy coefficient is `2^α*C` (the C in the source formula).
  Raw right continuity is converted by `IsLevyProcess.of_rightContinuous`,
  and existing terminal-left path identities transfer both inner and outer
  probabilities to the actual source path representation. No source moment,
  target tightness, boundary-nullity or assumed energy-limit premise is added.

The other directories below `Mogulskii/` organize supporting mathematical
interfaces rather than additional main theorems of the 1974 article:
`Path/` owns corridor approximations and realization of finite-corridor
events; `Scale/` owns normalization; and `Rate/` owns energy and
probability-rate results, grouped by bounds, endpoints, and finite partitions.
The generic finite-partition endpoint-core propagation, path-to-corridor
gluing, and IID product lower bound are owned by
`Probability.Process.RandomWalk.Path.Block.Partition.CoreReturn`.
The generic terminal-left partition indices and selected-cell probability
bound live with the path convention in
`Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Partition/`.
The theorem-specific lower-bound geometry and product assembly are private
proof support in `Lemmas/TerminalLeft/Partition/`. `Stable/` and `Gaussian/` organize
the stable and finite-variance regimes. The Gaussian block open-box,
finite-product, and return-kernel proof steps used by the finite-partition rate
assembly are collected under `Gaussian/Blocks/Lemmas/`. The Gaussian
terminal-left path-class adapters
are grouped under `Gaussian/Path/TerminalLeft/`; they support Theorem 3 and
are not separate article-theorem entries.
The one-step Rademacher averaging operator and its sine eigenfunction are
general random-walk interfaces in
`Probability.Process.RandomWalk.Rademacher.Transition.Basic`; the killed finite
interval matrix and its spectral estimates remain specific to this subject.
The terminal-left normalized random-walk path, its path law and range
identities, and its continuous-boundary measurability API are owned by
`Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft`. Within this
subtree, `Discrete/TerminalLeft/Partition/` owns the terminal-left source-grid
indices and selected-cell bounds used by the partition arguments, while
`Stable/Discrete/TerminalLeft/Partition/` owns their stable rate consequences.
The reusable endpoint-band and endpoint-window
probability interfaces live under
`Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.EndpointBand`
and `.EndpointWindow`; their Donsker transfers are in the corresponding
`Donsker/` subdirectories. `Lemmas/EndpointBands/` contains the
Mogul'skii-specific seven-window spectral construction and its one-use transfer
to the generic endpoint-band interface. These probability constructions
support Theorem 3 and are not additional numbered theorem entries.

The IID finite-block inequalities for horizontal tubes are in
`Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.Blocks.UpperBound`,
the strict whole-path range inequality is in
`Probability.Process.RandomWalk.Path.Block.Partition.Range`, and
the common-core return-block iteration is in
`Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.Kernel.BlockIteration`.
The finite-state spectral model is owned by
`Probability.Process.RandomWalk.Rademacher.FiniteInterval.Spectral`, and the
Brownian range bounds by `Probability.Process.Brownian.SmallDeviation.Range`.
`Lemmas/` is reserved for derivation steps that have no standalone reusable
interface.
The theorem-specific Gaussian block and return-kernel proof steps are
collected under `Gaussian/Blocks/Lemmas/` and feed the finite-partition rate
assembly in `Rate/Partition/Finite.lean`. The generic return-block iteration
estimate is in
`Probability/Process/RandomWalk/Kernel/Killed/Return/Uniform.lean`. General
killed-kernel and return-kernel interfaces remain in
`Probability/Process/RandomWalk/Kernel/Killed/`.

In Mogul'skii's notation, $F$ is the law of one increment and
$L^*(u)=u^{\alpha-2}\int_{-u}^{u}x^2\,F(dx)$; the norming is chosen so that
$B^*(B(n))\sim n$, where $B^*(u)=u^\alpha/L^*(u)$. For a finite step
corridor with upper and lower boundaries $L_1$ and $L_2$,
$H_\alpha(G)=\int_0^1(L_1(t)-L_2(t))^{-\alpha}\,dt$; for Mogul'skii's full
path class $\mathfrak M$, the same energy is defined through finite-corridor
approximations. For real-valued finite corridor boundaries `lower` and `upper`,
the formula is provided by
`BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Rate.corridorEnergy`.
The original publication is A. A. Mogul'skii, “Small
deviations in the sample function space,” *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755–765; English translation, “Small Deviations
in a Space of Trajectories,” *Theory of Probability and Its Applications*
19(4) (1975), 726–736, DOI 10.1137/1119081.

This file reexports the existing theorem modules; it does not duplicate their
proofs or change their declaration names. Definitions and complete supporting
results remain with the mathematical subjects listed above; theorem-specific
derivation steps stay in nested `Lemmas` modules beside the results that use
them. In this subtree, `source` in a declaration name refers to the original
random walk or process before scaling or passage to a limiting stable process;
it does not refer to a bibliographic source. `FromIncrementLaw` names the
specialization that starts from the one-step increment law.
-/
