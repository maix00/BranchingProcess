# Mogulskii (1974) small deviations: the original statements, and where each one lives

Source: А. А. Могульский, *Малые уклонения в пространстве траекторий*, Теория вероятностей и её применения
**19**(4), 1974, 755–765; English translation, *Theory of Probability and its Applications* **19**(4), 1975,
726–736, [Math-Net.Ru record](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=3978&wshow=paper),
DOI [10.1137/1119081](https://doi.org/10.1137/1119081). The formulas below were checked against the scan
and its text layer; original numbering is retained.

## The original statements

* **(2)** `ξ₁, ξ₂, …` are i.i.d. with increment law `F` and
  `P((ξ₁+…+ξₙ)/B(n) < x) → F_α(x)`, where `F_α` is **strictly stable** and
  **`0 < α ≤ 2`**. Mogul'skii also assumes `E ξ₁ = 0` when this expectation exists;
  at `α = 1` it additionally assumes `n · ∫ sin(t/B(n)) F(dt) → 0`. In (3), `F`
  is the increment law and `F_α` the limiting law.
* **(3)**
  `L*(u) = u^{α−2} ∫_{−u}^{u} x² F(dx)`, a slowly varying function under the
  stated stable-domain assumptions. Slow variation does not assert a finite
  limit. For `α = 2` and finite variance, `L*(u) → E ξ₁²`; in the infinite-
  variance normal domain, the truncated second moment can instead diverge.
* **(4)** `B*(B(n)) ∼ d n`, where `B*(u) = u^α/L*(u)` and `0 < d < ∞`.
  Mogul'skii chooses the norming so that `d = 1`. With that normalization,
  `B(n)^α ∼ n L*(B(n))`. This relation retains the slowly varying factor and
  does not in general reduce to `B(n)^α = Θ(n)`.
* **(15) Теорема 1.** Let `0 < F_α(0) < 1`. For every `{x(n)}` with
  `x(n) → ∞` and `x(n)/B(n) → 0`, and every path set `G ∈ 𝔐` in the
  class \(\mathfrak M\) in Mogul'skii's Theorem 1,
  `ln P(sₙ(·) ∈ G) ~ C · H_α(G) · n · x(n)^{-α} · L*(x(n))`,
  where `−∞ < C < 0` depends only on the strictly stable limit law `F_α`
  (see Лемма 1). This is not a theorem for arbitrary path sets.
* **(16) Теорема 2.** For a strictly stable process with
  `P(ξ(1) < x) = F_α(x)` and `0 < F_α(0) < 1`, for each `G ∈ 𝔐`,
  `ln P(ε⁻¹ ξ(·) ∈ G) ~ C · H_α(G) · ε^{-α}` as `ε ↓ 0`. This is the
  stable-process (single-block) statement, with the same constant `C` as in
  Теорема 1.
* **Теорема 3 (section 4).** For i.i.d. increments with `E ξ₁ = 0` and
  `E ξ₁² = 1`, if `x(n) → ∞` and `x(n)n^{-1/2} → 0`, then for `G ∈ 𝔐`,
  `ln P(sₙ(·) ∈ G) ~ -(π²/2) H₂(G) n x(n)^{-2}`. The theorem states this
  result for centered, unit-variance increments; section 4 identifies the
  Gaussian escape constant by calculating it for the simple symmetric walk.
  The statement is a finite-variance theorem, not a theorem specifically for
  the infinite-variance normal domain of attraction.
* **Теорема 4 (section 5).** For a homogeneous process `ξ(t)` with stationary
  independent increments and right-continuous paths, whose unit-time increment
  law is in the strictly stable domain of attraction with `0 < α ≤ 2`, the
  article's source assumptions include `E ξ(t) = 0` whenever the expectation
  exists and, at `α = 1`,
  `n · ∫ sin(z/B(n)) Law(ξ(1))(dz) → 0`. Under `0 < F_α(0) < 1`, the rescaled
  full path `t ↦ ξ(nt)/x(n)` has the same rate as Theorem 1 when the norming
  satisfies (4), `x(n) → ∞`, and `x(n)/B(n) → 0`:
  `ln P(ξ(n·)/x(n) ∈ G) ~ C H_α(G) n x(n)^{-α} L*(x(n))`.
  The actual-source relative general-M statement is proved in
  `Probability/Process/Levy/DomainOfAttraction/PathClass/Rate.lean` by
  `HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction`.
  It derives càdlàg regularity from the source right-continuous model and
  assembles the full-horizon, endpoint and finite-partition rates with the
  source terminal-left path convention. Arbitrary relative-M targets have
  matching inner/outer rates and a unique positive approximation energy;
  target measurability is not silently assumed. The source centerings,
  `κ(Bₙ)/n→1`, diverging subnorming widths and two-sided stable mass remain
  explicit. The coefficient is `2^α*C` when C uses the native half-width
  reference corridor. See `docs/MOGULSKII_PROCESS_THEOREM_4_PROOF_ROUTE.md`.

Mogul'skii's path space `D(0,1)` consists of paths right-continuous before `1`
and left-continuous at `1`. Its classes `𝔐₁`, `𝔐₂`, `𝔐₃`, and `𝔐` are subsets
of this path space. In the repository's larger càdlàg ambient space, this source
space is `terminalLeftPathSpace` (abbreviated `D₀` below). `𝔐₁` consists of
strict finite step corridors pinned at zero, allowing an upper boundary `+∞`
or a lower boundary `−∞`. `𝔐₂` consists of those `𝔐₁` corridors that contain
at least one continuous path and satisfy the source's strict separation of the
left and right boundary traces; its energy is
`H_α(G) = ∫₀¹ (L₁(t) − L₂(t))^{-α} dt` (upper boundary `L₁`, lower boundary
`L₂`). `𝔐₃` consists of finite unions of
`𝔐₂` sets with positive minimum energy; and `𝔐` is defined by inner and outer
`𝔐₃` approximations whose energy gap tends to zero. The Lean relative adapter
intersects the inner and outer corridor sets with `D₀` before comparing them to
the target; ordinary probability results still need their explicit
measurability hypotheses.
* **Лемма 1. I (18)** `ε^α ln P(ξ(·) ∈ ε𝔘) → C` as `ε ↓ 0`,
  `C ∈ (−∞, 0)`. **II (19)(20)** the tubes
  `ε𝔙_b^c` and `ε𝔙_b^{d(1)}` are asymptotically equivalent to `ε𝔘`.
* **Lemma 2, relations (21)–(25), is proved for the stable-process model** in
  `Probability/Process/Stable/SmallDeviation/{ShiftedCorridor,RangeComparison,Blocks/Upper/ArbitraryHorizon,BlockBounds,EndpointComparison}.lean`.
  The APIs retain the source's endpoint conventions and exponents. **Lemma 3** is the discrete walk version, with **(32)**
  `P(sₙ(·) ∈ 𝔘) ≤ P(sₙ(·) ∈ X(0, c)𝔘)` for `c = m/n`, **(33)**
  `P(sₙ(·) ∈ 𝔘 ∩ ε) ≥ [min_{−3<i<3} P(sₙ(·) ∈ X(0, c)𝔘)]^k` with `k = [c⁻¹] + 1`, and **(34)**
  `ln P(sₙ(·) ∈ Y_c^b(1) ∩ I_{-(1+ε)}^{1+ε}) ≳ ln P(sₙ(·) ∈ 𝔘)`, for fixed `ε > 0` and `−1 ≤ c < b ≤ 1`. In the source's convention, `uₙ ≳ vₙ` means `liminf vₙ/uₙ ≥ 1`; both logarithms are nonpositive, so (34) compares the base-corridor logarithm over the endpoint-constrained widened-corridor logarithm. The discrete block and corridor estimates for the current step-path convention are formalized in the partition and bridge modules listed below. **Лемма 4. I** is (15) at `G = 𝔘`:
  `ln P(sₙ(·) ∈ 𝔘) ~ C · n · x(n)^{-α} · L*(x(n))`.

## What §3 («Доказательство теорем 1 и 2») actually does

Let `G` be a set whose boundary functions `L₁, L₂` have discontinuities at `0 < t₁ < … < 1`. On each interval
`(t_i, t_{i+1})`, `i = 0, …, N` (with `t₀ = 0`, `t_{N+1} = 1`), the set `G` is a **strip with straight
boundaries**: `X(t_i, t_{i+1} − 0)G = X(t_i, t_{i+1} − 0)[a_i, b_i]` with `a_i = L₁`, `b_i = L₂` there. The
upper bound comes from

```
P(sₙ(·) ∈ G) ≤ ∏_{i=0}^{N} P(sₙ(·) ∈ X(t_i, t_{i+1})[c_i]),   c_i = (a_i − b_i)/2,
```

together with Лемма 4, and the lower bound from the same product with a shrink `(1 − δ)` of the strip, together
with Лемма 3. Theorem 2 is proved "in exactly the same way with Лемма 1". For (44), given
`x(n) → ∞` and `x(n)/B(n) → 0`, Mogul'skii chooses `a(n) ↑ ∞` sufficiently slowly and obtains

```text
ln P(sₙ(·) ∈ X(0, a(n)^α n⁻¹ [B*(x(n))]) 𝕀₁⁻¹) ~ a(n)^α C.
```

Here the time length inside `X(0, ·)` is `a(n)^α B*(x(n))/n`; `𝕀₁⁻¹` is Mogul'skii's base tube.
The preceding relation (43), not (44), is the regular-variation comparison
`B*(a(n)x(n)) ~ a(n)^α B*(x(n))`. Equation (44) is the resulting probability estimate at that
time length. Equation (36) is then obtained from (31)–(34) of Лемма 3.

Two consequences that matter for the formalization:

1. **The blocks are relative sub-intervals of the same `n`-step path**, of relative lengths `t_{i+1} − t_i`
   fixed by the discontinuities of the boundary. The product over blocks is taken over *disjoint step ranges*,
   which is exactly the independence structure the scale-free gluing in
   `Probability/Process/RandomWalk/Path/Block/Partition/Basic.lean` formalizes.
2. **The proof partitions the horizon at the boundary discontinuities.** The finite relative-time partition, balanced floor lengths, variable-cell probabilities, endpoint-core bridges, and their logarithmic Riemann-sum assembly are formalized. Mogul'skii's Theorem 3 terminal `S_(n−1)` convention also has an exact path/event encoding and a proved variable-horizon rate: the final cell uses exactly `n−1−⌊nt_{m−1}⌋` increments, and the proof does not transfer rates through an `o(1)` probability error.

## Normalisation

```
λ_n := n · L*(x(n)) · x(n)^{-α}          -- positive rate denominator in (15) and Лемма 4
```

so that `ln P(sₙ(·) ∈ G)/λ_n → C · H_α(G)`, equivalently
`−ln P(sₙ(·) ∈ G)/λ_n → (−C) · H_α(G)`. For a corridor with lower boundary `f` and upper
boundary `g`, its energy is `∫₀¹ dt / (g − f)^α`, matching the `corridorEnergy` of
`Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Rate/Energy.lean`.
`λ_n` is available in the library as
`stableRateNormalization α ν scale n`, defined as the reciprocal of `stableSmallDeviationRate` (commit
`7cccf6d4`), so every rate statement has both directions readable at the definition site.
The signed denominator in the probability-rate formulation is the negative of
this positive normalization. The source normalizes (4) to `d = 1`. The Lean rescaling adapter also handles an unnormalized `d` by putting
`q = d^(1/α)`, scaling the stable law by `q`, and transporting the escape constant as
`C₀ ↦ q^α C₀ = d C₀`, where `C₀ < 0` is the half-width-one escape constant.
In Mogul'skii's full-width energy convention the logarithmic coefficient is
`C = 2^α C₀`; thus, retaining the original unnormalized `d` gives the
coefficient `2^α d C₀` against the denominator `n / B*(xₙ)`. The code's
`smallDeviationEnergyCoefficient α C₀` is the positive coefficient `−2^α C₀`
used for a `−log P` rate. It is defined in the generic
`Probability/MeasureTheory/Asymptotics/SmallDeviation.lean` module because the
scalar normalization does not depend on a stable-process construction. These
are equivalent descriptions of the same scaling; `d` is counted once, not
again after replacing `C₀` by its rescaled value.

## Where each piece lives

| original | module | state |
| --- | --- | --- |
| (2), (4): domain of attraction, norming | `Distributions/Stable/Attraction/`, `Analysis/Asymptotics/RegularVariation/`, and `RandomWalk/SmallDeviation/Mogulskii/Stable/Scale/BlockLength.lean` | The two-sided inverse-Tauberian implication for `0 < α < 2` and the Gaussian normal-domain truncated-moment/norming branch, including infinite variance, are formalized under the stated attraction conventions. The rounded block inverse is proved when slow variation and stable norming hold. |
| Fixed block endpoint under a domain-of-attraction limit | `Distributions/DomainOfAttraction/Block.lean`, `RandomWalk/SmallDeviation/Mogulskii/Stable/Scale/BlockLength.lean`, `Distributions/Stable/Attraction/Norming/Asymptotics/Inverse.lean` | A general Slutsky adapter handles finite partial sums and preserves centering. Under slow variation and stable norming, rounded block scales converge to the required stable-time values. The Gaussian normal-domain branch derives the infinite-variance slow-variation and norming inputs. |
| Unequal finite block sums and their cumulative endpoints | `Probability/Sequence/IID/Blocks/Consecutive.lean`, `Probability/Process/RandomWalk/Path/Block/Law/Basic.lean`, `Probability/Process/RandomWalk/FunctionalLimit/FiniteDimensional/IndependentBlocks.lean` | Variable-length IID coordinate blocks are independent in the sequence-level module; applying finite-sum maps gives block-sum independence, and the finite-dimensional module proves joint convergence of unequal block sums and cumulative endpoints, including explicit centering shifts. `FunctionalLimit/Stable/FiniteDimensional.lean` identifies these endpoint laws for `HasStableClockIncrements` processes. The arbitrary-center theorem retains the center shift; the source FCLT applies its zero-center specialization. |
| Stable-clock endpoint identification | `Probability/Process/RandomWalk/FunctionalLimit/Stable/FiniteDimensional.lean` | The independent-block endpoint limit is identified with the endpoint vector of any process satisfying `HasStableClockIncrements`. A second theorem obtains the block spatial ratios from stable norming and positive limiting block-time lengths; the centering error remains explicit. The finite-dimensional result and stable random-walk `J₁` tightness are separate inputs to the generic path-law assembly below. |
| Arbitrary real-time finite-dimensional convergence for normalized step paths | `Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLaw/EndpointGrid.lean` | For every strictly increasing grid `0=t₀<⋯<tₘ≤1`, the theorem constructs the exact floor blocks `⌊ntⱼ⌋−⌊ntⱼ₋₁⌋`, proves their length ratios and divergence, derives their norming ratios from the stable domain-of-attraction theorem, and identifies path evaluations with block endpoints. The generic theorem keeps each block-center ratio explicit; its zero-center specialization removes that premise. `Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLimit/RandomWalk.lean` applies this specialization under the uncentered scalar domain-of-attraction convention and joins it to the three source-specific tightness theorems. An arbitrary nonzero centering sequence still requires its own block-center estimate.
| Fixed-parameter limits and regular-variation transfer along a slowly growing diagonal | `Order/Filter/SlowDiagonal.lean`, `Analysis/Asymptotics/Sequence/SlowDiagonal.lean`, and `RandomWalk/SmallDeviation/Mogulskii/Stable/Scale/Basic.lean` | The source-ordered diagonal preserves the fixed-parameter probability estimates and the regular-variation ratio while keeping the multiplier negligible relative to the norming. Its stable adapter proves the Lemma 4 scale transfer under the stated slow-variation and norming assumptions; the finite-partition probability estimates now consume this adapter. |
| Fixed-time evaluation, continuity times, and path-law identification | `Topology/Cadlag/Skorokhod/Evaluation/Basic.lean`, `MeasureTheory/MeasurableSpace/CadlagPath/Basic.lean`, `MeasureTheory/Measure/CadlagPath/ContinuityTimes.lean`, `MeasureTheory/Measure/CadlagPath/FiniteDimensional/Dense.lean`, `Probability/ConvergenceInDistribution/CadlagPath/FiniteDimensional.lean` | Mathlib supplies tight-family compactness (`Mathlib.MeasureTheory.Measure.Prokhorov`), the probability-measure almost-everywhere continuous-mapping theorem, and uniqueness of projective limits (`Mathlib.MeasureTheory.Constructions.Projective`). The repository-specific bridge uses these interfaces: after Prokhorov subsequence extraction, Fubini supplies a dense set of continuity times for that cluster law; the almost-everywhere continuous-mapping theorem identifies its finite grid laws, and projective uniqueness identifies the whole path law. The measure uniqueness argument is in `MeasureTheory`; its weak-convergence conclusion is in `Probability/ConvergenceInDistribution`. Thus tightness plus convergence on every strictly increasing finite grid starting at zero imply weak convergence on this local `J₁` path space. The direct theorem `ProbabilityMeasure.tendsto_of_tight_of_separatesPoints` is not applicable to raw time evaluations, since evaluation is not continuous at every path in the `J₁` topology.
| Stable-process witness from scalar attraction (B/C) | `Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLaw/Subsequence.lean`, `Probability/Process/Stable/PathLaw/MonotoneGrid.lean`, `Probability/Process/Stable/PathLaw/Concatenation.lean`, `Probability/Process/Stable/PathLaw/FullProcess.lean`, `Topology/Cadlag/Concatenation.lean` | B and C are implemented: tight-subsequence extraction and strict-grid laws extend to monotone grids, and iid unit-path concatenation constructs the all-time stable Lévy process with its unit-interval path-law identity. Their focused builds previously passed. |
| Raw-source theorem assembly (D) | `Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLaw/EscapeRate.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Stable/Domain.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Normal/Domain.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Path/ContinuousBoundary.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Normal/FiniteVariance.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Normal/ContinuousBoundary.lean` | The raw-source stable and normal-domain assemblies are implemented, including source-endpoint relative path-class rates, ordinary-probability adapters, and continuous-boundary rates. `BranchingProcessTest/Mogulskii/Rates/IncrementLawRates.lean` builds, and its 16 named declarations pass the transitive axiom allowlist check. |
| Generic path-space tightness and measure bounds | `MeasureTheory/Measure/CadlagPath/Tightness.lean`, `MeasureTheory/Measure/CadlagPath/RangeCover.lean`, `MeasureTheory/Measure/CadlagPath/Corridor/Weight.lean`, `MeasureTheory/Measure/ContinuousMap/Tightness/` | These estimates concern arbitrary measures on bundled path spaces. They do not require a stochastic-process law, so they live in `MeasureTheory`; random-walk and stable-process modules import them as applications. The finite-step recurrence is stated for every ordered commutative monoid in `Algebra/Order/Monoid/Recurrence.lean`; measure-process clients instantiate it with event probabilities.
| Stability of partition oscillation under `J₁` perturbations | `Topology/Cadlag/Skorokhod/Oscillation/Partition/`, `Topology/Cadlag/Skorokhod/Compactness/`, `MeasureTheory/Measure/CadlagPath/Tightness.lean` | The finite oscillation partitions, compactness criteria, fixed-step path-law tightness, and generic probability tightness criterion are proved. `FunctionalLimit/Stable/Tightness/Result.lean` proves asymptotic `J₁` tightness of normalized random-walk path laws for uncentered `0 < α < 1`, the source sine-centering at `α = 1`, and integrable centered increments for `1 < α < 2`, under the corresponding tail/norming hypotheses. `PathLimit/RandomWalk.lean` now joins each criterion to finite-grid convergence under the zero-center scalar domain-of-attraction convention and proves the corresponding stable path-law convergence. Nonzero scalar centering remains available through the generic theorem when a block-center estimate is supplied. |
| Endpoint-window Portmanteau transfer, conditional on a path limit | `Probability/Process/RandomWalk/FunctionalLimit/NormalizedStep/Endpoint.lean` | The open-corridor/open-endpoint lower bound uses Mathlib's open-set liminf theorem; the closed-corridor/closed-endpoint upper bound uses its closed-set limsup theorem. Neither requires a null-boundary assumption. The source-specific stable FCLT is now assembled in `FunctionalLimit/Stable/PathLimit/RandomWalk.lean`; endpoint estimates and corridor inner/outer approximations are separate inputs to the small-deviation proof. |
| Variable-length normalized block corridors | `Probability/Process/RandomWalk/FunctionalLimit/NormalizedStep/Block.lean`, `Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLimit/Block.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Corridor.lean` | The generic random-walk module handles independent step count and spatial scale and identifies open/closed path corridors with the corresponding finite horizontal-tube events. Its open lower and closed upper bounds need no boundary-nullity; the equality adapter uses Mathlib's null-frontier Portmanteau theorem. The stable block path-law limit is derived from F0, tightness, stable norming, and slow variation; `Stable/Corridor.lean` then derives the rounded scale ratio. Boundary-nullity remains an input only for equality of fixed-event probabilities. M2's open lower transfer needs no such input. |
| Fixed-time continuity of the stable target process | `Probability/Process/Stable/PathContinuity.lean` | Almost-sure continuity at every fixed positive time is proved for the stable target process. The current F0 path-law identification instead selects a dense continuity-time set for each weak cluster law, so this fixed-time result is a separate reusable property, not an unproved convergence input. |
| Hard-truncation and local block bounds | `Path/Truncation/`, `Path/Block/Law/Excursions.lean`, `FunctionalLimit/Stable/{BlockTail,Centering,StoppingTime}.lean`, `Distributions/Stable/Attraction/Norming/{Tail,UniformTail}.lean` | Truncated increments have finite moments without assuming moments of the original law. Under the stated tail regular variation and stable norming, the local one-block bound is proved once the appropriate centering-bias bound holds; source centering assumptions supply that bound in the three regimes `0 < α < 1`, `α = 1`, and `1 < α < 2`. Adjacent block and stopping-time excursion estimates provide the probabilistic input to stable `J₁` tightness, which `Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLimit/RandomWalk.lean` combines with the zero-center scalar attraction input to prove the path-law limit. |
| Characteristic functions for the attraction hypothesis | `Probability/Sequence/IID/CharacteristicFunction.lean`, `Probability/Distributions/DomainOfAttraction/CharacteristicFunction.lean`, `Probability/Distributions/Stable/Attraction/`, `Probability/Distributions/CharacteristicFunction/Tauberian/SecondTail.lean` | The finite-sum characteristic-function formula, stable defect limits, inverse-Tauberian tail result for `0 < α < 2`, and the Gaussian normal-domain truncated-moment/norming branch are proved under the source centering assumptions. |
| Integer block arithmetic | `Analysis/Asymptotics/Scale/Block/{Length,Partition,Count}.lean`; stable-scale limits in `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Scale/BlockCount.lean`; endpoint-core bridge count in `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/Lemmas/Partition/BalancedCoreCount.lean` | The generic files own floor-rounded lengths, balanced partitions, and quotient/remainder limits. `Stable/Scale/BlockCount.lean` exposes their stable-scale consequences; the endpoint-core count remains internal proof support. |
| Discrete block scale relations (Lemma 3/4 input) | `Analysis/Asymptotics/RegularVariation/`, `Distributions/Stable/Attraction/Norming/Asymptotics/Inverse.lean`, `RandomWalk/SmallDeviation/Mogulskii/Stable/{Scale,Partition}.lean` | The rounded inverse and source-scale diagonal are proved under slow variation and stable norming. The finite-relative-time partition and variable-cell estimates are assembled for the current càdlàg step-path convention. |
| (3): `L*` | `Distributions/Moments/Truncated/Basic.lean`, `Distributions/Moments/Truncated/TailIntegral.lean`, `Distributions/Stable/Attraction/Normal/{QuadraticTail,Centering,Norming}.lean`, `Analysis/Asymptotics/RegularVariation/` | The `0 < α < 2` truncated-moment ratio follows from the inverse-Tauberian tail theorem. At `α = 2`, Gaussian attraction supplies the slowly varying truncated second moment and quadratic norming, including the infinite-variance case; the generic discarded-first-moment estimate is owned by `Moments/Truncated/TailIntegral.lean`. |
| (15)/(16): the factor `λ_n` | `Distributions/Stable/Attraction/Norming/Basic.lean` | `stableRateNormalization` (and its reciprocal `stableSmallDeviationRate`) |
| §1: classes `M₁`, `M₂`, `M₃`, and `M` and the corridor energy | `Topology/Cadlag/Skorokhod/PathClass/StepCorridor/` for deterministic path classes; `MeasureTheory/Measure/CadlagPath/PathClass/StepCorridor/` for the corridor cost; `Probability/Process/Path/PathClass/StepCorridor/Probability/` for event measurability and probability rates; `Probability/Process/Stable/SmallDeviation/PathClass/StepCorridor/` for stable-process specializations | Path-set definitions and rate estimates have separate dependency layers. Stable-process M₂/M₃/M rates and random-walk path-class rates are proved for both the current right-continuous `S_n` path and the source `S_(n−1)` path. Arbitrary approximation targets have matching inner/outer rates without an automatic measurability claim; ordinary probability interfaces retain an explicit measurability premise. |
| Лемма 1 I: the constant `C = −C*` | `Probability/Process/Stable/SmallDeviation/EscapeRate/Basic.lean` and `EscapeRate/PathLaw/{Basic,Transfer}.lean` | The finite negative stable-process escape rate, translated/endpoint-constrained rates, and unit-interval path-law transfer are proved. |
| Лемма 2, Лемма 3: individual and gluing estimates | `Probability/Process/Stable/SmallDeviation/`, `Probability/Process/Stable/SmallDeviation/PathClass/StepCorridor/Partition/`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/` | Stable-process Lemma 2 and exact M₂ step-corridor rates are proved. The random-walk finite-partition lower/upper estimates, endpoint-core gluing, source comparisons, and slow-diagonal assembly cover both endpoint conventions; the source last block uses its exact shortened length. |
| Теорема 1: discrete random-walk path-class rate | `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/PathClass/Rate.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Stable/Domain.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Normal/Domain.lean` | The stable-domain path-class rate is assembled from the finite-partition estimate and inner/outer approximation. Raw increment-law wrappers cover `0 < α < 2` and the index-two normal domain under their stated approximation and measurability hypotheses. |
| Теорема 2: single stable block | `Probability/Process/Stable/SmallDeviation/PathClass/StepCorridor/Rate.lean` | The stable-process M₂, M₃, and M rates are assembled. For an arbitrary `IsM` set, the event need not be measurable; inner and outer probabilities have matching rates. The ordinary probability API keeps its explicit null-measurability premise. |
| Теорема 3: finite-variance Gaussian constant | `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Normal/FiniteVariance.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/TerminalLeft/Partition/Limit.lean` | The centered unit-variance path-class rate and the terminal-left finite-partition rate are formalized. The raw normal-domain route also covers infinite-variance attraction, which is broader than the original finite-variance theorem. |
| Теорема 4, §5: full continuous-time source process | `Probability/Process/Levy/DomainOfAttraction/PathClass/Rate.lean`; numbered import `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Theorems.lean` | **Proved for the original relative general M class**, including the index-two normal-domain branch without a finite-variance premise and the original index-one `n·sin` centering. Actual-source inner/outer normalized log probabilities converge to `2^α*C*H` with unique H>0, under the explicit source attraction, scale and two-sided-mass hypotheses. Right-continuous regularization, the source prefix convention, (38)–(44), endpoint/partition assembly and relative approximation are completed; no target measurability or boundary-null premise is added. |
| §3: partition, product bound, `(1−δ)`-shrink | `Probability/Process/RandomWalk/Path/Block/Partition/`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Scale/BlockCount.lean`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/Partition/Lower/Lemmas/`, `Analysis/Asymptotics/Sequence/SlowDiagonal.lean` | The stable-scale block-count limits are available at the scale owner. Independent cell products, endpoint-core gluing, and its extra-bridge count remain under the lower partition proof support; the stable scale diagonal is in `Stable/Scale/Basic.lean`. |
| the two `ε`-approximations of a corridor | `Probability/Process/RandomWalk/Path/Corridor/Basic.lean` and `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Rate/Energy.lean` | present (`InOpenCorridorOn.of_shrunk`, `.relax`, `corridorEnergy_add_sub`, `corridorEnergy_sub_add`) |
| Later `α = 2` input | `Probability/Distributions/Stable/Attraction/Normal/`, `Probability/Process/RandomWalk/FunctionalLimit/Normal/`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Gaussian/`, `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/` | Infinite-variance truncated-moment asymptotics, quadratic norming, the normal-domain FCLT, and raw-source `α = 2` path-class and continuous-boundary rate adapters are implemented. The integrated `BranchingProcessTest/Mogulskii/Rates/IncrementLawRates.lean` target builds, and its named declarations pass the reviewed axiom allowlist. The separate explicit Gaussian constant adapter still takes `hB : IsBrownianReal B Q`; it is not the raw-source route. This is broader in its attraction input than Mogul'skii's Theorem 3, which assumes finite variance one. |

## Current proof status

The stable-process M₂/M₃/M rates and random-walk path-class rates are assembled for both endpoint conventions. The deterministic terminal-left path map and its `D₀` domain are in `Topology/Cadlag/Skorokhod/Path/TerminalLeft.lean`; its Borel measurability is in `MeasureTheory/MeasurableSpace/CadlagPath/TerminalLeft.lean`. `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Path/TerminalLeft/Basic.lean` defines the source path ending at `S_(n−1)` and proves its exact finite strict-corridor event identity. `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/TerminalLeft/Partition/Limit.lean` proves its exact variable-horizon M₂ rate, then the source path-class adapters close M₃/M and the three exponent regimes. No rate is transferred through a merely `o(1)` probability error.

The source class `M` does not by itself ensure that an intermediate target is measurable. Stable-process and random-walk APIs therefore offer matching inner/outer probability rates for arbitrary `IsM` targets, while ordinary probability theorems keep an explicit measurability or null-measurability premise. The source-convention inner/outer adapter is in `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/TerminalLeft/PathClass/InnerOuter.lean`.

The source endpoint and target class now agree at the domain level.
`RelativeFiniteCorridorUnionApproximation` sandwiches a target only after
intersecting both approximants with a path domain, and
`Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/TerminalLeft/PathClass/Relative.lean` instantiates it for `terminalLeftPathSpace`.
`RelativeTerminalLeft.lean` tests this relative event interface through the
intermediate source-rate adapter, whose input includes a stable-process
witness `hX`. This test is distinct from the raw-source public interface.

The continuous-boundary path has a deterministic relative approximation and
energy comparison in
`Topology/Cadlag/Skorokhod/PathClass/StepCorridor/ContinuousBoundary.lean` and
`MeasureTheory/Measure/CadlagPath/PathClass/StepCorridor/ContinuousBoundary.lean`.
Its inner and outer energies converge to `continuousBoundaryRealEnergy`, which
is identified with the integral of `continuousBoundaryDensity`. This covers
strictly separated continuous boundaries with the source's pinned-start
conditions; it does not assert that every set in Mogul'skii's class `𝔐` in Theorem 1 has such an approximation. The raw-source continuous-boundary applications
are in `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Path/ContinuousBoundary.lean` and
`Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Normal/ContinuousBoundary.lean`.

The raw-source route no longer takes an external stable-process witness. B
provides path-law extraction and repeated-grid identification in
`Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLaw/Subsequence.lean` and
`Probability/Process/Stable/PathLaw/MonotoneGrid.lean`. C's `Probability/Process/Stable/PathLaw/FullProcess.lean` concatenates iid
unit-interval path blocks and identifies the resulting unit-interval law.
`Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Stable/Normalization.lean` and
`Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Stable/EscapeRate.lean` handle the norming constant
`d`, spatial factor `q = d^(1/α)`, pushed-forward stable law, and escape-rate
scaling `C ↦ q^α C = d C`. D's wrappers in `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/`
construct the required path-law input from the stated raw attraction and
tightness hypotheses and provide stable (`0 < α < 2`) and normal-domain
(`α = 2`) path-class and corridor rates. The focused
`BranchingProcessTest/Mogulskii/Rates/IncrementLawRates.lean`
integration test and its 16-declaration transitive axiom audit pass. Ordinary
probability rates retain their explicit measurability premise; arbitrary
`IsM` targets receive matching inner and outer rates.

The inverse-Tauberian theorem for `0 < α < 2`, the infinite-variance Gaussian
normal-domain moment and norming results at `α = 2`, and the conditional
exponent-two escape constant `−π²/8` are formalized. A separate explicit
Gaussian source-rate adapter still takes `hB : IsBrownianReal B Q`; it is not
used by the raw-source `α = 2` route. `GaussianBrownianAxioms.lean` audits that
conditional bridge, while
`BranchingProcessTest/Mogulskii/Rates/IncrementLawRates.lean` audits the
raw-source applications.

The pinned `BrownianMotion` package
(`0d5b6eb928e616d3b1f774ad7d233c167d9f42c9`) contains declarations for
`IsPreBrownianReal` and `IsBrownianReal`, but its exact target
`lake build BrownianMotion.Gaussian.BrownianMotion` fails in the pinned
dependency closure. The observed failures include duplicate declarations
`Set.indicator_apply_apply` and `ProbabilityTheory.hasLaw_map`, elaboration
errors in `KolmogorovExtension4.KolmogorovExtension`, and proof/API errors in
`BrownianMotion.Continuity.Chaining` and `BrownianMotion.Gaussian.Moment`.
This limits the separate witness-conditional adapter only; it does not affect
the raw-source `α = 2` theorem chain or C's iid path-block construction.

## Scope boundary for Wang Yiyang's Chapter 3, Lemma 3.5 entrance estimate

This mapping records the Mogul'skiĭ path-class and corridor-rate chain; the
separate tilted-tube event `E₀` is formalized in
`Probability/Process/RandomWalk/SmallDeviation/Entrance/`. The path-specific
all-offset cyclic-rotation transfer is proof support under
`Entrance/Lemmas/Rotation/`; its generic finite-product reindexing input is
`MeasureTheory/Measure/Pi/FiniteReindexCover.lean`. `NormalDomain.lean`
constructs the Gaussian clock-process law from the raw finite-second-moment
assumption and proves a uniform `q / floor (Delta²)` bound for the finite
normal-domain entrance event. The long-horizon robust entrance bound used in
Lemma 3.5 is now proved in `Entrance/Robust/FiniteVariance.lean` from the
conditioned-transition Brownian-meander estimates. The deterministic
polynomial-to-exponential comparison on the long-horizon scale is proved in
`Analysis/Asymptotics/Power/PolynomialExponential.lean`. The remaining restart and
BRW-tail gaps are tracked in [`PROOF_REVIEW.md`](../PROOF_REVIEW.md) and
[`FORMALIZATION_CHECKLIST.md`](FORMALIZATION_CHECKLIST.md).

## Corrections to the block-scale interpretation

The implementation defines

```text
stableBlockLength α ν c a n = ⌊c · κν(a n)⌋₊
κν(u) = u^α / L*ν(u)
```

so the slowly varying factor is present in the block length.

The general ratio-limit interface, product and reciprocal rules, and the monotone Potter bound are in `Analysis/Asymptotics/RegularVariation/Basic.lean`; compact-uniform convergence and sequential inverses are in the regular-variation directory. A compact-uniform theorem states its eventual-monotonicity hypothesis explicitly. The generic inverse for `u²/V(u)` uses monotonicity of `V` and does not require monotonicity of the quotient. `Norming/Asymptotics/Inverse.lean` applies this result to truncated second moments and stable floor blocks. Integral Karamata estimates are grouped in `Analysis/Asymptotics/RegularVariation/Integral/Basic.lean` and `Integral/Tail.lean`. The theorem `stableScaleTime_isRegularlyVaryingAtTop` is in `Probability/Distributions/Stable/Attraction/Norming/Basic.lean`. The truncated-moment theorem applies Karamata to `Tν(√t)` and proves `Hν(u)/(u²Tν(u)) → α/(2−α)` for a regularly varying two-sided tail. Consequently, `stableSlowVariation_isSlowlyVarying_of_regularlyVaryingTail` establishes slow variation of `L*ν` under that tail hypothesis. The inverse cosine-kernel work and the probability-facing Tauberian bridge prove the defect-to-tail implication for `0<α<2`, including nonmonotone Potter control, the kernel integral limit, transfer from the symmetrized law, and the truncated-moment ratio. The infinite-variance `α=2` normal-attraction implication and path-level stable FCLT are also formalized. The terminal-left source path now has its exact M₂ rate and the assembled M₃/M path-class interfaces.

The code parameter `aₙ` is the corridor scale; the symbol `α` is the stable index. The separate norming sequence `b` compares block lengths with the horizon. The finite relative-time partition and rate sums are formalized for both the current step-path convention and Mogul'skii's Theorem 3 terminal-index convention.

## The inverse norming function

`κν(u) = u ^ α / L*ν(u)` — the function `B*` of (4), whose asymptotic inverse is the norming `B`, and whose regular variation is used in (43) — is `stableScaleTime` in `Distributions/Stable/Attraction/Norming/Basic.lean`. The theorem `stableRateNormalization_eq_natCast_div_stableScaleTime` expresses `λ n = n / κν(aₙ)`.

The formal block length uses corridor scale `aₙ` and includes `L*ν(aₙ)` in its denominator. Under `0 < α ≤ 2`, slow variation of `L*ν`, divergence of `B`, and the inverse ratio `κν(Bₙ)/n→1`, `ProbabilityTheory.tendsto_floorBlock_normalization_div_scale` proves `B_{⌊c κν(aₙ)⌋₊}/aₙ → c^(1/α)`. The normal-domain theorem supplies the α=2 slow-variation and norming hypotheses, including infinite variance. Both discrete endpoint conventions consume the resulting variable-block estimates; the source convention shortens only the last block by one increment exactly.

## Finite-prefix API

The project uses Mathlib's Fin.partialSum as the canonical cumulative-sum operator. The former project definitions blockPartialSums and finiteIncrementSums have been removed. The pinned Mathlib version has no `Fin.partialSum_differences` theorem, so Algebra/BigOperators/PartialSum.lean proves the generic telescope identity used by process and block-path results. Variable-length IID coordinate-block independence lives in `Probability/Sequence/IID/Blocks/Consecutive.lean`; random-walk block sums are measurable images in `Probability/Process/RandomWalk/Path/Block/Law/Basic.lean`.
