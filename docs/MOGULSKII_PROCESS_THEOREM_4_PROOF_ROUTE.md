# Mogul'skii Theorem 4: source-faithful formalization route

Current checkpoint (2026-12-03): Theorem 4 is proved for the original general
relative M class, with matching inner/outer rates and unique positive common
energy, in `HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction`.
The finite-union entry is `IsLevyProcess.finiteCorridorUnion_rate`. The native
step-corridor, centered, uniform endpoint and source-representation components
remain available. Earlier checkpoint sections below are historical; the latest
section gives the completed source statement and assumption audit.

## Source statement

This note follows Section 5 of A. A. Mogul'skii, *Small Deviations in the
Sample Function Space* (Russian original, *Theory of Probability and Its
Applications* 19:4 (1974), 755--765; English translation, 19:4 (1975),
726--736, [DOI 10.1137/1119081](https://doi.org/10.1137/1119081)). Theorem 4
assumes a homogeneous process `ξ(t)`, `t ≥ 0`, with independent increments,
almost-surely right-continuous paths, and the stable domain-of-attraction
condition

```text
P(ξ(n) < x B(n)) → Fα(x),       0 < α ≤ 2,
0 < Fα(0) < 1,
B*(B(n)) / n → 1,
```

Write `ν = Law(ξ(1))`; homogeneity and independent increments identify the law
of `ξ(n)` with the sum of `n` independent variables of law `ν`. The article
assumes `E[ξ(t)] = 0` whenever this expectation exists and, at `α = 1`, also
requires the uncentered-attraction centering condition
`∫_ℝ sin(z / B(n)) ν(dz) = o(1/n)` (equivalently, multiplying this integral
by `n` gives a limit of zero; introduction, p. 755). Here `B*(u) = u^α / L*(u)` and
`L*(u) = u^(α-2) ∫_{[-u,u]} z² ν(dz)`. For
`x(n) → ∞` with `x(n) / B(n) → 0`, the process path is
`s_n(t) = ξ(nt) / x(n)`, with the terminal value taken as the left limit. The
conclusion for every `G ∈ 𝔐` is

```text
log P(s_n ∈ G)  ~  C Hα(G) n x(n)^(-α) L*(x(n)),
```

where `C < 0` is the constant from Theorem 1. In the proof, Theorem 4 is
reduced to the stable-process tube estimate of Lemma 1 and then to the same
geometric proof used for Theorem 1.

The article's pinned tube is
\[
I_c^b = \{f\in D(0,1): f(0)=0,\ \inf_{0\le t\le1} f(t)>c,\
                         \sup_{0\le t\le1} f(t)<b\}.
\]
Thus `a⁻¹ I¹₋₁` is the set of paths starting at zero and staying strictly
between `-a⁻¹` and `a⁻¹`; the terminal value in `D(0,1)` is the left limit.

## Existing Lean interfaces

- `Probability/Process/Levy/Basic.lean` defines `IsLevyProcess` and proves
  closure under continuous measurable additive state maps and continuous
  additive time changes. Thus `t ↦ ξ(nt) / B(n)` has the required process
  structure once the source process has been packaged as an `IsLevyProcess`.
- `Probability/Process/StationaryIncrements/Basic.lean` proves that a
  zero-start process with stationary increments satisfies
  `Law(X(s+t) - X(s)) = Law(X(t))` for every `s,t ≥ 0`. The same layer now
  supplies the increment-to-marginal identity used by path-law convergence.
- `Probability/Process/Levy/MarginalLaws.lean` proves that every fixed-time
  marginal of a real-valued Lévy process is infinitely divisible: for every
  `n ≥ 1`, `Law(X(t))` is the `n`-fold convolution of the common law of `n`
  equal-length stationary increments. This places the process marginals in
  the measure-level framework used by the Lévy--Khintchine semigroup API.
- `Probability/Process/Levy/DomainOfAttraction/IntegerTime.lean` transfers a
  scalar domain-of-attraction limit of the time-one marginal to the process at
  integer times. If `ν = Law(X(1))` and the normalized i.i.d. sums of law `ν`
  converge to `μ`, then the same centered and normalized `X(n)` converges to
  `μ`. The underlying exact equality between `Law(X(n))` and the canonical
  i.i.d. sum law is in `Levy/MarginalLaws.lean`.
- `Probability/Process/Levy/DomainOfAttraction/RealTime.lean` derives all
  normalized real-time marginals from raw scalar stable attraction.
  `DomainOfAttraction/PathLaw.lean` now derives actual J₁ tightness and path-law
  convergence for `0<α≤2`, with the original index-one sine condition and a
  specified strictly stable target. Gaussian and non-Gaussian cases use one
  shared continuous-time assembly. No target-tightness or moment premise is
  added. Source right-continuity-to-càdlàg packaging remains open.
- `Probability/Process/Levy/PathLaw/UnitInterval.lean` constructs the law of
  `t ↦ X(Tt)` on `CadlagPath unitInterval ℝ`, identifies every finite
  evaluation law, identifies the unit-interval law of `t ↦ X(Tt)` with the
  horizon-`T` law, and proves that spatial scaling by `q` pushes this law
  forward by `f ↦ qf`. These are the path-law interfaces needed for the
  normalized process in equation (38).
- `Probability/Process/Levy/PathLaw/Corridor.lean` identifies the path-law
  probability of a zero-start open corridor with the original process's
  complete-segment corridor probability, and also handles a corridor with an
  open terminal window. These are path-representation identities needed when
  equation (38) is applied to tube events. The same module now transfers weak
  path-law convergence to open/closed corridor probability bounds, also for a
  converging positive spatial factor. Its exact probability-convergence entry
  requires zero limiting mass on the closed-minus-open corridor boundary.
  This boundary property and the process weak convergence remain obligations;
  neither follows merely from the event representation.
- `Probability/Process/Stable/PathLaw/SelfSimilarity.lean` identifies stable
  unit-interval path laws from their rational-coordinate laws and proves the
  stable time-space identity
  \(\mathcal L((r^{-1/\alpha}X_{rt})_{0\le t\le1})=
  \mathcal L((X_t)_{0\le t\le1})\). This supplies the stable-process scaling
  at the path-law level; it does not establish equation (38)'s convergence of
  the rescaled source processes.
- `Probability/Process/Levy/PathLaw/Convergence.lean` proves that tightness of
  a family of unit-interval Lévy path laws and convergence of every interval
  increment law imply weak convergence of the path laws. It uses
  `Probability.Process.IndepIncrements.Convergence` to assemble the finite-grid
  position limits and the generic tightness-plus-finite-grid theorem to
  identify the path-space limit. Its Lévy-process corollary derives the
  increment limits from convergence of every rescaled one-time marginal, using
  stationary increments and the zero-start property. This completes the
  path-level assembly once tightness and the rescaled marginal limits have
  been supplied.
- `Probability/Distributions/InfinitelyDivisible/LevyKhintchine/Semigroup/Convergence.lean`
  proves that pointwise convergence of the exponents of a sequence of
  convolution semigroups implies weak convergence of each fixed positive-time
  member, using `ProbabilityMeasure.tendsto_iff_tendsto_charFun`. This gives a
  reusable route from exponent limits to the marginal inputs above; obtaining
  those exponent limits from Theorem 4's scalar domain-of-attraction
  assumption remains a separate obligation.
- `Probability/Process/Levy/PathContinuity.lean` proves
  `IsLevyProcess.ae_leftLim_eq_eval`: a càdlàg Lévy process has no jump at
  any fixed positive time, almost surely. At time `1`, this identifies the
  value-at-1 path law with Mogul'skii's terminal-left convention in Theorem 4,
  Section 5.
- `Probability/Process/Stable/PathLaw/UnitInterval.lean` and the stable
  process escape-rate modules provide the limiting stable path law and its
  range-tube rate input. `Probability/Process/Stable/SmallDeviation/EscapeRate/PathLaw/Transfer.lean`
  transfers Mogul'skii's Lemma 1(II) centered-corridor rate to that path law:
  the probability of `stableProcessCenteredCorridor(a)` has the same
  logarithmic rate as the process event `I^a_{-a}`.
- `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Scale/SlowMultiplier.lean`
  now formalizes the rounded regular-variation ratio in equation (43): for
  a slowly increasing multiplier $a_n$ compatible with the smaller path scale,
  $\lfloor B^*(a_nx_n)\rfloor/(a_n^\alpha B^*(x_n))\to1$. This proves the
  floor step from regular variation and $B^*(a_nx_n)\to\infty$; it does not
  supply the preceding fixed-tube probability comparison.
- `Probability/Process/Levy/DomainOfAttraction/Corridor/LogarithmicRate.lean`
  now proves the actual slow source-process block log-rate at the exact
  horizon in (44), together with a logarithmic comparison at that horizon
  and the scale relation (43).
  The obsolete stable-reference-only support has been removed; its direct
  argument is retained under `LiteratureProofTest/Mogulskii1974/CenteredCorridorRate.lean`.
- `Probability/Distributions/Stable/Attraction/Norming/Asymptotics/SmallScale.lean`
  owns the Potter proof of `κ(xₙ)/n→0` under `Bₙ→∞`, `κ(Bₙ)/n→1`,
  `xₙ→∞`, `xₙ/Bₙ→0` and slow variation. Discrete and continuous callers
  use this one proof, without full-prefix positivity.
- The deterministic corridor comparisons and the finite-partition extension
  for Theorem 1 are already formalized under
  `Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Rate/`.

## The proof in the article

Mogul'skii states that the proof of Theorem 4 is “almost verbatim” the proof
of Theorem 1. The proof on Russian-original pages 762--763 (English
translation, pp. 733--734) proceeds through equations (38)--(44):

1. **Fixed-tube transfer, equation (38).** For each fixed `a > 0`, functional
   convergence of `t ↦ ξ(nt)/B(n)` to the strictly stable process transfers
   the probability of the fixed tube `a⁻¹ I¹₋₁`. Written in terms of
   `s_n(t) = ξ(nt)/x(n)`, this gives the probability comparison for
   `s_n ∈ a⁻¹ B(n) x(n)⁻¹ I¹₋₁`.
2. **Change the observation horizon, equations (39)--(41).** For a sequence
   `y(n) → ∞`, the article compares that tube event with the same process
   observed for `⌊y(n)⌋` units of time. It then sets
   `y(n) = ⌊B*(a x(n))⌋`. The asymptotic-inverse relation gives
   `B(⌊B*(a x(n))⌋)/(a x(n)) → 1`, yielding the fixed-scale stable tube
   comparison.
3. **Slowly increase `a`, equations (42)--(44).** Choose `a(n) → ∞` slowly
   enough that the preceding eventual comparisons remain valid. Lemma 1(I)
   gives the range-tube rate, and Lemma 1(II) transfers the same constant to
   the centered corridor `I^1₋₁` used in equation (44). The rounded
   regular-variation factor in equation (43) is supplied by
   `exists_tendsto_slowStableScaleTime_floor_scaleTime_ratio`, and the proof-support
   lemma `exists_tendsto_slowMultiplier_centeredCorridorLogRatio_of_escapeRate`
   combines these limits for the stable path contribution to equation (44). The full
   probability comparison in equation (42) remains to be assembled with
   these scale identities to obtain the exponent
   `n x(n)⁻α L*(x(n))` and the constant `C`.
4. **Extend from the tube to `G ∈ 𝔐`.** The article finishes by reusing the
   proof of Theorem 1. The finite partition, inner and outer tube comparisons,
   and the functional `Hα` are the same deterministic argument as there.

Accordingly, a separate nonstable block-concatenation or one-block squeeze is
not part of this proof route. Equation (38) is the process-level convergence
input; the rest is the scaling comparison in equations (39)--(44) and the
reuse of Theorem 1.

## Process-convergence input and literature

The introduction invokes a known functional limit theorem for normalized
process paths (equation (6)) and cites I. I. Gikhman and A. V. Skorokhod,
*Theory of Random Processes*, Vol. I (1972), and Yu. V. Prokhorov,
“Convergence of Random Processes and Limit Theorems in Probability Theory,”
*Theory of Probability and Its Applications* 1 (1956), 177--238. In Section 5,
equation (38) uses precisely this kind of process convergence for the
rescaled Lévy processes.

A modern general criterion suitable for formalization is Jacod and Shiryaev,
*Limit Theorems for Stochastic Processes*, 2nd ed. (2003), Chapter VII,
Section 3.a, Corollary 3.6, p. 415. It states that for zero-start real Lévy
processes, weak convergence of the marginal at one positive time is
equivalent to weak convergence of the process laws on `D([0,∞), ℝ)`. The
statement is reproduced as Theorem B.8 in Broutin, Duquesne, and Wang,
“Limits of Multiplicative Inhomogeneous Random Graphs and Lévy Trees: Limit
Theorems,” *Probability Theory and Related Fields* 181 (2021), 865--973.
See the [Springer record for Jacod--Shiryaev](https://link.springer.com/book/10.1007/978-3-662-05265-5)
and [Theorem B.8 in Broutin--Duquesne--Wang](https://perso.lpsm.paris/~tduquesne/Documents/Broutin_Duquesne_Wang_Limits_Mult_graphs_PTRF_2021.pdf).

For Mogul'skii's Theorem 4, apply this criterion to
`Zⁿ(t) = ξ(nt)/B(n)`: the process closure results give the Lévy hypotheses,
and the theorem's scalar convergence at time `1` gives `Zⁿ(1) ⇒ Fα`. The
resulting process limit is identified with the strictly stable Lévy process
by its increment laws. Restriction from
`[0,∞)` to `[0,1]` requires the usual continuity-at-the-terminal-time
argument; the fixed-time no-jump result above supplies that condition once
the process in Theorem 4 has been given a càdlàg version.

## Remaining formalization work, in source order

1. **Package the source process (open).** Theorem 4 assumes almost-sure
   right continuity. The current `IsLevyProcess` requires càdlàg paths.
   Right-continuous coordinatewise modifications are now proved
   indistinguishable, and càdlàg regularity transfers through such a
   modification. Existence of the modification from the original homogeneous
   independent-increment hypotheses is still needed; native martingale/
   quasimartingale modification theorems cannot be used without proving their
   corresponding premises. Continuous-time Ottaviani already needs only
   right continuity.
2. **Functional limit under the càdlàg model (proved).** Raw scalar stable
   attraction gives actual J₁ tightness and convergence of normalized path
   laws for `0<α≤2`; source sine centering is retained at index one. The
   Gaussian endpoint uses normal-domain truncated profiles and limit-variance
   standardization, without finite increment variance or full-prefix norming
   positivity. The target is a specified strictly stable process.
3. **Probability transfer and scales (partially proved).**
   `Levy/DomainOfAttraction/Corridor/FixedWidth` proves all-width open/closed
   bounds and exact convergence outside a proved countable exceptional set
   of widths. `Corridor/InverseTime` derives slow variation, the rounded
   inverse limit `B(⌊κ(a xₙ)⌋)/xₙ→a`, and the corresponding open/closed
   corridor probability bounds from the explicitly stated source inverse
   relation `κ(Bₙ)/n→1`. No zero boundary mass is assumed. These are the
   probability inequalities underlying (39)--(41), not yet (41)'s full
   logarithmic equivalence. The original prefix representation with
   `⌊y(n)⌋≤n`, its use of smallness, and the slow probability diagonal (42)
   still need assembly. The rounded regular-variation factor (43) and stable
   escape-rate contribution to (44) are already available; their combination
   with the source probability comparison remains open. Exact convergence
   at every stable width is not being claimed.
4. **Reuse Theorem 1's geometric proof.** Apply the existing finite-partition
   and inner/outer corridor argument to extend the tube estimate to every
   `G ∈ 𝔐` and recover `Hα(G)`. Keep this proof structurally aligned with the
   statement in Section 5 that Theorem 4 repeats the proof of Theorem 1.

## Status

Theorem 4 is **not implemented**. Scalar attraction now gives every fixed
real-time marginal of an already càdlàg Lévy process, with the stable scaling
and diverging norming derived. Full unit-interval path-law convergence is
proved conditional on J₁ tightness of its own normalized path laws and a
specified stable Lévy target. No marginal limit is counted as functional
convergence. The next substantive gap is this continuous-time J₁ tightness;
the remaining process packaging, stable corridor boundary argument, equations
(39)--(44), and final path-class extension are still explicit. The generic
moving-corridor probability transfer is available. The rejected separate
nonstable small-deviation block-squeeze route is not used.


## 2026-12-02 source and probability-transfer audit

The scan was rechecked at printed pp. 755--756, 762, 764--765. **Correction to
an earlier audit:** the process paragraph on p. 764 states `0 < α ≤ 2`, and
Theorem 4 on p. 765 does not remove the Gaussian endpoint. Earlier versions of
this note and the theorem-entry header incorrectly excluded it. The current
Tauberian short-block tools cover `α<2`; the Gaussian process case remains an
explicit obligation.

The index-one introduction condition is `β_n = o(1/n)`, not just `β_n → 0`;
the factor `n` is essential. Section 5 points back to the introduction for the
conditions on (45). For the general Lean predicate `IsAlphaStable`, this sine
condition is not treated as an automatic consequence of uncentered scalar
attraction. The current source adapters retain it explicitly at index one.
The right-continuity versus càdlàg-version issue also remains.

The new transfer results are conditional on actual path-law convergence, not
on a newly packaged small-deviation or tightness assumption. A required
regression uses the zero-start continuous paths `f_c(t)=ct`, `0<c<1`:
`δ_{f_c} ⇒ δ_{f_1}` as `c→1`, but their `(-1,1)` open-corridor masses are
one and the limiting open-corridor mass is zero. The limiting closed-minus-open
mass is one. Thus fixed-time no-jump alone does not establish the boundary
input. This is not a counterexample for the stable limiting process, whose
additional structure must still be used.

Ownership: deterministic corridor scaling belongs in
`Topology/Cadlag/Skorokhod/Corridor/Scaling.lean`; the endpoint-window scaling
proof now invokes it rather than repeating the margin argument. General
weak-law probability transfer belongs at `ConvergenceInDistribution/CadlagPath`;
Lévy process-event identities and specializations remain at `Levy/PathLaw`.
No new source-specific public theorem or compatibility alias is introduced.


### Verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-process-transfer-final` passed all 12,177 production build tasks,
171 required Lean regressions, 67 tooling tests, the visualizer manifests,
reviewed axiom reports, import boundaries and native Mathlib style. The seven
new public declarations have exact entries in the central test registry; the
zero-start continuous boundary example is checked in the same required test.
The run took 458.72s wall time and 888.13s summed child CPU time (production build
190.31s; required regressions 232.56s). A preliminary invocation was stopped while
removing the redundant eventual-positivity hypothesis; no result from that
incomplete invocation is used as verification.

The independent advisory command `python3 scripts/check.py --scope literature
--output-dir .lake/mogulskii-process-transfer-literature` passed all ten
preserved proofs (90.05s total wall time). Toolchain:
`leanprover/lean4:v4.36.0-rc2`; pinned Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency pin, axiom allowlist,
proof obligation, thesis source or PDF was changed.


## Real-time marginal reduction (2026-12-02)

Let `ν=Law(X₁)` and suppose `Sₙ/Bₙ ⇒ μ`, where `μ` is nondegenerate
`α`-stable. The marginal theorem allows `0<α≤2`, including the Gaussian
endpoint that is also allowed in Mogul'skii's Section 5. Centering is exactly zero;
the existing arbitrary-centered integer-time result is retained because it
has a strictly different scope, rather than replaced by an uncentered wrapper.
No moment, additional tail regular variation, monotonicity or explicit norming
ratio is assumed. The existing `IsInDomainOfAttractionAlong.tendsto_scale_atTop`
and `.tendsto_norming_ratio` derive

```text
Bₙ → ∞,     B_{⌊nt⌋}/Bₙ → t^(1/α),        t > 0.
```

The existing general block-endpoint attraction theorem and exact Lévy skeleton
law give `X(⌊nt⌋)/Bₙ ⇒ t^(1/α)Z`. The remaining duration lies in `[0,1]`.
For almost every càdlàg path, Mathlib's compact-image bound gives finite
`C(ω)` controlling `|X(s,ω)|` on any bounded time interval. Consequently
`aₙ X(dₙ)→0` almost surely for bounded deterministic `dₙ` and `aₙ→0`.
For shifted increments, stationarity transfers the law of
`X(sₙ+dₙ)−X(sₙ)` to that of `X(dₙ)−X(0)`, hence their scaled values tend to
zero **in probability**. Almost-sure convergence of increments starting at
unbounded times is not claimed. Native Slutsky then completes the real-time
marginal limit, with `t=0` proved separately.

Reusable owners are `Process.Path.Cadlag` for compact-time scaling and
`HasStationaryIncrements` for bounded-duration increment/weak-limit transfer.
The former needs no finite measure or observation measurability; the latter's
in-probability result in a second-countable real normed space needs a finite
measure and measurable coordinates, but neither independent increments nor
zero start. A required regression applies
it to `X(t,ω)=ω+tω` for every finite measure on the slope: the increments can
be perfectly correlated and the initial state is random and nonzero.

The path-law entry uses the canonical laws
`(h.unitIntervalPathLaw n).map (scalePath Bₙ⁻¹)`, identified with the existing
scaled Lévy process law by `unitIntervalPathLaw_smul`. Stable marginal laws
come from `HasStableClockIncrements.increment_hasLaw`, and finite-grid and
path-law assembly reuse `Levy.PathLaw.Convergence`. The only extra convergence
input there is J₁ tightness of these very path laws; it is not silently
substituted by discrete skeleton tightness, marginal tightness, or a stable
small-deviation estimate. The explicit open-corridor boundary counterexample
from the preceding stage remains in the required regression suite.

The reference audit used Jacod--Shiryaev (2003), VII.3, Corollary 3.6, p. 415,
as reproduced in Broutin--Duquesne--Wang (2021), Appendix B.2, Theorem B.8,
printed p. 966 (verified in the published author copy):
[author copy](https://perso.lpsm.paris/~tduquesne/Documents/Broutin_Duquesne_Wang_Limits_Mult_graphs_PTRF_2021.pdf).
That unconditional Lévy convergence criterion is not claimed to have been
fully formalized: deriving continuous-time J₁ tightness is still outstanding.


### Real-time reduction verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-realtime-attraction-full` passed all 12,185 production tasks,
172 required Lean regressions, 67 tooling tests, visualizer manifests, exact
reviewed axiom reports, import boundaries and Mathlib style. The five new
public results have reviewed central registry entries. The required test also
checks the random affine process without an independent-increment or moment
hypothesis; the preceding open-corridor boundary counterexample remains covered.
Total wall time: 264.27s; summed child CPU: 453.88s (production build 12.24s,
required regressions 211.18s).

Separate `python3 scripts/check.py --scope literature --output-dir
.lake/mogulskii-realtime-attraction-literature` passed all ten preserved proofs
in 60.18s total wall time. The toolchain remains `leanprover/lean4:v4.36.0-rc2`
and Mathlib remains `26573066084e6e2aa8526ea358bc43b66d96f970`.
No dependency pin, axiom allowance, thesis source, PDF or `main` was changed.

## Moment-free maximal bounds and observation times (2026-12-02)

The pinned Mathlib independence APIs and this repository's finite-observation
path independence were reviewed before adding a maximum inequality. The
existing stable random-walk tightness proof uses truncated second moments and
centering. It cannot be applied unchanged to all times of a Lévy process.
Dudley, *Uniform Central Limit Theorems* (1999), §1.3, 1.3.15, printed p. 17,
DOI:10.1017/CBO9780511665622, provides the first-crossing argument needed here:
[publisher sample](https://assets.cambridge.org/97805214/61023/sample/9780521461023wsn01.pdf).
The source uses one positive threshold and a divided bound; the implementation
proves a strict-threshold, two-parameter weighted form with no division.

For any finite ordered family `Yᵢ` in a normed additive commutative group and
terminal variable `Z`, the independent past/remainder condition

```text
(Yⱼ)_{j≤i} independent of Z−Yᵢ,
q ≤ P(‖Z−Yᵢ‖≤b),
```

implies `q P(∃i, a+b<‖Yᵢ‖) ≤ P(a<‖Z‖)`. Both coordinate families are only
assumed almost everywhere measurable, and the norm/subtraction are Borel
measurable. The measure need not carry an `IsProbabilityMeasure` instance;
no finiteness, moment, symmetry, identical-law or initial-value hypothesis is
added. The proof uses first-crossing cells, their disjointness, native
`IndepFun.measure_inter_preimage_eq_mul`, and `measure_iUnion₀`.

`HasIndepIncrements.measure_finiteMaximum_mul_le` obtains the required
past/remainder independence from the already implemented
`indepFun_adjacentPaths_finiteDimensional`. Its countable version uses native
`Directed.measure_iUnion` over finite subsets. The càdlàg version chooses a
countable dense set **including the terminal time**, and invokes the existing
`IsCadlag.range_subset_of_dense` on closed balls. An explicit affine clock
then gives the physical-time statement, including zero interval length:

```text
q P(∃t∈[s,s+T], a+b<|X(t)−X(s)|)
    ≤ P(a<|X(s+T)−X(s)|),
provided q ≤ P(|X(s+T)−X(t)|≤b) for every t∈[s,s+T].
```

No strong Markov theorem or random-time increment identity is used. In
particular, a jump at the terminal endpoint must not be lost when replacing
all times by dense observations. The regression contains a càdlàg path equal
to zero before the terminal time and equal to two at that time.

The reusable finite-family theorem is owned by `Sequence.Maximal.Ottaviani`;
the process results belong to `Process.IndepIncrements.Maximal`. They are
complete model-independent inequalities and therefore are not placed under
`Lemmas/`. First-crossing sets are local proof objects, not public definitions.
There is one finite-family proof, one process specialization, and successive
countable/continuous extensions, rather than parallel first-crossing proofs.
The pinned native interfaces checked were Mathlib's independent increments,
independent preimage factorization, null-measurable disjoint unions and directed
measure continuity, at revision `26573066084e6e2aa8526ea358bc43b66d96f970`.

The existing deterministic bounded-time scaling theorem now derives from a
pathwise stronger version: times `tᵢ(ω)` may be arbitrary functions, with an
almost-sure, path-dependent finite bound valid eventually. For every almost
surely càdlàg path and deterministic factors `aᵢ→0`,
`aᵢ • X(tᵢ(ω),ω)→0` almost surely. Neither observation measurability, a stopping
time, finite measure nor moments are needed for this pathwise statement.
This does **not** identify the law of an increment after a random time:
stationarity transfers laws at deterministic starts, not at an arbitrary
random start selected using future values.

### Exact remaining tightness obligation

These results do not eliminate the tightness premise from
`tendsto_normalizedPathLaw_of_stable_attraction_of_tight`. For
`Xₙ(t)=X(nt)/Bₙ`, fixed-time marginal convergence is already established.
The maximal-bound stage left uniform short-duration bounds and the
probabilities of oscillation partitions as separate obligations. The following
short-time stage proves the former for `α≠1`; the latter still needs to be
connected to
`isTightMeasureSet_range_of_eventually_compactRange_and_oscillationPartitions`.
At the maximal-bound stage, the remainder lower bound `q` in Ottaviani's
inequality had not yet been deduced uniformly from scalar attraction; the
short-time stage below closes this step for `α≠1`. The general inequality
retains its explicit remainder input; the attraction application derives it. No
conditional version of the target has been renamed unconditional.

Bounded physical durations and durations of order `nδ` are different: the
pathwise bounded-time result alone does not handle the latter uniformly in
`n`. Nor does vanishing uniform distance to an integer skeleton follow in a
jump-stable limit: moving a nonvanishing jump to the grid endpoint can leave
nonvanishing uniform error. Any skeleton comparison must use legitimate J₁
time changes. Stable corridor boundary nullity and the subsequent scale
assembly remain separate open obligations.

### Maximal-bound verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-ottaviani-verified` passed 12,193 production tasks, 173 required
Lean regressions, 67 tooling tests, visualizer checks, reviewed axiom reports,
import boundaries and Mathlib style. The six new public results have exact
central-registry entries; all use only `propext`, `Classical.choice` and
`Quot.sound`. Regressions cover the terminal jump, the empty observation family,
a zero-length physical interval, and non-stopping random observation times with
a path-dependent bound under an arbitrary measure. The existing deterministic
scaling and real-time attraction regressions also passed unchanged.

Total wall time: 242.54s; summed child CPU:
425.09s (production build
6.07s; required regressions
199.34s). Earlier interrupted/failed preliminary
runs are retained under `.lake/mogulskii-ottaviani-{full,final}`; the completed
`verified` run is the evidence cited here.

Separate `python3 scripts/check.py --scope literature --output-dir
.lake/mogulskii-ottaviani-literature` passed all ten preserved proofs in
47.23s total wall time. Toolchain:
`leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency pin, axiom
allowance, thesis source, PDF or `main` was changed.

## Uniform short physical durations from scalar attraction (2026-12-02)

At commit `6b5be67b`, these statements covered `0<α<2`, **excluding `α=1`**.
The quantitative stage below includes index one with its explicit source
sine-centering condition. The inputs at the earlier stage were the
original uncentered scalar attraction, a nondegenerate stable limit, and the
Lévy-process hypotheses. No tail regular variation, inverse-norming identity,
mean, finite variance, positive exponential moment, or path tightness is added.
For every `ε,η>0`, the proved statements give some `δ>0` and `N` such that
for every `n≥N`, every deterministic start `s≥0` and every `0≤d≤δn`,

```text
P(ε ≤ |X(s+d)−X(s)|/Bₙ) ≤ η,
P(∃t∈[s,s+d], εBₙ < |X(t)−X(s)|) ≤ η.
```

These are uniform over physical times, not just a fixed scaled time, integer
time, or a duration bounded independently of `n`.

### Reused norming and discrete-block owners

`IsInDomainOfAttractionAlong.exists_source_stable_norming` in
`Stable/Attraction/Norming/Rescaling/Mogulskii.lean` already supplies an
inverse-compatible norming `Aₙ` and `Bₙ/Aₙ→k>0`, with consistently rescaled
stable limit. No second construction was added. The existing Tauberian result
`isRegularlyVarying_twoSidedTail` supplies the tail hypothesis required by
`Tightness.BlockTail`. For `α>1`, the existing
`integrable_id_of_twoSidedTail_regularlyVarying` and
`integral_eq_zero_of_index_gt_one` give integrability and zero mean; these are
derived facts, not new assumptions. For `α<1`, the existing capped first-moment
bound directly controls the truncation bias.

The adapter `RandomWalk.FunctionalLimit.Stable.exists_eventually_shortBlock_bound_of_attraction`
chooses a sufficiently small block fraction, invokes those existing block
bounds, and compares `εBₙ` with `(εk/2)Aₙ` eventually. It gives
`P(max_{1≤j≤⌊δn⌋}|Sⱼ|≥εBₙ)≤η` without reproducing the truncation proof.
It belongs outside `Lemmas/` as a reusable random-walk consequence of scalar
attraction. Its scalar assumptions and the exclusion of index one are explicit.

### Deterministic-duration uniformity and continuous maxima

`HasStationaryIncrements.eventually_uniform_measure_smul_increment_le`
strengthens the existing bounded-duration remainder theorem to an eventual
bound simultaneous in all deterministic starts and durations `d≤T`. The proof
selects deterministic witnesses if uniformity fails and applies the already
proved sequence result. Like that result, it uses a second-countable real
normed state space, stationary increments, almost-sure càdlàg paths, measurable
coordinates and a finite ambient measure; there is no independence, moment or
zero-start input. It does not select random times depending on
`ω` or infer a strong Markov property.

`IsLevyProcess.exists_eventually_uniform_shortIncrement_bound_of_attraction`
uses the integer-time marginal identity for `i=⌊d⌋`, the discrete maximum bound,
and the preceding result for the remainder `d−⌊d⌋≤1`. The integer `i=0` is
handled by the almost-sure zero starting value. The remainder estimate is
uniform in the integer start; no union over `O(n)` remainders is taken.

Finally `exists_eventually_uniform_shortMaximum_bound_of_attraction` applies
the existing continuous-time Ottaviani inequality with thresholds `εBₙ/2`.
The new short-increment bound makes every terminal remainder small with
probability at least `1/2`. Thus the maximum probability is at most twice the
terminal-increment tail probability. This removes the previously unproved
uniform remainder probability **from this maximal-bound application**; the
general Ottaviani inequality correctly retains it as a general premise.

### Generic state-space audit

Pinned Mathlib's `HasIndepIncrements` and its monotone time change impose no
real-state restriction; `IsCadlag.range_subset_of_dense` is likewise generic.
The earlier restriction came from this repository's finite block-vector and
coordinate-projection chain. That chain is now generalized in place to an
additive commutative group with measurable subtraction. Its finite sums are
measurable because addition is `x−(0−y)`; a local instance derives measurable
addition instead of requiring a redundant public hypothesis.

The finite/countable/càdlàg/physical-interval maximal interfaces now accept a
normed additive commutative group with measurable subtraction and measurable
open sets (`OpensMeasurableSpace`, weakened from `BorelSpace`). No real scalar
space, state-space separability or completeness is required. The unchanged
real callers instantiate these general statements; there are no real-only
copies or old-name aliases. Only local algebra changed (`ring` to `abel`, norms
instead of absolute values). The required regression explicitly instantiates
the physical-time statement at this generic type, without a separate
`MeasurableAdd₂` instance. The genuine topological assumptions on the **time**
domain of the dense-observation extension remain separate.

### Remaining boundary of the result

The full normalized-path convergence theorem still takes J₁ tightness.
Continuous-time oscillation partitions and endpoint control have not yet been
assembled from the new maximal estimates. In particular, a bound `≤η` for a
chosen `δ(η)` cannot simply be union-bounded over `1/δ` windows to give the
needed two-excursion estimate; the dependence between these parameters matters.
The discrete source estimates retain their quantitative `O(δ)` cost, which is
the next candidate for the continuous oscillation argument.

At that stage, index one remained a proof gap, not a claim that functional
convergence fails there. The quantitative stage below resolves the source case
by retaining and transferring its original sine-centering condition. Deriving
a bounded drift from more general scalar attraction is a possible strengthening,
but is not needed for this source step and is not pursued in this stage. Stable
corridor boundary nullity and final scale assembly remain open.

### Short-time and generic-state verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-shorttime-full` passed 12,197 production tasks, 173 required
Lean regressions, 67 tooling tests, visualizers, all reviewed axiom reports,
import boundaries and Mathlib style. Four new public declarations are recorded
in the existing central-registry entry for `Levy/StableAttraction.lean`; all
use only `propext`, `Classical.choice` and `Quot.sound`. The generic-state
maximum regression uses no scalar/vector-space structure, complete/separable
state topology or measurable-addition instance. Existing real-valued callers
and their axiom reports also passed.

Total wall time: 254.95s; summed child CPU:
442.37s (production build
52.71s; required regressions
169.13s). Separate
`python3 scripts/check.py --scope literature --output-dir
.lake/mogulskii-shorttime-literature` passed all ten preserved proofs in
50.76s total wall time. Toolchain:
`leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency pin, axiom
allowance, thesis source, PDF or `main` changed.

## Source-route comparison and quantitative closure (2026-12-02)

### Primary-source check before choosing the next step

The original scan was visually rechecked on printed pp. 755--756 and 764--765.
Page 756, (6), invokes functional convergence on Skorokhod path space for
continuity sets and cites Gikhman--Skorokhod (1972), Vol. I, and Prokhorov
(1956). Theorem 4, p. 765, says to repeat the proof of Theorem 1. Thus the
source route is still (functional convergence) → (38) → (39)--(44) → the
existing path-class argument. We are filling the functional-convergence
input, not replacing the small-deviation argument by a nonstable block squeeze.

The modern comparison statement was also visually rechecked in the published
Broutin--Duquesne--Wang author copy, printed p. 966, Theorem B.8, which explicitly
cites Jacod--Shiryaev (2003), VII.3.a, Corollary 3.6, p. 415. It concerns
zero-start real Lévy processes and equates one positive-time marginal limit
with the full path-law limit. Spectral positivity and integrability appear in
the paragraph *after* B.8; they are not hypotheses of B.8. That general criterion
is not yet proved in this library.

Two source-reading corrections are recorded in the main statement above:
Section 5 permits `0<α≤2`; and the introduction's index-one sine condition has
the factor `n`. The current non-Gaussian short-time adapters now take
`α=1 → IsMogulskiiIndexOneCentered ν B` explicitly on the original `ν,B`.
The already proved reindexing theorem transfers this condition to the source
norming used inside the block proof. No implication from the broader
`IsAlphaStable`/uncentered-attraction input to that sine limit is assumed.
The Gaussian endpoint remains outside these Tauberian block adapters.

### Comparison of the two functional-limit implementations

| Candidate | Available inputs | Actual missing work and cost | Decision |
| --- | --- | --- | --- |
| Discrete tightness plus a legal J₁ comparison with the continuous process | Stable discrete `Tightness.Result`, local `O(δ)` block bounds and `O(δ²)` two-excursion estimates; deterministic finite-partition time changes | A large jump can occur strictly inside a unit cell. Uniform path distance to the integer skeleton need not vanish. A J₁ comparison must locate and align large jumps and control multiple large oscillations inside a cell, with endpoint handling. There is no such completed bridge to invoke. | Retain as fallback. Do not call skeleton tightness continuous-time tightness. |
| Direct continuous two-excursion/window/endpoint controls | Continuous Ottaviani bound, adjacent finite-path independence, quantitative short-increment/maximal bounds, native deterministic `DoubleExcursion.Converse` | Need the continuous two-excursion factorization/dense-time extension and window cover. These can then feed the existing partition and compact-range criterion. | Prioritize: it addresses the shared oscillation gap without adding a jump-matching construction. |

This is a choice of implementation for the functional limit theorem already
used by Mogul'skii, not a new small-deviation proof route. The quantitative
work below is useful to both candidates. No broad new state/process framework
or exponent representation was introduced. The previously proposed attempt to
derive the index-one drift for every raw attraction is deferred: the original
source already supplies its sine-centering condition. A further exploration
round must produce the missing continuous two-excursion bridge or reassess the
fallback, rather than continuing unrelated generalizations.

### What is now quantitative and reusable

`exists_shortBlock_constants_of_attraction` obtains constants `C,δ₀>0`
*before* the block fraction and length profile. For every fixed `0<δ≤δ₀`,
if `lengthₙ/n≤δ` and `lengthₙ>0` eventually, then

```text
P(max_{1≤j≤lengthₙ}|Sⱼ| ≥ εBₙ) ≤ ofReal(Cδ) eventually in n.
```

Index one invokes the existing source-centered truncated-bias estimate after
reindexing. The older small-error declaration is derived from this result;
its norming/first-moment proof is no longer a separate implementation.
No moment, regular-variation or inverse-norming premise is added.

The first attempted finite-family wrapper was replaced after finding the
already existing distribution-independent owner
`RandomWalk.FunctionalLimit.BlockOscillation`. The new
`exists_localOscillation_constants_of_attraction` invokes that owner directly:
for a positive integer window profile `wₙ`, with `nγ≤wₙ` and `2wₙ/n≤δ`
eventually, the actual normalized **step** paths satisfy

```text
P(not HasDoubleExcursionBound(pathₙ,γ,ε))
    ≤ (floor(n/wₙ)+1) * ofReal(Cδ)^2,
P(not HasEndpointOscillationBound(pathₙ,γ,ε)) ≤ 2 * ofReal(Cδ).
```

The independent post-crossing increment factorization, deterministic window
cover, and endpoint inclusion each have their existing proof. They were not
reimplemented in the attraction adapter. These are discrete-path controls,
not controls of the original continuous-time paths.

For the latter, `IsLevyProcess.exists_shortIncrement_constants_of_attraction`
now gives `Cδ` for every deterministic increment of duration `d≤δn`, uniformly
in its starting time. The bounded fractional-time error can be made at most
`δ` for each fixed `δ`, giving the coefficient `C+1`. The corresponding
`exists_shortMaximum_constants_of_attraction` chooses a fixed upper fraction
small enough that every terminal remainder is good with probability at least
`1/2`, then applies Ottaviani to obtain another `Cδ` bound for the maximum on
the whole interval. Both small-error versions derive from these quantitative
owners. Constants do not depend on `δ`; the eventual horizon may depend on it.

The new regression verifies the essential counting algebra: if `δ_k→0`,
`δ_k>0` and `count_k≤K/δ_k`, then
`count_k * ofReal(Cδ_k)^2 → 0`. This is *not* an assertion that one may replace
fixed `δ` by a horizon-dependent `δ_n` in an eventual estimate without checking
the cutoffs. The index-one regression supplies the sine condition at the
original normalization and uses no additional moment or tail hypothesis.

### Precise remaining obligations

For the source non-Gaussian case, the quantitative one-block and actual
continuous maximum bounds are now proved, including index one under the
original condition. Continuous two-excursion and endpoint/partition controls
are not yet assembled, so the path-law theorem still has its explicit J₁
tightness premise. The Gaussian normal-attraction case, source right-continuity
to càdlàg packaging, stable corridor boundary control, and (39)--(44) scale
assembly remain separate obligations. None is hidden in a new renamed
hypothesis, and no source theorem is marked complete from the discrete controls.

### Quantitative/source-centering verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-quantitative-full` passed 12,197 production tasks, all 173
required Lean regressions, 67 tooling tests, visualizers, reviewed axiom
reports, import boundaries and Mathlib style. The four new quantitative
declarations have exact entries in the central registry; all use only
`propext`, `Classical.choice` and `Quot.sound`. Existing small-error entries
now derive from the quantitative statements, and their changed source-centering
signatures and all callers were rechecked. The index-one source-condition and
window-count algebra regressions passed.

Total wall time: 215.21s; summed child CPU:
370.33s (production build
9.34s; required regressions
170.05s). Separate
`python3 scripts/check.py --scope literature --output-dir
.lake/mogulskii-quantitative-literature` passed all ten preserved proofs in
42.93s total wall time. Toolchain:
`leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency pin, axiom
allowance, thesis source, PDF or `main` changed.


## Continuous first-crossing product and partition assembly (2026-12-02)

The direct route now has its continuous probabilistic core. For a finite
ordered family `Y`, past-prefix/future-displacement independence at each
**deterministic** index, together with initial-maximum bound `p` and future
maximum bounds `q`, gives

```text
P(∃ i≤j≤k≤v, 2a<‖Yj−Yi‖ and 2a<‖Yv−Yk‖) ≤ p*q.
```

`Probability.Sequence.Maximal.TwoExcursions` owns this distribution-free
result. The finite first-crossing cells, their prefix measurability and
partition identity were factored from the existing Ottaviani proof into the
single internal `Maximal/Lemmas/FirstCrossing` owner and are reused by both
inequalities. These helper cells are not exported mathematical objects.
The original IID non-strict (`≥`) two-excursion proof remains unchanged:
this new strict-threshold result treats arbitrary independent-increment
observations, not a new IID block-law implementation.

`HasIndepIncrements.measure_finiteTwoExcursions_le_mul` derives the required
independence from the existing adjacent-path API. Its countable extension
uses Mathlib directed continuity over finite observation sets. No random
observation time or strong Markov identity is introduced. The path extension
uses `IsCadlag.exists_monotone_dense_approximation`: finite running suprema
of coordinate approximations preserve the entire time order while converging
from the right. In particular, `j=k` is allowed, and the dense set explicitly
contains the terminal time. Strict excursions persist under these limits.
A terminal jump cannot be recovered from observations strictly before it.
The interval entry permits zero length; it works in any second-countable
densely ordered time space and any normed additive commutative state group
with measurable subtraction and open sets. Neither stationarity nor moments,
vector-space structure or state-space separability is needed in these owners.

The actual source adapter
`IsLevyProcess.exists_shortTwoExcursions_constants_of_attraction` chooses
`C,δ₀>0` before `δ`. For every **fixed** `0<δ≤δ₀`, eventually simultaneously
for all deterministic `s,d≥0` with `d≤δn`,

```text
P(∃ s≤i≤j≤k≤v≤s+d,
    εBₙ<|Xj−Xi| and εBₙ<|Xv−Xk|) ≤ (ofReal(Cδ))².
```

It invokes the preceding maximum bound at `ε/2`. For a first crossing at a
finite observation `t`, the remaining interval `[t,s+d]` has length at most
`d`, so the same bound applies uniformly to every deterministic future
anchor. The eventual cutoff is independent of `s,d,t`, but may depend on the
fixed `δ`. Assumptions remain `0<α<2` scalar stable attraction of the time-one
law, and the original sine-centering condition when `α=1`. The Gaussian
source case is not covered by this adapter.

`IndepIncrements/TwoExcursions/Windows` connects these local bounds with the
existing `DoubleExcursion.Converse`, without a new partition construction.
A finite deterministic cover of all intervals shorter than `δ`, with `N`
windows and future-maximum bound `b` within every window, gives interior
failure probability at most `N*b²`. An explicit endpoint-failure bound `e`
then gives partition-failure probability at most `N*b²+e`, mesh at least
`δ/16`, and cell oscillation at most `10a`, where each maximum uses threshold
`a`. For `b=Cδ` and `N≤K/δ`, the interior term is `≤KC²δ`; it is not a
union bound using an unquantified `η(δ)`.

This cover theorem is a **conditional distribution-free assembly**. It has
not yet been instantiated with an actual uniform cover of the normalized
Lévy path law, its two endpoint windows, the simultaneous multiscale event,
and the compact-range criterion. Therefore the functional-limit path-law
entry retains its explicit tightness hypothesis. There is no mathematical
boundary obstruction to the direct two-excursion route in this round; the
remaining integration is separate from the proved continuous product bound.
No discrete-to-continuous uniform-distance assertion or replacement J₁
clock construction was used.

Required regressions cover coincident middle observations with terminal
approximation, a zero-duration interval in a general normed group, and an
actual càdlàg path with a terminal jump and two ordered excursions. All nine
new public declarations have explicit reviewed axiom entries. The full
source theorem remains open for the precise obligations above, as well as
Gaussian attraction, source right-continuity packaging, stable corridor
boundaries, and the original (39)--(44) scaling assembly.

### Continuous-product verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-continuous-two-full-verified` passed all 12,213 production
tasks, 174 required Lean regressions, 67 tooling tests, visualizers, reviewed
axiom reports, import boundaries and Mathlib style. The nine new public
reports contain only `propext`, `Classical.choice` and `Quot.sound`.
The registry's original entry ordering was restored afterward; parsed
configuration equality was checked before writing, so only the nine-declaration
new test entry remains in its diff.

Required-check total wall time: 213.15s;
summed child CPU: 376.92s.
Production build: 10.94s;
required regressions: 170.09s.
The independent `python3 scripts/check.py --scope literature --output-dir
.lake/mogulskii-continuous-two-literature` passed all ten preserved proofs,
with total wall time 42.08s and summed child CPU
46.75s.
Toolchain: `leanprover/lean4:v4.36.0-rc2`;
Mathlib: `26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency pin, axiom allowance,
thesis source, PDF or `main` changed. An initial premature full-check run was
stopped after the targeted zero-duration test exposed an unfinished numeric
simplification; the corrected test and all source files were checked by the
successful complete run above.


## Actual non-Gaussian Lévy J₁ tightness (2026-12-02)

This stage closes the actual continuous-time non-Gaussian tightness obligation,
not merely its skeleton counterpart. For a positive integer `m`, the windows
are exactly `[j/m,min((j+2)/m,1)]`, `0≤j≤m`. Given any interval of duration
less than `1/m`, `j=floor(m*s)` places it in one of these `m+1` windows.
Every deterministic future interval inside a window has duration at most
`2/m`. The separate endpoint windows are `[0,1/m]` and `[1−1/m,1]`;
triangle inequalities from their respective left endpoints give endpoint
failure probability at most `2b` at tolerance `2a`.

`HasIndepIncrements.measure_partitionFailure_le_of_shortMaximum` therefore
reuses the preceding `Nb²+e` theorem to give

```text
P(path does not admit gap > 1/(32m), oscillation < 12a)
    ≤ (m+1)b²+2b.
```

The canonical-law adapter uses the existing rational-coordinate `pathMap`
and its equality with every càdlàg sample trajectory. This single equality
transports finite-dimensional independence and the all-time maximum events.
There is no new realization, no arbitrary-time increment law, and no hidden
measurability assumption on an uncountable collection of observation times.

For the actual laws `μₙ=Law((X(nt)/Bₙ)₀≤t≤1)`, take `a=ε/12`, obtain `C,δ₀`
from the proved continuous short-maximum estimate, and then choose one fixed
integer `m` with `2/m≤δ₀` and

```text
(m+1)(C·2/m)²+2C·2/m ≤ η.
```

The expression tends to zero as `m→∞`. Only **after fixing `m`** is the
short-maximum theorem used at the fixed fraction `2/m`, giving an eventual
cutoff uniform over all deterministic intervals in that grid. Thus
`exists_eventually_partitionBound_of_attraction` proves
`∀ ε,η>0, ∃ g>0, ∃ N, ∀ n≥N, μₙ(admission(g,ε)ᶜ)≤η`.
The dependencies of `N` on `ε,η,g` are not interchanged.

### Scale-dependent cutoffs and the countable sum

The reusable measure-level owner
`exists_uniform_oscillationPartitions_of_eventual_levelBounds` assigns level
`r` tolerance `1/(r+1)` and budget `(η/2)2^{-r}`. It first obtains that level's
cutoff `Nᵣ`. The finite family of laws with `n<Nᵣ` is tight; a common compact
set carries the required mass, and the existing compact-family partition
theorem supplies a positive gap for it at that tolerance. Taking the minimum
of this prefix gap and the eventual gap proves the level bound for **every**
`n`. Only then is the countable union estimated by the summable budgets,
whose sum is `η`. There is no common cutoff assumed for infinitely many
scales, and no substitution of a moving `δₙ` into a fixed-`δ` estimate.
Individual tightness here is proved by Mathlib's finite-measure tightness
result on the already existing Polish Skorokhod space; it is not an input to
the source-model theorem. The generic measure theorem states individual
tightness explicitly and does not restrict its measures to probabilities.

### Compact range is derived, not assumed

The new deterministic partition-range theorem uses a uniform evaluation grid
finer than the minimum partition gap. Every nonterminal partition cell
contains a grid point, and the terminal value is itself a grid coordinate.
If grid values have norms at most `R` and cell oscillation is at most `ε`,
then all values have norms at most `R+ε`. This theorem is independent of
probability and needs only the stated cell oscillation, not path continuity
across jumps.

For a high-probability partition at tolerance one, choose such a finite grid.
Each fixed-time marginal family is tight because the **actual real-time
scalar convergence** was already proved. Its law is identified with the
corresponding evaluation image of `μₙ` using the existing finite-evaluation
`HasLaw` theorem. No continuity of fixed-time evaluation on all of J₁ space
is asserted. Finite unions of marginal tail bounds and the partition error
now give eventual compact-range control. The existing
`isTightMeasureSet_range_of_eventually_compactRange_and_oscillationPartitions`
then completes J₁ tightness. The reusable evaluation/partition criterion
requires individual tightness and fixed-time image tightness explicitly and
works for measures without a probability or finite-total-mass restriction.

### Public source conclusions and exact scope

`IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_attraction` has only the
Lévy process, time-one law identity, scalar attraction to `IsAlphaStable`,
`α<2`, and the conditional original sine centering at index one. Its conclusion
is tightness of the actual normalized path laws. It adds no moment, inverse
norming, regular variation, compact containment or target-tightness premise.
The generic source assumption `IsAlphaStable` already supplies `α>0`.

`IsLevyProcess.tendsto_normalizedPathLaw_of_stable_attraction` combines that
result with the existing marginal-to-path convergence reduction and converges
to the path law of a specified stable Lévy process with reference law `μ`.
The older `_of_tight` entry remains the strictly broader reduction for
`α≤2` and without the source sine-centering premise. The new entry derives
its tightness input from the preceding theorem; it is not a parallel path-limit
proof or an alias. Source index one is tested without any extra moment or
tightness parameter. The generic scale-dependent-cutoff test explicitly
permits a different cutoff at every tolerance and budget, and obtains the
simultaneous bound even for the initial horizon.

All new intermediate helpers confined to a file are private. The public
range, measure-level assembly and short-maximum criterion are reusable
mathematics and remain outside `Lemmas/`. The seven direct Lévy
`DomainOfAttraction` modules and six direct partition modules are coherent
peer interfaces and remain below the directory-review threshold.

Theorem 4 as a whole remains open. The source permits the Gaussian endpoint
`α=2`, which these non-Gaussian quantitative estimates do not cover. Source
right-continuity-to-càdlàg packaging, stable moving-corridor boundary control,
and the original inverse-norming/slow-multiplier assembly (39)--(44) remain
separate obligations. No thesis source or PDF was modified.

### Actual-path tightness verification

`python3 scripts/check.py --public-api --output-dir
.lake/mogulskii-actual-levy-tightness-full` passed all 12,227 production tasks,
175 required Lean regressions, 67 tooling tests, visualizers, reviewed axiom
reports, import boundaries and Mathlib style. All nine new public declarations
have explicit central registry entries; their axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`.

Total required-check wall time: 209.55s;
summed child CPU: 377.10s.
Production build: 3.57s;
required regressions: 172.48s.
Independent `python3 scripts/check.py --scope literature --output-dir
.lake/mogulskii-actual-levy-tightness-literature` passed all ten preserved
proofs in 42.00s total wall time and
47.40s summed child CPU.
Toolchain: `leanprover/lean4:v4.36.0-rc2`;
Mathlib: `26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency pin,
axiom allowance, thesis source, PDF or `main` changed.

The next Gaussian adapter should first reuse
`RandomWalk.FunctionalLimit.Normal.eventually_measure_blockPrefixExceedance_le_of_gaussian`
in `Normal/BlockTail.lean`, rather than add a finite-variance assumption.
It already uses normal-domain truncated profiles. Its current positivity
input is `∀ n>0, Bₙ>0`, whereas the actual source path laws permit arbitrary
finite prefixes and scalar attraction supplies eventual positivity; that
interface difference still requires a checked repair. The existing
`IsStrictlyAlphaStable.exists_gaussianReal_zero` identifies the index-two
reference law, but its normalization and variance transfer have not been
assembled here. These are pending obligations, not new assumptions added
to the completed non-Gaussian theorem.


## Gaussian functional endpoint and shared assembly (2026-12-02)

The index-two functional endpoint is now connected to the actual continuous
path law. No finite-variance assumption on the increment law was introduced.
The existing normal-domain block bound in `Normal/BlockTail` uses Feller's
tail, truncated variance and truncated mean profiles; these apply also when
the full second moment is infinite. Its public bias, accumulated-bias and
block results now take only scalar Gaussian attraction. The earlier global
positivity premise `∀ n>0, Bₙ>0` has been removed.

A private positive scale agrees eventually with `Bₙ`; only that proof witness
is used for the truncated-profile calculation. The new general
`IsInDomainOfAttractionAlong.congr_normalization` transports attraction under
eventual equality, and the result is then returned to the original scale.
The actual path laws and every finite prefix remain those of the original
`Bₙ`. The existing discrete normal-domain tightness and path-limit entries
were likewise weakened to the attraction hypothesis alone, and Brownian,
entrance, escape-rate and Mogul'skii callers were updated. Local positive-scale
facts used only by the old tighter signature were removed; positivity needed
to build a globally positive `IsStableNorming` object was retained where that
stronger object is actually constructed.

### Reference variance versus increment moments

The already proved
`IsStrictlyAlphaStable.exists_gaussianReal_zero` gives
`μ=N(0,v)` with `v>0` from the index-two reference law. This is a fact about
**the limit law**, not the original increment law. The new
`standardize_gaussian_limit` invokes the general rescaling owner and Mathlib's
Gaussian pushforward identity:

```text
N(0,v) mapped by x↦x/√v is N(0,1),
Sₙ/Bₙ ⇒ N(0,v)  implies  Sₙ/(√v Bₙ) ⇒ N(0,1).
```

The deterministic centering sequence is unchanged. The continuous maximum
estimate is applied at multiplier `ε/√v` on scale `√v Bₙ`, so its physical
threshold is exactly `εBₙ`. No variance factor is silently absorbed. A
regression explicitly checks `v=4` gives scale `2Bₙ`, not `4Bₙ`.

### One continuous proof for both regimes

The original integer/fractional-duration proof was moved to its actual
owner `Levy/Maximal/ShortTime`. Its first result transfers a discrete IID
maximum bound `Cδ` to the uniform physical-time increment bound `(C+1)δ`,
requiring only scale divergence and eventual positivity. The Ottaviani
transfer is owned separately by `IndepIncrements/Maximal/ShortTime` because
it uses neither a zero initial value nor stationarity: measurable coordinates,
a.e. càdlàg paths, independent increments, the increment bound and the derived
good-remainder probability suffice for the `2Cδ` continuous maximum bound.
This split removes unnecessary Lévy assumptions from the reusable maximum
step. Neither theorem assumes attraction or a stable index.

Both the non-Gaussian source adapter and the Gaussian normal-domain adapter
invoke these same proofs. The existing partition assembly was factored as
`exists_eventually_partitionBound_of_shortMaximum`, and the actual tightness
assembly as `isTightMeasureSet_normalizedPathLaws_of_shortMaximum`. These
owners perform the same fixed-window counting, endpoint control, finite-prefix
handling, countable probability sum and finite-observation compact-range
proof exactly once. The Gaussian specialization only supplies its proved
`Cδ` maximum provider; it contains no parallel partition or tightness proof.
The older non-Gaussian adapter is retained because it accepts the broader
`IsAlphaStable` hypothesis below two, whereas the index-two Gaussian
identification uses strict stability of the specified reference process.

`tendsto_normalizedPathLaw_of_stable_attraction` no longer takes `α<2`.
It splits using the proved stable-index bound `α≤2`: below two it invokes
the existing attraction adapter; at two it derives `N(0,v)` from strict
stability and invokes the Gaussian adapter. The conditional original
sine-centering premise remains only relevant at index one. The actual
càdlàg path-law limit is now proved for `0<α≤2`, to a specified strictly
stable Lévy process, without a target-tightness or increment-moment premise.
The lower `_of_tight` reduction remains useful without the source sine
condition and shares the final marginal-to-path proof with this entry.

### Preservation, regressions and remaining source obligations

The former direct positive-prefix normal-block proof and the former direct
continuous integer/fractional-time/Ottaviani proof were recovered from root
revision `b5eb386ae1940c7ba97fe9e72b29ddee076705c3` under
`LiteratureProofTest/Feller1971/NormalBlocks` and
`LiteratureProofTest/Mogulskii1974/ContinuousShortExcursions`. Their manifests
record the exact references, result locations, recovery revision and limits
of source correspondence. They retain the direct calculations rather than
call the new general transfers. The continuous quantitative adapter is a
recovered formalization of the functional-limit input, not a claim that
Mogul'skii prints these exact APIs. They remain advisory and are excluded
from production and required regressions.

New required regressions check an explicitly negative first 38 normalization
values, the variance-four/standard-deviation-two conversion, and the actual
index-two functional-limit call with no separate normality, finite-variance,
positivity or tightness premise. The existing index-one regression was
updated only to remove the now-unnecessary strict index bound. All new
reusable operations remain outside `Lemmas/`; the finite-prefix repair is
private, and the Gaussian adapter has a coherent two-module subdirectory.

The remaining source gap is now **not** Gaussian tightness. The source starts
from right-continuous independent stationary increments; the current Lévy
interface additionally has a.e. càdlàg paths. Converting the source model to
that interface is still open and must not be assumed. Stable moving-corridor
boundary mass and the original inverse-norming/slow-multiplier (39)--(44)
assembly also remain separate obligations. In particular, the variance
conversion above does not yet certify every constant in that final scale
assembly. No thesis source, PDF or `main` was changed.


### Gaussian-endpoint verification

Commands, from the Lean root:

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-gaussian-endpoint-full-rerun
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-gaussian-endpoint-literature
```

The full required run passed on `leanprover/lean4:v4.36.0-rc2` with Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`: 12,237 production build tasks,
176 required Lean regressions and their explicit axiom inventories, 67 tooling
tests, visualizer validation, import boundaries and Mathlib style checks over
1,925 project modules. It took 271.507 seconds wall time and 502.433 seconds
aggregate child CPU time; production build 60.992 seconds, required regressions
178.547 seconds. These are local incremental-build measurements; no cache-hit
rate is inferred from the task count.

The independent advisory run passed all 12 preserved literature proofs,
including both recovered routes added here, in 68.994 seconds wall time and
84.402 seconds child CPU time. Its compiler, reference-manifest and axiom
results remain separate from the required check category.

The first full attempt failed in 32.989 seconds wall / 41.710 seconds child
CPU: three terminal-left/normal-domain callers still passed the removed
full-prefix positivity premise. Their calls and now-unused local assumptions
were corrected, and the complete required check was rerun successfully.
The failed log remains under `.lake/mogulskii-gaussian-endpoint-full`; the
successful reports use the two output directories above. Generated artifacts
are not committed.

For the next regularity step, the pinned BrownianMotion source already
provides real-quasimartingale and Banach-valued martingale càdlàg
modifications in `StochasticIntegral/Quasimartingale/CadlagModification`
and `CadlagModificationBanach`. In particular,
`ProbabilityTheory.cadlagModifReal_ae_eq_of_tendstoInMeasure` identifies the
real modification under a proved quasimartingale and right stochastic
continuity hypothesis. This is a possible reusable component, not a completed
conversion for an arbitrary stable-domain independent-increment process:
those additional premises and indistinguishability with the source's
right-continuous paths still need proofs. No moment premise is being added
to the source theorem through that observation.


## Right-continuous observations and inverse-time corridor transfer (2026-12-02)

### Source audit and regularity boundary

The Russian original, p. 764, §5, assumes almost-surely right-continuous
sample paths, homogeneous independent increments, and zero expectation when
that expectation exists. Page 765 explicitly normalizes the characteristic
time by `κ(B(n))/n→1`; this is not a consequence for an arbitrarily scaled
strictly stable reference law. The index-one sine condition remains the one
on p. 755. Theorem 4's two-sided condition `0<Fα(0)<1` is needed by its
subsequent stable escape rate, not by the probability-transfer step alone.
No moment or two-sidedness premise was added to that step.

The pinned BrownianMotion càdlàg modification results require martingale or
quasimartingale structure. That structure has not yet been established for
all source processes; it would be incorrect simply to assume it. What is
now proved is the complete, general **transport** step: coordinatewise
right-continuous modifications on a separable first-countable densely
ordered time space without a maximum, with Hausdorff state space, are
indistinguishable. Consequently a right-continuous process which has a
càdlàg modification is itself a.e. càdlàg. Neither result needs a probability
measure, measurable coordinates, moments or independent increments. Existence
of that modification for the source model is still open.

The deterministic dense-observation argument used only right continuity.
It now has the owner `Topology/Order/RightContinuous`, together with
continuous monotone time changes and uniqueness from dense observations.
`Topology/Cadlag/Basic` derives its right-continuity component from it.
`IsCadlag.range_subset_of_dense` was removed, and every production caller
uses the general `IsRightContinuous.range_subset_of_dense`; there is no old
name alias. `IndepIncrements/Maximal/Cadlag` was likewise replaced by
`IndepIncrements/Maximal/RightContinuous`, and its maximal inequality and
physical-interval form now need no left limits. The common short-increment
to short-maximum transfer uses this weaker result. The source discrete-to-
continuous fractional-remainder step still uses the current Lévy model;
these changes do not certify source regularity by themselves.

### Strict and closed corridors, and continuity widths

Write `O(l,u)` for a **positive uniform-margin** corridor and `C(l,u)` for
the pointwise closed corridor. Pointwise strict bounds alone would not define
the required open Skorokhod event: an unachieved left limit can touch a
boundary. For `r<s`, the deterministic inclusion

```text
C(c-r,c+r) ⊆ O(c-s,c+s)
```

shows that the shells `C(c-r,c+r) ∖ O(c-r,c+r)` are pairwise disjoint as
`r` varies. Mathlib's native
`countable_meas_pos_of_disjoint_iUnion` therefore proves that an arbitrary
s-finite path measure charges at most countably many shells. Mathlib's
`Set.Countable.dense_compl` gives dense continuity widths. No stable-law
regularity is assumed for these conclusions.

The source functional limit now feeds two direct actual-process entries in
`Levy/DomainOfAttraction/Corridor/FixedWidth`:

```text
Q(O(-r,r)) ≤ liminf P(source corridor (-rBₙ,rBₙ)),
limsup P(source corridor (-rBₙ,rBₙ)) ≤ Q(O(-s,s))  for r<s;
```

and exact convergence at every `r` outside one proved countable exceptional
set. The all-width upper bound is obtained by widening the closed limiting
corridor; it does not remove a boundary assumption by pretending it follows
from no fixed-time jumps. A regression uses the deterministic continuous,
zero-start path `f(t)=t`: its Dirac law gives mass one to
`C(-1,1)∖O(-1,1)`, despite having no jumps at any time. This is a counterexample
to the proposed general boundary inference, not to a stable-specific theorem.

Positive spatial scaling of a path-law corridor is identified with dividing
its physical endpoints by that factor in `Levy/PathLaw/Corridor`. Both fixed-
width and inverse-time transfers use this one identity. Source-only algebra
stays in the caller; no parallel path law or event object was introduced.

### The rounded inverse time in (39)--(41)

The source relation is an explicit input:

```text
κ(Bₙ)/n → 1,       κ(u)=u^α/L*(u).
```

Slow variation of `L*` is now derived for every strictly stable attraction
limit, including index two. Below two it invokes the existing Tauberian
result; at two it identifies `N(0,v)`, standardizes by `√v Bₙ`, and invokes
the existing normal-domain theorem. This does not assume finite increment
variance or confuse reference variance with an increment moment.

Both existing inverse proofs used only `Bₙ→∞` and the displayed ratio, not
the first component of `IsStableNorming`. Those premises are now individual
inputs under `ProbabilityTheory.tendsto_normalization_div_scale_of_blockLengthRatio`.
The rounded `tendsto_floorBlock_normalization_div_scale` derives its block
ratio by the floor/argument limit and calls that general result. All actual
random-walk and endpoint callers were updated, and the old extension names
were removed. The original two direct proofs were recovered from root
`34f68977c7cbd62a6bc45e9d00b5f2c77d19e944` under the independent advisory
`LiteratureProofTest/Mogulskii1974/InverseNorming`, with source metadata and
explicit axiom inventories. No retained production proof repeats the
rounded inverse calculation.

For fixed `a>0` and any `xₙ→∞`, set `mₙ=⌊κ(a xₙ)⌋`. The new entry
`IsLevyProcess.corridor_probability_bounds_on_inverseScale` derives

```text
mₙ→∞,       B(mₙ)/(a xₙ)→1,       B(mₙ)/xₙ→a,
Q(O(-1/a,1/a)) ≤ liminf P(corridor (-xₙ,xₙ) up to mₙ),
limsup P(corridor (-xₙ,xₙ) up to mₙ) ≤ Q(C(-1/a,1/a)).
```

It composes the already proved actual path-law convergence with `mₙ`, then
uses the moving-factor Portmanteau theorem. It assumes neither path tightness
nor a zero boundary probability. The scale smallness `xₙ/Bₙ→0` is not needed
for this fixed-multiplier step and has not been added. The separate source
inverse relation, however, is retained exactly; it is not silently deduced
from raw attraction to an arbitrarily normalized Gaussian or stable law.

### Exact remaining obligations

- Prove càdlàg modification existence from the original right-continuous
  homogeneous independent-increment process; then use the new regularity
  transport. Do not replace this proof by a quasimartingale assumption.
- Complete the probability diagonal in (42). The newly proved countable
  exceptional widths can be avoided; an integer multiplier cannot simply be
  presumed to avoid that countable set. Alternatively keep the open/closed
  width squeeze through the escape-rate limit. A choice and its proof are
  still required.
- Combine that diagonal with the already formalized rounded regular-variation
  factor (43) and stable escape rate (44), then reuse the existing finite-
  partition/inner-outer path-class argument. Keep deterministic endpoint
  values and terminal-left conventions identified using the existing fixed-
  time no-jump theorem; no arbitrary random-time no-jump claim is permitted.

New reusable entries remain outside `Lemmas/`; single-use calculations stay
local. The `Corridor/FixedWidth` and `Corridor/InverseTime` grouping keeps the
Lévy attraction subject at seven direct modules. No thesis source, PDF,
external dependency revision or `main` has been modified.


### Further source-order clarification

The current inverse-time entry estimates the actual process through the
integer horizon `mₙ`; it does not yet identify that event with the prefix
operator `X(0,mₙ/n)` on the original full-horizon path. In (39), the article
requires `0<y(n)≤n`; the later small-deviation scale condition must ensure
that the chosen block horizon is eventually within `n`. Existing
`Stable/Scale/{Rate,BlockLength}` tools cover vanishing block fractions under
their stated norming hypotheses, but the source bridge with the weakened
norming data has not been assembled here. Likewise, (41) is a **logarithmic
equivalence**; open/closed probability inequalities alone are not that result.

A candidate next step which avoids any assumption on exceptional integer
widths is to retain a fixed enlargement `ε>0`. The available liminf/limsup
bounds and positivity of stable open-corridor masses should give, for each
fixed multiplier `a`, eventual comparisons between half the open mass at
radius `1/a`, the source probability, and twice the open mass at radius
`(1+ε)/a`. After the slow natural-valued diagonal, the stable escape-rate
limits would squeeze the normalized logarithm between `C` and
`C/(1+ε)^α`, followed by `ε↓0`. This is a proposed continuation of the
article's width/scale squeeze, **not a theorem certified by this commit**;
target positivity, eventual comparisons, the diagonal and all rate
normalizations still require proofs. It uses the existing source scale
rather than silently choosing integers outside a countable exceptional set.

### Continuity/inverse-time verification

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-continuity-inverse-full
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-continuity-inverse-literature
```

The required run passed: 12,255 production build tasks, all 177 required Lean
regressions with their explicit axiom inventories, 67 tooling tests,
visualizer validation, import boundaries, and Mathlib style checks on 1,931
project modules. Toolchain: `leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. Wall time was 434.076 seconds and
aggregate child CPU time 885.398 seconds; production build 220.646 seconds,
required regressions 180.370 seconds. The independent advisory run passed all
13 recovered literature proofs in 234.031 seconds wall and 422.998 seconds
child CPU time. These runs overlapped locally; the measurements are not an
isolated performance comparison or a measured cache-hit rate. Reports and
compiler logs remain in the named ignored `.lake/` directories.

No new axioms, `sorry`, compatibility aliases, external dependency changes,
thesis-source/PDF changes or merge to `main` were introduced.


## Actual slow source block rate: (41)–(44), December 2, 2026

### Source correspondence and exact scope

The Russian-original p. 762 equation (41) compares logarithms of source and
stable corridor probabilities; p. 763 equation (44) uses the time
`aₙ^α⌊κ(xₙ)⌋`, not `⌊κ(aₙxₙ)⌋`. A ratio-one relation between times does
not by itself justify replacing the probability event. The construction
therefore chooses positive integers `kₙ` and sets `aₙ=kₙ^(1/α)`. This is an
allowed deterministic slow-scale choice, not an additional assumption.
The source event is directly evaluated at the exact time
`mₙ=kₙ⌊κ(xₙ)⌋=aₙ^α⌊κ(xₙ)⌋`.

For fixed `a>1`, the general time-ratio corridor transfer, at any integer
time sequence with `mₙ/κ(xₙ)→a^α`, and widening give eventually

```text
log Q(I centered at radius 1/(a+1)) − log 2
  ≤ log P(source corridor of width xₙ through mₙ)
  ≤ log Q(I centered at radius 1/(a−1)) + log 2.
```

The scalar logarithmic comparison works for arbitrary eventually finite
ENNReal values, not only probability values. Positivity of the stable masses
comes from the original two-sided condition `0<Fα(0)<1`. There is no assumed
exact continuity of stable corridor probability at radius `1/a`. Exact
fixed-a (41) is stronger than needed to obtain the slow (42) rate.

`Filter.exists_tendsto_slowDiagonal` preserves these fixed-k comparisons,
`aₙxₙ/Bₙ→0` and the regular-variation ratio simultaneously. The shifted
stable radii have the same limit after multiplying logarithms by `aₙ^(−α)`;
the additive `log 2` errors vanish. Squeezing yields

```text
C < 0,
log P(source corridor through mₙ) / log Q(I at radius 1/aₙ) → 1,
aₙ^(−α) log P(source corridor through mₙ) → C,
⌊κ(aₙxₙ)⌋ / (aₙ^α κ(xₙ)) → 1,
κ(xₙ) log P(source corridor through mₙ) / mₙ → C.
```

The stable constant and escape-rate property are derived from the specified
stable Lévy target and the original CDF condition; neither is an additional
input to the public source theorem. For `α=2`, the required regression derives
the CDF condition from the nondegenerate Gaussian law. The original index-one
sine condition remains explicit. No added moment, full-prefix positivity,
boundary-nullity or tightness hypothesis is used.

The shared Potter estimate proves `κ(aₙxₙ)/n→0`; the selected ratio and floor
estimate give `mₙ/κ(aₙxₙ)→1`. Hence `mₙ/n→0` and eventually `mₙ≤n`.
The total time restriction in (39) has thus been checked for the actual
selected block horizon, not left as an assumed side condition.

### Owners and eliminated duplication

- `Probability.MeasureTheory.Asymptotics.LogarithmicRate` owns scalar ENNReal
  logarithmic comparisons from liminf/limsup bounds.
- `Probability.MeasureTheory.Asymptotics.SmallDeviation` owns logarithmic
  rate transport under a converging radius ratio. Its spatial-scaling special
  case and the stable path-law scaling theorem derive from that result.
- Stable `Attraction/Norming/Asymptotics/SmallScale` owns the existing Potter
  proof for locally finite measures with weaker explicit norming inputs; all
  prior discrete callers were
  updated, with no compatibility name.
- `Levy/DomainOfAttraction/Corridor/InverseTime` owns general deterministic
  time-ratio transfer; rounded inverse time is its special case. The previous
  direct proof is archived as an independent literature regression.
- `Corridor/LogarithmicRate` exposes the actual source-process block rate.
  Its constant-specific width comparison and slow assembly are non-exported
  support in its single sibling `Lemmas/LogarithmicRate/` grouping.
- The obsolete stable-reference-only block support was removed. Its original
  radius algebra and rate assembly are preserved in the independent recovered
  `LiteratureProofTest/Mogulskii1974/CenteredCorridorRate` entry, recovered
  from `c81bd2e0b0ba45ebcfe781bc5aac9c6a812614b5`.

### Remaining obligations

This proves (44) directly through a slow logarithmic comparison at its own
exact horizon. It does not separately prove the literal prefix event in
(42), nor full Theorem 4.
The original right-continuous process still needs a proved càdlàg modification
existence theorem. The physical block event still needs identification with
the source full-path prefix operator. The full-horizon upper/lower extension
via the source Lemma 3 (31)–(34), and its path-class geometry assembly, are
still open. No argument here substitutes a discrete skeleton result for that
continuous-time conclusion. The older open-status paragraphs above document
previous stages; this section and the checklist give the current boundary.

### Verification

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-slow-log-rate-final
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-slow-log-rate-literature-final
```

The final required run passed all 12,261 production build tasks, 178 Lean
regressions and their named axiom inventories, 67 tooling tests, visualizer
validation, import boundaries, and Mathlib style checks on 1,934 project
modules. Wall time: 243.431 seconds; aggregate child CPU: 450.657 seconds.
Production build: 35.900 seconds; regressions: 175.443 seconds. Toolchain:
`leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. These are local incremental
measurements, not a measured cache-hit rate.

A preceding required run also passed before the final locally-finite-measure
weakening. Its concurrently started advisory run passed the four Mogul'skii
entries but one unrelated endpoint entry encountered a missing dependency
`.olean` while another Lake process was rebuilding that dependency. The
advisory category is therefore rerun sequentially after the final required
run; the initial advisory failure remains recorded in
`.lake/mogulskii-slow-log-rate-literature/`. Only a completed sequential run
can certify the final advisory result.

No thesis source, PDF, dependency revision or `main` change is part of this
stage. No new axiom, `sorry`, compatibility alias, target-tightness or
boundary-null assumption was added.

The completed sequential advisory run passed all 15 recovered literature
entries, including both new direct Mogul'skii proof recoveries. Wall time:
66.724 seconds; aggregate child CPU: 75.309 seconds. Compiler logs,
source metadata and the named axiom checks are retained under the final
ignored report directory. Every reported declaration uses only the reviewed
`propext`, `Classical.choice` and `Quot.sound` allowlist.


## Physical prefixes and complete-horizon block products, December 2, 2026

### Source proof and verified finite-horizon assembly

This stage follows the finite-block argument of Lemma 3, (31) and (33),
Russian-original pp. 761--762, as used after (44) on p. 763 and then reused
in Theorem 4, §5. The same `kₙ`, `aₙ`, and exact physical times
`mₙ=kₙ⌊κ(xₙ)⌋` selected by the preceding production theorem are retained.
No second scale selector or alternative stochastic model is introduced.

For `pₙ=P(corridor (-xₙ,xₙ) through n)`, define the actual block probabilities

```text
rₙ = P(range diameter < 2xₙ through mₙ),
eₙ,i(ε) = P(corridor (-xₙ,xₙ) through mₙ,
             endpoint ∈ ((sᵢ−1)εxₙ,(sᵢ+1)εxₙ]),   sᵢ=3−i, i∈Fin 7.
```

The public source log-rate entry now additionally proves, for every fixed
`ε>0`, eventually

```text
pₙ ≤ rₙ^(n / mₙ),
(min_i eₙ,i(ε))^(n / mₙ+1)
  ≤ P(corridor (−(1+4ε)xₙ,(1+4ε)xₙ) through n),
(mₙ/n)(n / mₙ) → 1,
(mₙ/n)(n / mₙ+1) → 1.
```

Here `/` inside the exponents is natural-number division. Upper products fit
`Nℓ≤T` and legitimately discard the final partial block. Lower products
cover `T≤Nℓ`, pay for a whole extra block, and restrict the resulting longer
corridor back to `T`; discarding that terminal block would not prove the
lower bound. The corridor enlargement factor `1+4ε` and the seven endpoint
windows do not depend on `T`, `ℓ`, `N`, `n`, or the attraction normalization.
These statements are actual unconditional probability bounds under the
stated source assumptions; target rate statements have not been inserted as
hypotheses to certify full Theorem 4.

The finite-horizon probability theorems have a general owner:
`Probability.Process.IndepIncrements.Corridor`. The upper theorem needs only
stationary independent increments and a probability measure. It centres the
process internally, so neither measurable initial position nor zero start
is assumed. The lower theorem uses coordinate measurability and a.s. càdlàg
paths in addition, with no stable law, moment or zero-start hypothesis. Its
unit-horizon specialization no longer needs `c≤1`. The original stable
escape-rate proof now consumes these results rather than maintaining a
parallel stable finite-bin or stable-scaling proof.

### Exact prefix and block-law identities

`mem_fullSegmentCorridorEvent_iff_forall_le` identifies the normalized
segment with every physical time `0≤s≤ℓ`, including `ℓ=0`.
`mem_fullSegmentCorridorEvent_prefix_iff` identifies duration `Tf` with the
restriction of the normalized horizon-`T` path to `t≤f`. These are exact
event identities for arbitrary paths, not consequences of asymptotically
equal time horizons. They concern closed time intervals; the original
terminal-left convention must still be matched at its source interfaces,
using the existing deterministic-time no-jump theorem where needed.

`HasIndepIncrements.rationalSegment_identDistrib` exposes the existing
same-duration time-change proof of the translated increment path law.
The product upper bound uses the existing `iIndepFun_finiteAdjacentPaths`
and Mathlib's finite independent-event product formula. Fixed-cut full-path
factorization similarly reuses rational observations and the existing
càdlàg corridor representation. No independence at an arbitrary random
cut, strong Markov input, or new sampling model is asserted.

### Remaining log-rate identification

The centred block rate (44) is not a rate for `rₙ` or `eₙ,i(ε)`. Neither
`rₙ` nor the finite minimum can simply be replaced by the centred probability:
the range event is spatially translation invariant, and a terminal window
removes paths. A complete full-horizon log limit still requires the source
counterparts of the range/shift/return comparisons in Lemma 3 (32), (34),
with the finite family and width slack handled before the slow selection.
The existing stable escape/endpoint results supply the reference estimates;
the actual-source uniform passage and the remaining path-class assembly
are not yet certified by this stage.

The next direct source step is therefore (32)/(34), rather than another
weaker centred-only full-time bound. A fixed characteristic-time entrance or
terminal bridge has a positive stable reference probability; a finite cover
of possible prefix endpoints should transfer one common positive bridge
bound to the source process. Its logarithm is negligible on the full-time
rate scale. This is a continuation to be proved, not an added input theorem:
the finite cover, uniform threshold and actual bridge law still need Lean
proofs. Merely replacing a range event by a centred corridor of twice the
width would give a different leading constant and is not used.

### Right-continuous-model modification audit

The pinned Mathlib process/independence sources and the BrownianMotion
regularity modules were searched before introducing any new construction.
The directly relevant BrownianMotion APIs are

```text
IsRealQuasimartingale.cadlagModifReal_ae_eq_of_tendstoInMeasure
  (CadlagModification.lean:1401),
MeasureTheory.Martingale.cadlagModif_ae_eq
  (CadlagModificationBanach.lean:451).
```

Their premises include quasimartingale or martingale structure (and the
appropriate filtration properties), not only independent stationary
increments. The source permits stable-attraction indices with no finite
first moment; adding integrability of the original real process would
therefore strengthen the source assumptions. These APIs do not directly
close the desired modification theorem. The previously proved
`ae_isCadlag_of_rightContinuous_modification` transfers regularity once a
coordinatewise càdlàg modification exists; it does not establish existence.
No new moment, unproved quasimartingale premise or axiom has been added.
This is an explicit uncompleted formal proof obligation, not a claimed
counterexample or error in Mogul'skii's result.

### Proof preservation and verification

The former direct stable fixed-cut proofs and the original stable time-space
endpoint-block argument were recovered from
`ce794fed01c37d00bb25103ca591f6b762e0238f` as independent advisory entries
`LiteratureProofTest.Mogulskii1974.FixedCutCorridors` and `.EndpointBlocks`.
Their original arguments do not call the production replacements. Required
and advisory final run results are recorded below after completion. No
thesis source, PDF, dependency revision or `main` change is part of this stage.


### Complete-horizon stage verification results

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-horizon-checks
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-horizon-literature
```

The required run passed: 12,265 production build tasks, 179 Lean regressions
with their registered named axiom inventories, 67 tooling tests, visualizer
validation, 12 public-entry import-boundary checks and the general-layer
constraints, and Mathlib style on 1,936 production modules. The three new
independent-increment corridor owners are explicitly prohibited from
importing stable-process, Lévy-process, random-walk or BRW application layers.

Required wall time: 206.569 seconds; aggregate child CPU:
377.202 seconds. The independent sequential advisory run passed all
17 recovered literature entries, including both newly recovered direct
stable block arguments. Advisory wall time: 75.002 seconds;
aggregate child CPU: 89.748 seconds.

Toolchain: `leanprover/lean4:v4.36.0-rc2`; Mathlib revision:
`26573066084e6e2aa8526ea358bc43b66d96f970`. These are incremental local
measurements, not a cache-hit-rate measurement. Initial unsuccessful runs
remain under `.lake/mogulskii-whole-horizon-{full,final,verified}`: the first
two found the legacy regression's explicit NNReal-to-real normalization
conversion; after it was fixed, the third passed all Lean tests and found
an architectural entry list still naming the removed stable module. The
final commands above were rerun only after those issues and their focused
checks were resolved. Reports and full compiler/axiom output are retained
in the named ignored directories; no generated reports are committed.

## Range and open endpoint transfer (2026-12-02)

Rechecked original p. 763 immediately after (44): the upper bound invokes
Lemma 3 (31)--(32), and the lower bound invokes (33)--(34). Their events
are not interchangeable with the centered block in (44). In particular,
centered-corridor positivity does not itself identify an endpoint-window rate.

### Common law and probability comparisons

`IsLevyProcess.tendsto_scaledPathLaw_of_timeRatio` extracts the common law
convergence from the former inverse-time corridor proof. If
`mₙ/κ(xₙ)→a^α>0`, then

```text
Law(t ↦ X(mₙt)/xₙ) ⇒ Law(t ↦ aY(t)),  0≤t≤1.
```

It derives the rounded-block norming ratio and uses the existing functional
limit; neither tightness nor the displayed law convergence is an input.
`ProbabilityMeasure.tendsto_map_scalePath` owns the moved continuous-mapping
calculation, including zero and negative limiting multipliers. The original
corridor probability bounds now call this common law result, rather than
retaining a second norming/functional-limit argument. The independently
recovered reference inverse-time proof remains in the existing literature
entry; no additional parallel production proof or compatibility alias is added.

The canonical path-law identities in `Levy/PathLaw/Range` cover rational
oscillation events and unpinned open corridor/terminal-window events, including
zero physical horizon. They do not define a second path law.
`DomainOfAttraction/Corridor/BlockEvents` proves, for fixed `a>0`:

```text
Q(O(l/a,u/a;c/a,d/a)) ≤ liminf P(O(lxₙ,uxₙ;cxₙ,dxₙ) to mₙ),
limsup P(range to mₙ < w xₙ) ≤ Q(range < (w+δ)/a), δ>0.
```

Here `O` includes a positive uniform corridor margin and an open terminal
window. The range on the right is represented by the existing zero-start
range event of half-width `(w+δ)/(2a)`. The upper proof reuses the existing
closed-oscillation Portmanteau theorem; it does not replace range by a
centered corridor. The lower proof uses the open endpoint event directly.
Neither comparison requires two-sided mass, a moment, `xₙ/Bₙ→0`, or zero
mass on an event boundary.

### Stable reference endpoint rate

`Stable/SmallDeviation/EscapeRate/PathLaw/Endpoint` proves that the open
window has the *same* constant as the existing stable range rate. For
`-1<d<1`, `-1<c<b≤1`, and `r>0`, it gives

```text
a^(-α) log Q(O((d-1)r/a,(d+1)r/a;(d+c)r/a,(d+b)r/a)) → C/r^α.
```

The smaller `Ioc(c,(c+b)/2)` window is contained in `Ioo(c,b)`, which is
contained in `Ioc(c,b)`. Both bounding rates are calls to the existing
shifted endpoint theorem, and the supplied range limit identifies their
constant by uniqueness. Eventual positivity is proved before applying log
monotonicity. This avoids inferring open-window rates from endpoint
atom-nullity, and does not repeat the stable escape-rate argument.

### Exact remaining obligation

These are fixed-multiplier event transfers and the stable *reference* endpoint
rate. They are not yet the actual source range/window log rates along the
slow multiplier. A fixed-`a` eventual probability bound cannot simply be
substituted at `a=aₙ→∞`. The existing slow selector must preserve the range
upper comparison and all seven inner endpoint comparisons simultaneously,
together with its (43)--(44) conditions. The subsequent finite-window minimum,
covered-time logarithmic bounds, and spatial-width squeeze still have to be
assembled. Full-horizon constant identification, raw right-continuous-model
càdlàg modification existence, and remaining path-class geometry stay open.
No counterexample or source error is claimed. No thesis/PDF/main or dependency
revision is changed in this stage.

### Event-transfer stage verification

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-event-transfer-full
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-event-transfer-literature
```

Both processes and every reported step exited 0. The required run passed
12,273 production build tasks, all 180 Lean regressions with registered named
axiom inventories, 67 tooling tests, visualizer validation, 12 public-entry
import checks and general-layer boundaries, and Mathlib style on 1,940
production modules. The new regression checks zero limiting spatial scale
and zero physical horizon, and audits all nine added public declarations.
Required wall time: 321.775 seconds; aggregate child CPU:
615.338 seconds. The separate sequential advisory run passed all 17
literature entries, including the recovered inverse-time, fixed-cut and
endpoint-block arguments. Advisory wall time: 78.159 seconds;
aggregate child CPU: 89.820 seconds. These are incremental local
measurements, not cache-hit-rate measurements. Toolchain and Mathlib pin
are unchanged. Focused intermediate failures and their corrections remain
in ignored `.lake/mogulskii-{inverse-path-law,block-events,open-endpoint-rate}.log`;
only the final successful full and advisory reports support the pass claim.

## Full-horizon centered-corridor constant (2026-12-02)

The previously open common-selector and full-horizon constant steps are now
proved in the existing càdlàg Lévy model. The new public entry is
`HasIndepIncrements.corridor_logRate_of_stable_attraction` in
`DomainOfAttraction/Corridor/LogarithmicRate`. Its assumptions are exactly
the existing scalar attraction along `Bₙ`, source index-one sine centering,
`κ(Bₙ)/n→1`, `xₙ→∞`, `xₙ/Bₙ→0`, a specified strictly stable Lévy reference,
and `0<Fα(0)<1`. Its conclusion includes eventual positive source probability
and the actual limit

```text
κ(xₙ)/n * log P(fullSegmentCorridorEvent X 0 n (-xₙ) xₙ) → C < 0,
HasStableProcessEscapeRate α μ (reference unit-interval law) C.
```

The event controls all physical times in `[0,n]` with a uniform strict spatial
margin. It is not merely a statement about the integer skeleton. On checking
original p. 762 again, this centered rate is the counterpart of Lemma 4 (35);
(36) is the later shifted-corridor/range comparison, not the displayed
centered-rate formula. Theorem 4, §5, invokes the same proof chain.

### One selector, with all comparisons proved before selection

The existing `exists_slow_inverseTime_logRate` now accepts an internal
fixed-parameter eventual predicate. Its one invocation of the native
`Filter.exists_tendsto_slowDiagonal` retains that predicate together with
its original (43)--(44) conditions. For each fixed `0<ε<1/4`,
`BlockComparison` takes the finite intersection of:

* the range upper probability comparison with reference radius `1/(a-1)`;
  the freely chosen Portmanteau width slack is `2/(a-1)>0`;
* the seven open terminal-window log lower comparisons, only when the
  respective reference mass is positive.

`BlockRates` passes exactly this predicate to the original selector. Thus
`mₙ=kₙ⌊κ(xₙ)⌋`, `aₙ=kₙ^(1/α)`, the range comparison, all seven window
comparisons, and (43)--(44) use the same `kₙ`. For a different fixed `ε` the
selector may differ, as permitted in the subsequent spatial squeeze. No
fixed-`a` eventual statement is applied directly at `a=aₙ`.

The stable range rate at `1/(a-1)` has constant `C`, by the existing
radius-ratio theorem, since `(1/a)/(1/(a-1))→1`. The seven stable open window
rates are calls to the preceding stage's open-window theorem. Their negative
limits force their probabilities to be positive eventually. Only then are
the selected source comparisons applied. Each source open window is contained
in the source centered corridor, and that corridor is contained in the range
event of width `2xₙ`; the centered (44) rate supplies the other sides of the
logarithmic squeezes. This proves actual source range and window block rates,
all with constant `C`, without an atom-nullity or moment assumption.

### Finite minimum, terminal block and spatial squeeze

`Horizon` uses native `Finite.exists_min` to identify the attained minimum
of the seven source window masses. Finite intersection of the seven rate
neighborhoods proves its normalized log rate; finite intersection of their
positivity statements proves the minimum positive before taking logarithms.
Open windows are included in the existing half-open return events, so the
existing generic covering product applies. The two coefficients are

```text
(mₙ/n) floor(n/mₙ) → 1,
(mₙ/n) (floor(n/mₙ)+1) → 1.
```

The second retains the terminal covering block even when `n/mₙ` is integral.
The rate bounds are obtained by log monotonicity and the exact probability
power bounds, with all probabilities finite and the relevant lower masses
positive. There is no discarded end block in the lower bound.

For the lower bound on the original width, apply these same joint-block
results to `yₙ=xₙ/(1+4ε)`. The widened corridor is then exactly `(-xₙ,xₙ)`;
regular variation gives `κ(xₙ)/κ(yₙ)→(1+4ε)^α`. The resulting lower bounding
sequence tends to `C(1+4ε)^α`. As `ε↓0` this tends to `C`; the range upper
bound already has limit `C`. This proves the displayed full-horizon limit
and eventual source positivity. A Gaussian-reference regression consumes
that actual limit without assuming finite variance of the source increments.

### Remaining original-model boundary

The common slow-scale and full-horizon centered constant are no longer open.
At that stage, original-model càdlàg modification existence, terminal-left
prefix identifications and general path-class geometry were separate obligations.
The regularization obstruction is closed in the following 2026-12-03 section;
terminal-left and general path-class assembly remain open. This entry is not
called complete Theorem 4.
No thesis source, PDF, dependency revision or `main` change is included.

### Full-constant stage verification

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-full-constant-required
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-full-constant-literature
```

All commands and every reported step exited 0: 12,279 production build tasks,
180 required Lean regressions with named axiom verification, 67 tooling tests,
visualizer validation, import-boundary checks and Mathlib style on 1,943
production modules. The Gaussian consumer now tests the actual full-horizon
limit and eventual positive source mass without a source second-moment input.
Required wall time: 210.425 seconds; aggregate child CPU:
379.719 seconds. A subsequent comment-line wrapping change was rebuilt
successfully before the sequential literature run; no proof body changed.
All 17 independent literature entries passed. Advisory wall time:
63.409 seconds; aggregate child CPU: 78.060 seconds.
These are incremental local measurements; toolchain and Mathlib pin remain
unchanged. Focused development failures and the final successful logs are
retained under ignored `.lake/mogulskii-{joint-diagonal,block-comparison,block-rates,horizon-rates,full-rate}.log`
and the report directories above. Only successful final runs support the pass
claim; no theorem is certified by the tail of a failed compiler log.


## Right-continuous source model: moment-free regularization (2026-12-03)

The Russian original, §5, p. 764, assumes homogeneous independent increments
and a.s. right-continuous paths. Finite left limits are not an additional printed
assumption. Its earlier `D(0,1)` convention (p. 755) is a separate path-space
convention, including terminal-left behavior; it must not be silently imported
as a stronger sample-path assumption in §5.

The pinned Mathlib `HasIndepIncrements` supplies independence on deterministic
finite grids. The existing BrownianMotion quasimartingale/martingale càdlàg
modification entries require integrable coordinates or a quasimartingale input.
They do not apply directly to the source process, which can have infinite first
moment. The existing local `ae_isCadlag_of_rightContinuous_modification` only
transfers a previously constructed modification. None is used as an existence
assertion here.

### Proof, hypotheses and source-process identification

`HasIndepIncrements.ae_isCadlag_of_rightContinuous` now proves finite left
limits for the original process itself, in a complete normed additive commutative
group with measurable subtraction and measurable open sets. Inputs are the
probability measure, stationary independent increments, coordinate a.e.
measurability, and a.e. right continuity. Zero start, scalar attraction,
state-space separability and all moment assumptions are absent.

1. Right continuity at zero gives, for each `a,η>0`, a common `T>0` with
   `P(a<‖X(d)−X(0)‖)≤η` for every `d≤T`. This uses native a.e.-to-in-measure
   convergence on real-valued norms, not Bochner integrability or separability
   of the state space.
2. The existing moment-free Ottaviani inequality gives a fixed positive mass
   for the bounded-maximum event on some `[0,T]`. If `kd≤T`, that event forces
   all adjacent grid increments to have norm at most `a`. Native independence
   and stationary laws give
   `1/2 ≤ P(‖X(d)−X(0)‖≤a)^k`. Taking logarithms and using
   `log g≤g−1`, followed by `k=floor(T/d)`, gives `P(a<‖X(d)−X(0)‖)≤2d/T`
   for `0<d≤T/2`. Stationarity includes every deterministic start. The zero
   duration is treated separately. Another Ottaviani application gives a
   uniform short-maximum bound `Cd`. No random-time increment identity is used.
3. Ordered dense observations in the existing two-excursion proof use only
   right continuity. Their owner is now `Topology/Order/DenseObservations`,
   and the all-times inequality is in `TwoExcursions/RightContinuous`; the
   replaced càdlàg-only modules and declaration names are removed, without aliases.
   The double-excursion definition now accepts arbitrary functions.
4. On `m+1` overlapping deterministic windows, the interior failure probability
   is at most `(m+1)(2C/m)^2→0`. Paths with no admissible window are contained
   in each failure event. Countably many tolerances give vanishing pathwise
   double excursions outside one null set. Outer measures suffice; no separate
   measurability of the uncountable-time failure event is assumed.
5. If values were not Cauchy on the left of a time, every left neighbourhood
   would contain a separated pair. Two successive such pairs violate the
   double-excursion bound on a sufficiently short interval. Completeness gives
   the finite left limit, including at the terminal time. This does not invoke
   the oscillation-partition converse, which already assumes càdlàg paths.
6. Integer horizons, parametrized by `[0,1]`, give a countable full-measure
   intersection. Clamped affine clocks transfer these local left limits to all
   finite nonnegative times. The original process is therefore a.e. càdlàg
   and is its own modification. With zero start, stationary laws also give
   coordinate a.e. measurability, so `IsLevyProcess.of_rightContinuous` has
   no separate measurability input.

The sole public centered rate entry is now
`HasIndepIncrements.corridor_logRate_of_stable_attraction`. It explicitly accepts
zero start, stationary independent increments and a.e. right continuity,
constructs the existing Lévy predicate, and runs the unchanged rate argument.
The Gaussian-reference regression now consumes these raw hypotheses. There is
no second rate proof and no compatibility alias. The previous eventual
short-maximum adapter also calls the extracted fixed-window inequality instead
of retaining a duplicate Ottaviani calculation.

### Exact remaining boundary

This closes the right-continuous-to-càdlàg obstruction and the centered rate
for the original model. It does **not** claim Theorem 4 for general path classes:
the remaining terminal-left prefix conventions and the moving/general path-class
geometry still require assembly. No new first moment, boundary-nullity,
regular-variation or scale assumption has been added to bypass those obligations.


### Regularization-stage verification

```text
python3 scripts/check.py --public-api --output-dir .lake/mogulskii-right-cont-required
lake build Probability.Process.Levy.DomainOfAttraction.Corridor.LogarithmicRate
python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-right-cont-literature
```

All process exits and every reported step returned 0. Required checks covered
12,293 production build tasks, 181 Lean regressions with the single-registry
axiom audit, 67 tooling tests, visualizer validation, import boundaries, and
Mathlib style on 1,950 production modules. Named declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The final line wrapping was
rebuilt before the sequential advisory run; no mathematical proof changed
following the required run. All 17 literature entries passed.

Required wall time was 259.083 seconds, aggregate child CPU 453.370 seconds.
Advisory wall time was 74.009 seconds, aggregate child CPU 91.487 seconds.
These are incremental local measurements on Lean `v4.36.0-rc2` with Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`. Focused development failures and
final successful logs remain under ignored `.lake/right-cont-*.log`; only the
successful final runs justify these pass claims. Thesis sources, PDFs,
dependency pins and `main` are unchanged.


## Source endpoint, prefix and path-class bridge (2026-12-03)

### Original definitions and minimal remaining obligations

The Russian original p. 755 defines `D(0,1)` to be right-continuous before
`1` and left-continuous at `1`, with no discontinuities of the second kind.
Equation (5), p. 756, defines the discrete path on cells with `k=0,...,n−1`;
its terminal-left value omits the final increment. Theorem 4, p. 765, instead
uses the actual process `ξ(nt)/x(n)` for `0≤t≤1`. One cannot transfer the
integer-step convention literally to this continuous-time process.

On p. 757, (9) is the pointwise-strict finite-step corridor, (10) its width
energy, (11)--(12) finite unions with positive minimum energy, and (13) the
inner/outer corridor approximation class. Theorem 4 says to repeat Theorem 1's
proof, not to identify these events with positive-uniform-clearance corridors.
The minimum chain, after the already proved source centered rate, is:

1. **Representation (now proved).** Identify actual scaled paths and prefixes
   at every fixed nonnegative real horizon, including the terminal coordinate;
   identify the terminal-left convention and its relative source domain.
2. **Finite-partition source rates (still open).** For a deterministic cell of
   physical length `Tₙ/n→ℓ>0` and spatial scale `xₙ`, prove the upper range
   rate and the lower corridor/endpoint rate. The lower primitive must be
   uniform for starting points in the compact endpoint cores used by the
   existing partition geometry. In finite real bounds `l<u` with fixed
   interior terminal interval `J`, the target coefficient is
   `C ℓ / ((u−l)/2)^α`; ordinary fixed-start convergence alone is insufficient
   for a random incoming endpoint. The normalization is `κ(xₙ)/n`.
   Noninteger cell horizons are included, rather than rounded without a
   proved error bound. Infinite boundary cells are handled by the existing
   finite-width inner approximation and finite-width selected upper cells.
3. **General path classes (existing assembly, not a substitute for step 2).**
   Reuse the finite-cell independence/product geometry, exact width energy,
   finite unions and relative vanishing-energy-gap approximation from
   Theorems 1--3. The final energy is the same `Hα(G)`, and its coefficient
   in normalization `κ(xₙ)/n` is `C·2^α·Hα(G)`. Do not assume these `M₂`
   rates as a new source hypothesis and claim Theorem 4 complete.

### What the representation proofs establish

`prefixPath r f (u)=f(ru)` uses `CadlagPath.compMonotoneContinuous`. Its
measurability follows from the existing rational-evaluation embedding and
measurable coordinate evaluations. No new law or path representation is defined.
For every real `T≥0` and `r∈[0,1]`,

```text
(unitIntervalPathLaw T).map (prefixPath r) = unitIntervalPathLaw (T r).
```

This includes zero prefixes and noninteger physical horizons. Every real
spatial factor commutes with prefixing. The regression checks horizon `3/2`
and prefix `2/3`, which gives physical time `1` exactly, without a floor.
The simultaneous canonical path identity formerly private in `PathLaw/Range`
is now owned by `PathLaw/UnitInterval`; finite-evaluation and range proofs
reuse it. The canonical zero-start argument is shared with `Corridor`.

The existing `ae_leftLim_eq_eval` now supplies `ae_continuousAt` at every
fixed deterministic `T`, including zero. Composing with the affine clock
makes the horizon path a.s. continuous at `1`, so terminal-left modification
fixes the path. This is a proved absence of a jump at a fixed time, not an
assumed zero mass for a corridor's path-space boundary. Each fixed horizon
may have its own exceptional set; native `ae_all_iff` combines countably many
deterministic horizons and spatial factors. No claim is made simultaneously
for all real times of a jump process.

Restriction and terminal-left modification do **not** commute for arbitrary
paths: for `f(u)=floor(2u)` and `r=1/2`,
`prefix(r,terminalLeft(f))(1)=1`, whereas
`terminalLeft(prefix(r,f))(1)=0`. The regression proves this inequality.
In particular, arbitrary prefixes do not preserve the terminal-left domain
pointwise. The Lévy law at each fixed prefix horizon supplies the correct
a.s. identification and full mass on the Borel domain `D₀`.

For every path set `G`, without a measurability assumption, terminal-left
and actual canonical source events have the same outer and inner probabilities
on the **original** probability space. `innerMeasure_mono_ae` and
`innerMeasure_congr` prove the required general inner-measure fact without
measure completeness or finiteness. This does not assert that a pushforward's
outer value on an arbitrary nonmeasurable set equals the original-space
preimage probability: `HasLaw.measure_eq` is used only with measurable sets.
The `M` conclusion must retain its inner/outer approximation argument.

### Probability factors and actual rate consumption

`HasLaw.iIndepFun_iff` transports independence of any family of measurable
observations through an a.e.-measurable realization; no finite/countable index
restriction, topology or measurable inverse is required. The proof uses native
finite-event factorization and `HasLaw.measure_eq`. The pinned Mathlib native
interfaces were checked first (`iIndepFun_iff_measure_inter_preimage_eq_mul`,
`HasLaw.comp_of_hasLaw_comp`, `iIndepFun_iff_hasLaw_pi_pi`); no alternative
independence or law predicate is introduced.

`HasIndepIncrements.of_hasLaw_observation` applies this to finite increment
grids. `HasStableClockIncrements.law_of_pathMap_ae` now calls it instead of
repeating its own law/product calculation; the stable increment-law part of
that theorem is unchanged. General `unitIntervalPathLaw_indepIncrements`
then allows the existing nonuniform half-open common-cell range product
bound to be applied directly to a general source Lévy law. The regression
constructs this bound through the existing partition API; it does not supply
cell energy rates as assumptions or rename a stable law as the source law.

The already proved centered rate is also consumed, with its same `C`, for
`terminalLeftPath(scalePath(xₙ⁻¹)(pathMap(X(n·))))` in the uniform-clearance
corridor `(-1,1)`. That regression uses actual source assumptions and the
existing rate theorem, law identity and event equality. It is a representation
transfer, not a repeated proof of the centered rate. The direct pointwise
strict `M₂` corridor rate has **not** been inferred from it: a càdlàg path
can approach a boundary in an unattained left limit. The deterministic
constant-corridor objects/comparisons have been moved to their topological
owner and are shared with the stable proof, preserving that distinction.

### Current exact proof boundary

Original-process regularization, terminal-left identification, arbitrary real
prefixes, canonical-law independent increments, and the nonuniform-cell
probability factorization bridge are closed. The source local endpoint-core
logarithmic lower estimate and finite-partition energy limits in step 2 are
not yet proved. Existing stable-process energy estimates use stable scaling;
they cannot be applied to the domain-of-attraction source process merely
because its path law has been constructed. No new moment, no-atom,
width-separation or time-scale hypothesis has been added to bypass this gap.
The complete general path-class Theorem 4 remains open.

### Verification of this stage (2026-12-03)

Pinned toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`; dependency pins unchanged.

- `python3 scripts/check.py --public-api --output-dir .lake/mogulskii-prefix-required`:
  actual process exit 0; all six steps exited 0. Production build completed
  12,307 tasks; all 182 required Lean entries and their reviewed axiom reports
  passed, as did 67 tooling tests, import boundaries and style for 1,957 modules.
  Total wall 336.462s; aggregate child CPU 659.092s.
- After correcting only module-header inventories/status prose during the check,
  `lake build Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Theorems`
  exited 0 (8,268 tasks), rebuilding the affected stable-rate and index modules.
- `python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-prefix-literature`:
  actual process exit 0; all 17 independent advisory entries passed. Total wall
  82.421s; aggregate child CPU 106.410s.

The reports and compiler logs remain ignored under `.lake/`. No thesis source,
PDF, dependency pin or `main` branch is modified. These checks certify the
statements implemented above, not the still-open finite-partition rate.

## Uniform starting cores on slow source blocks (2026-12-03)

### Source route and bounded implementation choice

Theorem 4, §5, p. 765 invokes the preceding block proof; Lemma 3 (31)--(34),
pp. 761--763, supplies its window comparisons. The existing proof already
retained the range upper comparison and seven endpoint comparisons before
choosing one slow multiplier. Rebuilding that selector or a new path-law
convergence argument would repeat its core work. Instead, the same selector
now retains an arbitrary finite family of translated corridors of the same
width, with arbitrary interior terminal windows. The original seven windows
are its instance in `Horizon`, with their endpoint-bin geometry unchanged.
The probability upper bound for a translated corridor is its range event,
not a centered-corridor inclusion (which would be false). All fixed-family
eventual bounds are intersected before selecting the growing multiplier.

### Exact implemented statement and proof

`IsLevyProcess.exists_slow_uniformReturn_log_lower` retains scalar stable
attraction, its inverse normalization, the original index-one sine condition,
`xₙ→∞`, `xₙ/Bₙ→0`, and two-sided stable mass. It adds only explicit geometry
for the requested event: `w>0`, an open-cover
radius `δ>0` with `w+δ≤1`, and a separately chosen interior terminal subwindow
`-w<v₁<v₂≤w` with `l+δ≤v₁` and `v₂≤u−δ`. The target terminal window may
extend to, or beyond, a corridor boundary; it need only contain such a subwindow. There is no new moment, boundary-nullity or input source rate.

The conclusion constructs the same stable range constant `C<0`, deterministic
integer block times `mₙ→∞` with `mₙ/n→0` and `κ(xₙ)/mₙ→0`, and one positive
sequence `pₙ` such that, eventually simultaneously for **every** `-w<z<w`,

```text
pₙ ≤ P(fullSegmentCorridorReturnEvent X 0 mₙ
          ((-1-z)xₙ) ((1-z)xₙ) ((l-z)xₙ) ((u-z)xₙ)),
κ(xₙ)/mₙ * log pₙ → C / w^α.
```

The event controls `z xₙ + (X_s−X_0)` with a positive uniform corridor
margin and an open terminal window. It is not merely a pointwise-strict
corridor. Mathlib's `totallyBounded_Ioo` and
`Metric.finite_approx_of_totallyBounded` give finitely many centres
`zᵢ∈(-w,w)` with `|z−zᵢ|<δ` for every `z∈(-w,w)`. No compactness,
closedness or separate measurability assumption on a starting subset is needed.
The prototype increment corridor is `(-zᵢ−w,-zᵢ+w)xₙ`, with terminal
window `(v₁−zᵢ,v₂−zᵢ)xₙ`. Its containment in the target for every start
in that cover element follows from `w+δ≤1`; it uses the existing deterministic
segment-event monotonicity and holds at every real time, including endpoints.
The prototype family uses spatial scale `w xₙ`, so each source block log rate
is `C` at that scale. Taking the attained finite minimum preserves this
limit, and regular variation `κ(w xₙ)/κ(xₙ)→w^α` gives `C/w^α`.
The finite family is nonempty because it covers zero (`w>0`). In particular,
any compact starting core contained in this inner interval is covered, but
compactness is not a theorem hypothesis.

The generic finite-minimum argument has been moved from the old private
seven-window helper to `Asymptotics.tendsto_mul_log_iInf`. It needs neither
positive probabilities nor a sign restriction on its arbitrary normalizer;
positivity of this source lower sequence is proved separately. The stable
centered/range constant identification is also shared rather than copied.

### Remaining proof boundary

This closes the uniform-start lower bound **on the selected slow blocks**.
It does not supply the endpoint rate for an arbitrary prescribed local horizon
`Tₙ/n→ℓ>0`, nor a terminal remainder of noninteger length. Restricting a longer
block retains its corridor but does not retain its terminal window; a ratio of
horizons tending to one alone is therefore insufficient. Those cell bounds
(and their finite-partition energy assembly) remain open. The existing real-time
prefix identities and arbitrary-target inner/outer equalities remain available;
they are not themselves logarithmic rate estimates. Complete Theorem 4 is not
claimed. The implemented proof follows the finite-cover/window-shrinking route
and introduces no alternative asymptotic strategy.

For the remaining noninteger fixed-multiplier comparison, a bounded final
interval is a potentially shorter bridge than a new J₁ restriction theorem:
compare with the ceiling horizon in a narrower terminal window, and exclude
a terminal increment larger than `η xₙ`. The fixed-unit càdlàg range tail
vanishes as `xₙ→∞`. This comparison must be proved at a fixed multiplier,
where the stable reference window has positive fixed mass, before the slow
diagonal. Subtracting an unspecified `o(1)` error from an already exponentially
small source block probability would not justify a relative or log bound.
This bridge is a remaining proof obligation, not an added theorem assumption.

The public geometry was audited once more before submission: the inner
terminal interval is independent of the starting-cover radius. Reusing
`(l+δ,u−δ)` as the only prototype interval would impose an unnecessary
coupling and exclude some windows reaching a corridor boundary. Separate
`innerLower, innerUpper` remove that restriction. The required regression now
checks both a narrow terminal window and a window reaching both corridor
boundaries, together with the same compact starting interval. It also checks
the inner-probability consequence at a noninteger physical time using existing
null-measurability, without claiming the remaining noninteger rate estimate.

The bounded-duration tool for that remaining bridge already exists and should
be reused: `HasStationaryIncrements.eventually_uniform_measure_smul_increment_le`
and `tendstoInMeasure_smul_increment_of_bounded_duration` in
`Probability/Process/StationaryIncrements/Convergence.lean`. They require no
independence or moments and allow arbitrary deterministic starting times. The
remaining work is the prefix-and-terminal-window event comparison, ceiling-time
ratio bookkeeping, and the open-window limit, not a new short-increment theorem.
At fixed multiplier, use an inner endpoint interval, bound the bounded-duration
terminal increment by its margin, and only then take the finite-family eventual
intersection and slow diagonal. The noninteger *scalar* remainder is also already
handled by `Levy/DomainOfAttraction/RealTime`; it is not a whole-path rate theorem.

### Final verification of the unrestricted inner-core interface

The final run follows both geometric interface weakenings above. Toolchain
`leanprover/lean4:v4.36.0-rc2`, pinned Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`; no dependency changes.

- `python3 scripts/check.py --public-api --output-dir .lake/mogulskii-uniform-open-required`:
  actual process exit 0, all six steps exit 0. Full production build: 12,309
  tasks; all 183 required Lean regressions and reviewed axiom inventories pass.
  All 67 tooling tests, import boundaries and style for 1,958 modules pass.
  Total wall 210.579s, aggregate child CPU 385.240s.
- `python3 scripts/check.py --scope literature --output-dir .lake/mogulskii-uniform-open-literature`:
  actual process exit 0; all 17 independent advisory entries pass. Total wall
  62.450s, aggregate child CPU 78.305s.

Compiler diagnostics and reports, including intermediate implementation checks,
remain ignored under `.lake/`. These checks do not certify the still-open
prescribed-horizon or finite-partition source rates. Thesis sources and PDFs,
`main`, dependency pins and external library sources are untouched.


## Real physical horizons and bounded terminal increments (2026-12-03)

### Completed mathematics

The previous fixed-multiplier bridge is now proved. The existing endpoint
liminf and range limsup entries accept arbitrary nonnegative real times
`tₙ/κ(xₙ)→a^α`. Time divergence is derived, not assumed. For the lower bound,
round up, shrink the open endpoint interval by η, and intersect with the event
that the increment between the target and ceiling time has norm less than ηxₙ.
The existing stationary bounded-duration convergence in measure makes its
complement vanish. This is an absolute probability comparison at fixed a;
only afterwards is the slow selector applied. Exhausting the open interval
removes η without atom-nullity. For the range upper bound, restrict the longer
full-path event to the floor horizon. Rational observations at different
horizons need not nest; right continuity extends their bound to all times.

The original full-horizon centered-corridor proof, rather than a second rate
implementation, now proves eventual positivity and
`κ(xₙ)/n * log P(corridor to Tₙ, ±xₙ)→ℓ*C` for every nonnegative real horizon
sequence `Tₙ/n→ℓ`. The same slow blocks and seven windows are used. Complete
blocks have count `⌊Tₙ/mₙ⌋`; the lower cover retains one extra block. Both
covered durations divided by n tend to ℓ, and the existing spatial squeeze
removes the enlarged lower corridor. No positive ℓ, source moment, additional
scale, boundary-nullity or target-tightness premise is added. Real block-count
limits are the primary reusable theorem; their Nat cases derive from it.

Regressions check a fixed-multiplier time `mₙ+1/2`, a full source horizon
`n/2+1/3` with rate `C/2`, arbitrary source prefix-law transfer, and a deterministic
counterexample to preserving a terminal window under bare prefix restriction.
The dense-observation tool is generalized to pseudometric states and right
continuity in its topology owner, removing its former càdlàg-real proof.

### Remaining mathematical obligations

The centered real-horizon rate is not yet the uniform-start endpoint-window
logarithmic rate at prescribed cell horizons. Restriction preserves a corridor
but can lose its terminal window. Finite-partition energy rates and the general
M-class approximation therefore remain open. Complete Theorem 4 is not claimed.

The shortest next route appears to reuse the existing stable endpoint-bin proof
(`Stable/SmallDeviation/EndpointComparison`) with source slow steering blocks:
entrance and exit costs have normalized logs tending to zero because their
durations are o(n); the middle residual real horizon has the centered rate just
proved. A finite endpoint-bin cover and the existing fixed-cut return product
inequality suffice; disjoint bins, a new Markov framework and source exact stable
scaling are unnecessary. Uniform starting cores require an explicit entrance
step and interior margin hierarchy. This is a proof plan, not a proved interface.

### Verification of the real-horizon interfaces

Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`; no dependency or vendor changes.

- Full public-API check (`.lake/mogulskii-real-required`): actual process exit 0; all six steps exit 0. Production build: 12,309 tasks. All 183 required Lean entries and their reviewed axiom inventories pass, as do 67 tooling tests, import boundaries and style for 1,958 production modules. Total wall 518.358s; aggregate child CPU 1050.048s.
- Independent literature check (`.lake/mogulskii-real-literature`): actual process exit 0 and all 17 advisory entries pass. Total wall 87.939s; aggregate child CPU 103.375s.

The three focused source regressions (`BlockEvents`, `LogarithmicRate`,
`PathPrefixes`) also exit 0. Logs and reports remain ignored under `.lake/`.
These checks certify the statements above, not the still-open prescribed-window
or finite-partition rates. Thesis sources/PDFs and `main` remain untouched.


## Finite endpoint cover and source terminal steering (2026-12-03)

The proof follows the existing finite endpoint-bin argument in
`Stable/SmallDeviation/EndpointComparison`, substituting already-proved source
slow steering for stable exact scaling. Its reusable deterministic-cut core is
now in `IndepIncrements/Corridor/Concatenation`:

- A finite open-window cover of all prefix endpoints and a common continuation
  lower bound q give `q P(prefix corridor) ≤ #F P(full return)`. The prefix
  corridor may be narrower than the target corridor. Overlap is allowed: the
  union bound is enough. Each term uses the existing `measure_fullReturn_ge_return_mul_return`.
- Covering normalized endpoints in `[-r,r]` by radius ε gives one positive
  finite cardinality valid for every spatial scale and deterministic cut.
  The target corridor is widened from half-width 1 to `1+ε`, and its terminal
  interval from `(l,u)` to `(l−ε,u+ε)`. These geometric costs are explicit;
  they have not been silently removed.

The original `exists_slow_uniformReturn_log_lower` construction now proves
`κ(xₙ)/n log pₙ→0` as well as its local rate: multiply the local normalized
log by `mₙ/n→0`, using eventual positivity of mₙ for cancellation. No new
moment, finite-prefix positivity or probability-relative error assumption is
introduced. `Corridor/EndpointComparison.exists_slow_endpoint_comparison`
instantiates the finite cover with this actual source process. For the same
mₙ=o(n), positive pₙ and fixed finite N, eventually every real `T>mₙ` obeys

`pₙ P(corridor to T−mₙ, ±r xₙ) ≤ N P(return to T, ±(1+ε)xₙ,
 ((l−ε)xₙ,(u+ε)xₙ))`.

The terminal source law is transferred by the existing stationary-segment
identity, with independence used at the deterministic cut T−mₙ only. The
statement therefore applies directly to noninteger requested horizons; it
neither assumes a strong Markov property nor postulates a transition kernel.
The source regression checks common cardinality, arbitrary real total horizons,
a positive slow block, and zero full-horizon log cost, for explicit interior
and enlarged terminal windows. Existing core and boundary-reaching-window
regressions still use the sole original construction.

Still open: combine this endpoint comparison with the centered rate at the
residual real horizon, control the finite cardinality after logarithmic
normalization, prepend uniform-start entrance steering, and remove spatial
margins. The prescribed-horizon uniform endpoint log rate, finite-partition
energy bounds and general M-class assembly are not yet claimed. This round
closes the deterministic-cut cover and actual-source terminal comparison,
not that full assembly. Native Mathlib finite-cover, finite-union measure and
ENNReal sum/multiplication APIs are reused. The stable bin-dependent-time proof
is not forced through a common-time interface by adding hypotheses.

### Verification of endpoint-cover and steering-cost changes

Toolchain `leanprover/lean4:v4.36.0-rc2`; pinned Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`, with no dependency changes.

- Public-API full check (`.lake/mogulskii-steering-required`): actual process exit 0; all six steps exit 0. Build succeeds with 12,311 tasks, all 183 required Lean entries and reviewed axiom inventories pass, and all 67 tooling tests, import boundaries and style for 1,959 modules pass. Total wall 323.815s; aggregate child CPU 626.211s.
- Independent literature check (`.lake/mogulskii-steering-literature`): actual process exit 0; all 17 advisory entries pass. Total wall 70.918s; aggregate child CPU 87.883s.

The focused independent-increment corridor and source uniform-return regressions
also exit 0. Reports and compiler diagnostics stay ignored under `.lake/`.
This verifies the comparison and cost statements, not the remaining endpoint
rate assembly. Thesis sources/PDFs, `main`, vendor sources and pins are untouched.


## Prescribed real-horizon uniform endpoint rate closed (2026-12-03)

### Exact source statement and assumptions

`HasIndepIncrements.endpoint_logRate_of_stable_attraction` retains the raw
right-continuous, a.s. zero-start stationary independent-increment source.
Its assumptions are scalar uncentered stable attraction along Bₙ, the original
index-one sine centering, `κ(Bₙ)/n→1`, `xₙ→∞`, `xₙ/Bₙ→0`, and two-sided
stable mass `0<Fα(0)<1`. At any nonnegative real physical horizon sequence
`Tₙ/n→ℓ>0`, and for every fixed `0≤s<1`, source full-corridor/endpoint
probabilities are uniformly eventually positive and their normalized logs
converge uniformly on z∈[-s,s] to `ℓ*C`. The corridor has absolute bounds
±xₙ after adding starting position zxₙ; the terminal absolute interval is
(lxₙ,uxₙ). Only `max(-1,l)<min(1,u)` is required. In particular windows may
reach or extend beyond the corridor boundaries. The native
`TendstoUniformlyOn` statement also controls varying deterministic starts zₙ
remaining in the core. C is exactly the existing stable range escape constant.

These are uniform-margin full-path corridors, as in the existing
`fullSegmentCorridorReturnEvent`; they are not silently replaced by arbitrary
pointwise-strict path events. No new source moments, regular-variation inputs,
boundary atom-nullity, target tightness, global finite-prefix positivity,
Markov law or random-time independence is assumed. Positive limiting duration
is needed for arbitrary windows: Tₙ=0 and a window excluding zero is a direct
counterexample to blanket positivity at ℓ=0. The existing centered corridor
rate still allows ℓ=0 under its own unchanged statement.

### Same proof route, now assembled

1. The terminal cover comparison uses the same slow source steering block.
   Its zero normalized log cost is retained, and `κ(xₙ)/n→0` is derived from
   the same slow-block ratios, not added as a hypothesis.
2. Apply the existing source centered rate at the actual residual real horizon
   Tₙ−mₙ. The positive-density real subtraction lemma identifies its density
   as ℓ; natural-number subtraction specializes the same result. Identify C
   with the reference constant by native uniqueness of limits.
3. Convert the finite-cover product inequality to a logarithmic lower bound.
   Positivity and finiteness are proved before applying log; the finite
   cardinality contributes `(κ(xₙ)/n) log #F→0`. The lower sequence tends to
   `ℓ*C/r^α` before the explicit spatial squeeze.
4. Use a smaller spatial scale xₙ/(1+η), prefix radius 1−4η, and inner terminal
   window (l+2η,u−2η). Its enlarged corridor is exactly the requested corridor;
   its terminal interval is included in the requested interval. Regular
   variation gives the lower coefficient `(1+η)^α ℓ*C/(1−4η)^α→ℓ*C`.
   This proves the centered-start endpoint rate through the original centered
   upper bound, with no new public parallel interface.
5. For the whole fixed starting core, the same slow entrance construction
   ends in a tiny central window. The continuation then uses width (1−η)xₙ
   and window ((l+η)xₙ,(u−η)xₙ). Fixed-cut product/translation identities give
   one lower sequence independent of z. Its limit `ℓ*C/(1−η)^α` tends to
   `ℓ*C`. The original range-block upper sequence now bounds all translated
   corridors of width 2xₙ, so it is uniform in z without another upper proof.
6. For arbitrary overlapping terminal windows, select one strictly interior
   subwindow for the lower bound and use monotonicity. Both strict-window
   endpoint cases are handled without equality of open/closed probabilities.

The four focused regression entries include varying deterministic starts,
a boundary-reaching window, an index-two limit without finite source variance,
the physical horizon n/2+1/3, a terminal window extending outside the tube,
and the zero-time obstruction. Public statements add no UI or target-rate input.

### Remaining scope and next assembly

The requested cell-level uniform endpoint rate is closed. Complete Theorem 4
is still not claimed. The next direct dependency is the actual-source finite
partition product/energy assembly on its canonical path law, followed by the
existing finite-union and relative-M approximation machinery. Existing
`Process/Path/PathClass/StepCorridor/Probability/Partition/{Independence,Range}`,
`Topology/Cadlag/Skorokhod/PathClass/StepCorridor/Partition/LowerCores`, and
`MeasureTheory/Measure/CadlagPath/PathClass/StepCorridor/Partition` already own
the generic independence, geometry and energy approximations. The stable
`Partition/Lower/Kernel` uses exact stable scaling and must not be substituted
for the source rate. Its left-open/right-closed cell windows may use the new
open-window lower bound by inclusion; an atom-nullity premise is unnecessary.
The source finite-cell upper/lower products and their energy identification
have not yet been instantiated. No new Markov framework is called for.

The existing native escape constant uses a half-width convention. A cell of
full width d and time density ℓ contributes `ℓ*C/(d/2)^α = C*2^α*ℓ/d^α`;
the source finite-partition assembly must retain this normalization when it
connects to the existing energy modules.

### Final verification of the prescribed-horizon endpoint rate

Toolchain `leanprover/lean4:v4.36.0-rc2`; Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`. No dependency changes.

- Public-API full check (`.lake/mogulskii-endpoint-required`): actual process exit 0; all six steps exit 0. Full build: 12,319 tasks. All 184 required Lean entries and their reviewed axiom inventories pass; all 67 tooling tests, import boundaries and style for 1,963 production modules pass. Total wall 346.423s; aggregate child CPU 676.181s.
- Independent literature check (`.lake/mogulskii-endpoint-literature`): actual process exit 0; all 17 advisory entries pass. Total wall 83.454s; aggregate child CPU 95.889s.

The focused `EndpointLogarithmicRate`, `UniformReturn`, `LogarithmicRate` and
`PathPrefixes` regressions also exit 0. Diagnostics/reports remain ignored in
`.lake/`. These checks certify the uniform endpoint statement above, not the
still-open finite-partition or M-class conclusion. Thesis sources/PDFs, main,
vendor sources and dependency pins are untouched.


## Actual-source finite partition products and lower energy (2026-12-03)

Theorem 4 reuses the finite-partition argument of Theorem 1, (15). The actual
source cell, not a stable substitute, is now identified at real duration
`n*Δᵢ` in `Levy/PathLaw/Partition/Return`. The arbitrary power normalization
in the cell coordinates cancels the reciprocal cell factor in the event.
`DomainOfAttraction/Partition/Return` applies the prescribed-horizon endpoint
rate to this law. For `lo<0<hi` and `lo<a<b<hi`, its Ioc return event is
sandwiched between the open windows `(a,b)` and `(a,b+1)`. Both have the same
rate, so no endpoint atom hypothesis is needed. The local normalized log rate
is `C*Δᵢ/((hi-lo)/2)^α`, with eventual positive probability.

`Partition/Lemmas/Lower` combines these local rates through existing strictly
intersecting knot cores and a finite independent product. Incoming core radii
are contracted to zero; zero start and every common-knot constraint are
retained. `Partition/Energy` chooses the existing finite inner-width geometry
and uses `tendsto_commonPartitionApproxRate` to identify the limit with
`C*2^α*(c.energy α).toReal`. Infinite-width cells are approximated by finite
widths tending to infinity. The constant C uses half-width one, so the factor
`2^α` is essential when writing the energy using full boundary width.

This is only the lower rate for the existing continuous-admissible
step-corridor object. Its `StartAdmissible` and `TraceSeparated` consequences
are derived internally, not repeated as public premises. It is not a two-sided
finite-partition rate or complete Theorem 4. The upper half still needs the
actual-source half-open cell-range comparison, before finite unions and the
general M-class approximation can be assembled. No new source moment,
boundary-nullity, or target convergence premise was added.

Ownership was corrected instead of duplicating the stable lower proof.
Power-normalized paths and return geometry now belong to the deterministic
Topology partition owner. Cell independence and product lower bounds belong
to `Probability/Process/Path/.../Partition/{Scaling,Lower}` and assume only
independent increments and a.s. zero start where needed. Stable rate kernels
remain under Stable and call these generic results. The varying-measure
finite-product log transfer belongs to `Probability/MeasureTheory/FiniteProduct`.
Removed stable-only owner modules have no forwarding aliases. The prescribed-width source assembly is private; finite-core source assembly
is internal to `Partition/Lemmas/Lower`. The two cross-file deterministic support
lemmas share the single Topology partition `Lemmas/` group.


Verification for this checkpoint: `scripts/check.py --public-api` completed
with all six steps at exit 0 (`.lake/mogulskii-partition-final3-required`):
67 tooling tests, the 12,329-job production build, visualizer validation,
185 required Lean entries with axiom checks, import boundaries and Mathlib
style over 1,968 production modules. The subsequent independent literature
run also exited 0 (`.lake/mogulskii-partition-final-literature`, 17 entries).
The new required entry `Probability/Process/Levy/PartitionEnergy` exercises
the public energy signature without repeating start/trace consequences and
audits the generic product, source cell-law/rate and final energy declarations.
Thesis sources, PDFs, dependency pins and main were not changed.


## Actual-source finite-partition upper and matching energy rate (2026-12-03)

The finite-step case now closes. `IsLevyProcess.tendsto_corridorLog_eq_energyRate`
returns eventual positive `pₙ` and

```text
κ(xₙ)/n * log pₙ → C*2^α*(c.energy α).toReal,
pₙ = unitIntervalPathLaw(X,n) {f : scalePath(1/xₙ,f) ∈ corridorSet(c)}.
```

Its source, reference, scalar attraction, sine-centering (when α=1), inverse
norming and small-scale premises are unchanged from the lower theorem. It
accepts only the native `ContinuousAdmissibleStepCorridor`; start and trace
admissibility are derived. No event-positivity, extra moment, boundary-event
nullity or target-convergence assumption is added.

The upper proof follows the original independent range-block route:

1. `HasIndepIncrements.measure_set_le_pow_rangeBlocks` generalizes the existing
   complete-corridor calculation to any event with an a.e. uniform full-horizon
   oscillation bound. The old corridor theorem derives from it. Source rational
   range events obtain that bound through the existing canonical realization,
   giving `IsLevyProcess.measure_range_le_pow_rangeBlocks` without a second
   independent-block proof.
2. `Lemmas/LogarithmicRate/Horizon` exposes the range inequality alongside the
   translated-corridor inequality, with the *same* slow selector, block count,
   range probability and convergent upper sequence. The scalar logarithm/power
   calculation is shared. Previously proved centered/endpoint callers select
   the original component; their hypotheses and conclusions are unchanged.
3. `PathLaw/Partition/Increment` identifies canonical full rational cell
   increments with source increments at real duration `n*Δᵢ`, using native
   `IdentDistrib`. Both the existing Ioc-return identity and the new range
   comparison derive from it. `PathLaw/Partition/Range` restricts to the
   half-open cell, extends the closed bound to the deterministic terminal time
   by the already-proved Lévy no-jump result, and adds any positive margin.
   This is not an assumption that a random path avoids a corridor boundary.
4. `Partition/Lemmas/UpperCell` applies the existing slow upper sequence at
   spatial scale `((w+δ)/2)*xₙ`. Regular variation converts its normalizer back
   to `κ(xₙ)/n`; the sequence tends to `C*Δᵢ/((w+δ)/2)^α`. Its positive-event
   guard is internal, since real `log 0=0`. The already-proved corridor lower
   bound supplies positivity to the full product and hence to every selected
   factor.
5. In `Partition/Energy`, generic cell independence factors only finite-width
   half-open cells. Their upper sequences add over the finite partition. A
   fixed relative margin is chosen before the eventual n-threshold and then
   removed by ordinary finite-sum continuity. The existing finite-cell energy
   identity gives `Σ C*Δᵢ/(wᵢ/2)^α = C*2^α*energy`. Cells with infinite width
   are omitted and have zero energy. Combining both inequalities gives the
   actual source limit, not just the stable reference limit.

Ownership: deterministic scaled-corridor to cell-range inclusion was removed
from the Stable owner and moved into the existing generic Path partition
Range module. No alias remains. Source-only upper-sequence assembly shares the
single source partition `Lemmas/` group; the generic law and complete-block
probability theorems remain outside it. The new canonical increment law replaces
the previous direct Ioc-return transport proof, rather than living alongside it.

Remaining Theorem 4 obligations are now precisely the finite-union log-rate
step and the original M-class inner/outer relative approximations and energy
sandwich. Reuse the existing geometric approximations and prefix/terminal-left
law transports. Do not identify pointwise strict membership with uniform
clearance or assume a general path class measurable without justification.
There is no remaining finite-step probability upper/lower gap. General M-class
work is intentionally not started in this checkpoint.


Verification: `.lake/mogulskii-partition-upper-required` records all six full
required steps at exit 0: 67 tooling tests, 12,335 production build tasks,
visualizer validation, 185 Lean regression entries with axiom checks, import
boundaries and Mathlib style on 1,971 production modules. The sequential
literature run `.lake/mogulskii-partition-upper-literature` also exited 0 for
all 17 entries. `BranchingProcessTest/Probability/Process/Levy/PartitionEnergy`
now checks the exact energy-limit public signature and audits the new generic
block product, canonical increment law, range transport and upper/limit entries.
No thesis source, PDF, dependency pin or main branch was changed.


## General M assembly: original source statement closed (2026-12-03)

The Russian original was checked directly: p. 755 defines D(0,1) with the
terminal-left convention; §1 (9)--(13), pp. 756--758, defines finite corridors,
positive-minimum-energy finite unions, inner/outer inclusions and vanishing
energy gap; Theorem 4, p. 765, states the same general-M asymptotic for
`ξ(nt)/x(n)` and explicitly repeats Theorem 1's proof. In the ambient closed-
interval càdlàg space the exact counterpart is the existing
`HasRelativeVanishingEnergyGapApproximation α terminalLeftPathSpace G`.
No new definition of M, law or normalized source model was introduced.

The principal declaration is
`ProbabilityTheory.HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction`
in `Levy/DomainOfAttraction/PathClass/Rate`. For the original a.e. right-
continuous, zero-start, stationary independent-increment source, the same scalar
attraction/sine-centering, inverse norming and two-scale conditions imply

```text
∃ C<0, HasStableProcessEscapeRate α μ stablePathLaw C ∧
  ∃! H, H is the common energy of a relative approximation,
    0<H≤energy(A.inner 0),
    inner and outer target probabilities are eventually positive,
    κ(xₙ)/n * log P_*(normalizedPathₙ ∈ G) → C*2^α*H,
    κ(xₙ)/n * log P^*(normalizedPathₙ ∈ G) → C*2^α*H.
```

`normalizedPathₙ` in the statement is the existing canonical realization of
`t↦X(nt)` followed by spatial scaling `1/xₙ`, on the original probability
space. Existing simultaneous evaluation identities identify that realization
with the original process a.s. at each deterministic n. The theorem derives
càdlàg regularity via `IsLevyProcess.of_rightContinuous`, instead of adding it
as an input. The source may have infinite variance, including the index-two
attraction branch. There is no target-measurability, boundary-event-nullity,
extra moment, assumed energy-limit or source functional-tightness premise.
The α=1 sine condition and inverse normalization are retained exactly. The
factor `2^α` converts the native half-width-one escape constant to the source's
full-width energy convention.

The three one-file support lemmas (scalar sign conversion, step-rate data
and finite-union rate data) are private. The assembly follows these steps:

1. The existing scalar slow-variation theorem gives `κ(xₙ)/n→0`; eventual
   positivity yields `gₙ=−(κ(xₙ)/n)⁻¹→−∞`. Mathlib `Measure.map_apply₀`
   transports *null-measurable* corridor probabilities from the canonical
   horizon law to the original space. It is not restricted to Borel corridors.
   The exact finite-partition theorem then gives the generic negative-
   denominator step rates.
2. The existing finite-union rate theorem adds no new probabilistic argument:
   it gives the minimum component energy and null-measurability/positivity.
   `IsLevyProcess.finiteCorridorUnion_rate` exposes the actual-source result.
3. For the relative-M proof, apply `terminalLeftPath` internally so **every**
   represented path lies in the relative domain. The previously proved a.e.
   terminal-left identity gives the same finite-union rates and the same
   arbitrary target's inner/outer probabilities. The existing relative
   approximation theorem derives cross-energy order, convergence, positivity
   and the asymptotic squeeze. Its energy-uniqueness theorem proves independence
   from the approximation witness. Return to the unmodified actual path in
   the public conclusion; there is no change of process law or hidden
   measurability assumption on G.

Ownership: the public source results are at `Levy/DomainOfAttraction/PathClass`;
all three one-file adapters are private, so no new Lemmas group is needed.
The general finite-union/relative structures and proofs remain in their
existing measure/path probability owners, and the stable/discrete special
regimes are not made to assume stronger source-process premises. Historical
Theorem 4 now imports this genuine source entry directly, with no aliases.
No mathematical obligation in the original relative-M assembly remains open.
The countable-union or arbitrary path-set cases outside the defined M class
are not asserted. Thesis sources, PDFs and main remain frozen.


Verification for the completed M checkpoint: `.lake/mogulskii-general-m-required`
records all six full required steps at exit 0: 67 tooling tests, 12,337 build
tasks, visualizer validation, 186 required Lean entries with axiom checks,
import boundaries and Mathlib style on 1,972 production modules. The subsequent
independent literature run `.lake/mogulskii-general-m-literature` exited 0 for
all 17 entries. The new `BranchingProcessTest/Probability/Process/Levy/MogulskiiM`
imports the historical theorem entry and checks the index-two original-source
M theorem with arbitrary target, no source variance or measurability premise,
and no assumed energy convergence. Both new public entries are axiom-audited.
Only Lean code, Lean tests and internal documentation were changed.
