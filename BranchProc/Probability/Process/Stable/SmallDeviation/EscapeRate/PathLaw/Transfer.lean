/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.Process.Stable.Levy
public import BranchProc.Probability.Process.Corridor.Range
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.Segment
public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Endpoint
public import Mathlib.Probability.CDF

import BranchProc.Probability.Process.Stable.PathLaw.FullProcess
import BranchProc.Probability.Process.Stable.FiniteDimensional
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Basic
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Corridor
import BranchProc.Probability.Process.Levy.PathLaw.Corridor
import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity
import BranchProc.Probability.Process.Path.Skorokhod.RationalTime
import BranchProc.Topology.Order.UnitInterval.Rational

namespace BranchProc

/-!
# Stable escape rates on càdlàg path laws

## Public declarations

- `BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.centeredCorridor`:
  under two-sided stable mass, a unit path law's range escape rate is also
  its centered-corridor rate. The full-time process is constructed by the
  existing iid block concatenation, not required as an additional witness.

- `BranchProc.ProbabilityTheory.IsStableLevyProcess.exists_jointCorridorEscapeRate`:
  under two-sided stable mass, centered and range rates share one negative constant.

- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.measure_stableProcessTube_eq_rationalRangeProbability`:
  \(P(\operatorname{stableProcessTube}(a))=
  \operatorname{rationalRangeProbability}(Q,X,a)\), for path and process
  laws with the same stable increment specification.
- `BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.tendsto_stableRangeLogRate_of_isStableLevyProcess`:
  the path-law rate transfers to the process range rate,
  \[
    a^\alpha\log((\operatorname{rationalRangeProbability}(Q,X,a)).toReal)
      \longrightarrow C\qquad(a\downarrow0).
  \]
- `BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.tendsto_invRpow_mul_sum_log_stableProcessTube`:
  for a finite set \(F\) and positive radii \(r_i\),
  \[
    c^{-\alpha}\sum_{i\in F}\log\!\left(
      (P(\operatorname{stableProcessTube}(r_i/c))).toReal\right)
    \longrightarrow \sum_{i\in F}\frac{C}{r_i^\alpha}
    \qquad(c\to\infty).
  \]
- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.measure_corridorReturnEvent_eq`:
  stable path-law uniqueness and the Lévy path-law corridor bridge give
  \[
    P\{f:\exists\eta>0,\ \forall t\in[0,1],\
      l+\eta\le f(t)\le u-\eta,\ f(1)\in(c,d)\}
    =Q\{\omega:\exists\eta>0,\ \forall t\in[0,1],\
      l+\eta\le X_t(\omega)-X_0(\omega)\le u-\eta,\
      X_1(\omega)-X_0(\omega)\in(c,d)\}.
  \]
- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.measure_stableProcessCenteredCorridor_eq`:
  for the path set
  \(I^a_{-a}=\{f:f(0)=0,\exists\eta>0,\forall t\in[0,1],
  -a+\eta\le f(t)\le a-\eta\}\),
  \[
    P(I^a_{-a})=
    Q\{\omega:\exists\eta>0,\ \forall t\in[0,1],\
      -a+\eta\le X_t(\omega)-X_0(\omega)\le a-\eta\}.
  \]
- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.exists_centeredCorridorEscapeRate_of_isStableLevyProcess`:
  when \(0<F_\alpha(0)<1\), the centered rate transfers with a negative
  constant, \(C<0\), and
  \[
    a^\alpha\log((P(I^a_{-a})).toReal)
      \longrightarrow C\qquad(a\downarrow0).
  \]
- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.exists_finite_openEndpointCorridor_lowerBound`:
  for the finite family of strictly nested endpoint intervals in its
  hypotheses, there are \(0<\beta<1/2\) and \(q>0\) such that
  \[
    q\le P(\operatorname{rangeInOpenIntervalEndsIn}
      (-\beta,\beta,\beta l_i,\beta u_i))\quad(i:\iota).
  \]
- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.hasStableProcessEscapeRate_of_isStableLevyProcess`:
  when \(0<F_\alpha(0)<1\), the process escape-rate theorem supplies
  \(C\in\mathbb R\) with
  \(\operatorname{HasStableProcessEscapeRate}(\alpha,\mu,P,C)\).

-/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- A càdlàg path law with stable clock increments has the same unit-time
tube probability as any stable Lévy process with that increment law. This is
the exact path-law transfer used by the escape-rate corollary below. -/
theorem IsStableClockProcessLaw.measure_stableProcessTube_eq_rationalRangeProbability
    {α : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q) (a : ℝ) :
    P (stableProcessTube a) = rationalRangeProbability Q X a := by
  let pathCoordinates : CadlagPath unitInterval ℝ →
      RationalCoordinate.UnitInterval → ℝ :=
    fun f q => f (RationalCoordinate.toUnitInterval q)
  have htoUnitIntervalMonotone : Monotone RationalCoordinate.toUnitInterval := by
    intro q r hqr
    change ((q : ℚ) : ℝ) ≤ ((r : ℚ) : ℝ)
    exact_mod_cast hqr
  have htoUnitIntervalBot : RationalCoordinate.toUnitInterval ⊥ = ⊥ := by
    apply Subtype.ext
    norm_num [RationalCoordinate.toUnitInterval]
  have hPbase : HasStableClockIncrements α μ unitInterval.clock
      cadlagPathProcess P := hP
  have hPgrid0 := hPbase.comp_time RationalCoordinate.toUnitInterval
    htoUnitIntervalMonotone htoUnitIntervalBot
  change HasStableClockIncrements α μ
    (fun q => unitInterval.clock (RationalCoordinate.toUnitInterval q))
    (fun q f => f (RationalCoordinate.toUnitInterval q)) P at hPgrid0
  have hPgrid : HasStableClockIncrements α μ
      (fun q => (RationalCoordinate.toNNReal q : ℝ))
      (fun q f => pathCoordinates f q) P := by
    convert hPgrid0 using 1
    · funext q
      exact (RationalCoordinate.toNNReal_coe q).symm
  have hXgrid0 := hX.increments.comp_time RationalCoordinate.toNNReal
    RationalCoordinate.monotone_toNNReal RationalCoordinate.toNNReal_bot
  have hXgrid : HasStableClockIncrements α μ
      (fun q => (RationalCoordinate.toNNReal q : ℝ))
      (fun q ω => X (RationalCoordinate.toNNReal q) ω) Q := by
    convert hXgrid0 using 1
  have hlaw := hPgrid.process_identDistrib_of_aemeasurable hXgrid
    (AEMeasurable.of_eval fun q => hPgrid.aemeasurable_eval q)
    (AEMeasurable.of_eval fun q => hXgrid.aemeasurable_eval q)
  have hcoord :
      P (stableProcessRangeTube a) =
        Q (rationalHorizonTubeEvent X 1 (2 * a)) := by
    have hmeas := hlaw.measure_mem_eq
      (Skorokhod.measurableSet_rationalCoordinateOscillationTube (2 * a))
    have hmeas' :
        P (pathCoordinates ⁻¹'
          Skorokhod.rationalCoordinateOscillationTube (2 * a)) =
        Q ((fun ω q => X (RationalCoordinate.toNNReal q) ω) ⁻¹'
          Skorokhod.rationalCoordinateOscillationTube (2 * a)) := by
      simpa [pathCoordinates] using hmeas
    have hset : stableProcessRangeTube a =
        pathCoordinates ⁻¹' Skorokhod.rationalCoordinateOscillationTube (2 * a) := by
      ext f
      rw [stableProcessRangeTube,
        ← Skorokhod.rationalOscillationInOpenTube_eq]
      rfl
    rw [hset]
    change P (pathCoordinates ⁻¹'
        Skorokhod.rationalCoordinateOscillationTube (2 * a)) =
      Q ((fun ω q => X (1 * RationalCoordinate.toNNReal q) ω) ⁻¹'
        Skorokhod.rationalCoordinateOscillationTube (2 * a))
    simpa only [one_mul] using hmeas'
  calc
    P (stableProcessTube a) = P (stableProcessRangeTube a) :=
      measure_stableProcessTube_eq_rangeTube hP a
    _ = rationalRangeProbability Q X a := by
      simpa [rationalRangeProbability] using hcoord

/-- A path-law escape rate transfers to the matching stable Lévy process's
rational range probability with the same constant. -/
theorem HasStableProcessEscapeRate.tendsto_stableRangeLogRate_of_isStableLevyProcess
    {α C : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    (hX : IsStableLevyProcess α μ X Q) :
    Tendsto (stableRangeLogRate Q X α)
      (𝓝[>] (0 : ℝ)) (𝓝 C) := by
  have hP := hEscape.isStableClockProcessLaw
  have heq : (fun a : ℝ => a ^ α * Real.log
      ((P (stableProcessTube a)).toReal)) = stableRangeLogRate Q X α := by
    funext a
    simp [stableRangeLogRate,
      hP.measure_stableProcessTube_eq_rationalRangeProbability hX a]
  exact hEscape.tendsto.congr'
    (Filter.Eventually.of_forall fun a => congrFun heq a)

/-- A finite sum of stable tube logarithms inherits the single-tube escape
rate term by term. This is the analytic step used after the independent-cell
upper product for a finite step corridor. -/
theorem HasStableProcessEscapeRate.tendsto_invRpow_mul_sum_log_stableProcessTube
    {α C : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    {ι : Type*} (s : Finset ι) (radius : ι → ℝ)
    (hradius : ∀ i ∈ s, 0 < radius i) :
    Tendsto
      (fun c : ℝ => c⁻¹ ^ α *
        ∑ i ∈ s, Real.log ((P (stableProcessTube (radius i / c))).toReal))
      atTop
      (𝓝 (∑ i ∈ s, C / radius i ^ α)) := by
  have hterm : ∀ i ∈ s,
      Tendsto
        (fun c : ℝ => c⁻¹ ^ α *
          Real.log ((P (stableProcessTube (radius i / c))).toReal))
        atTop (𝓝 (C / radius i ^ α)) := by
    intro i hi
    exact hEscape.tendsto_inv_rpow_mul_log_stableProcessTube (hradius i hi)
  have hsum := tendsto_finsetSum s hterm
  have hsumEq :
      (fun c : ℝ => c⁻¹ ^ α *
        ∑ i ∈ s, Real.log ((P (stableProcessTube (radius i / c))).toReal)) =
      (fun c : ℝ => ∑ i ∈ s, c⁻¹ ^ α *
        Real.log ((P (stableProcessTube (radius i / c))).toReal)) := by
    funext c
    rw [Finset.mul_sum]
  rw [hsumEq]
  exact hsum

/-- A stable càdlàg path law and a stable Lévy process with the same
increment specification assign the same probability to a complete open
corridor with an open terminal window. Stable path-law uniqueness identifies
the path measure with the process's canonical unit-interval path law; the
generic Lévy corridor bridge then transfers the event probability. -/
theorem IsStableClockProcessLaw.measure_corridorReturnEvent_eq
    {α : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (lower upper coreLower coreUpper : ℝ) :
    P (Skorokhod.rangeInOpenIntervalEndsIn lower upper coreLower coreUpper) =
      Q (fullSegmentCorridorReturnEvent X 0 1 lower upper coreLower coreUpper) := by
  let pathEvent : Set (CadlagPath unitInterval ℝ) :=
    Skorokhod.corridorStartingAtZero lower upper ∩
      {f : CadlagPath unitInterval ℝ | f ⊤ ∈ Set.Ioo coreLower coreUpper}
  have hpathEvent :
      Skorokhod.rangeInOpenIntervalEndsIn lower upper coreLower coreUpper =ᵐ[P]
        pathEvent := by
    filter_upwards [hP.ae_start_eq_zero] with f hf
    simp [pathEvent, Skorokhod.rangeInOpenIntervalEndsIn,
      Skorokhod.corridorStartingAtZero, hf]
  have hP_eq : P =
      (hX.toIsLevyProcess.unitIntervalPathLaw 1 :
        Measure (CadlagPath unitInterval ℝ)) :=
    hP.unitInterval_measure_eq
      hX.isStableClockProcessLaw_unitIntervalPathLaw
  calc
    P (Skorokhod.rangeInOpenIntervalEndsIn lower upper coreLower coreUpper) =
        P pathEvent := measure_congr hpathEvent
    _ = (hX.toIsLevyProcess.unitIntervalPathLaw 1 :
        Measure (CadlagPath unitInterval ℝ)) pathEvent := by rw [hP_eq]
    _ = Q (fullSegmentCorridorReturnEvent X 0 1 lower upper coreLower coreUpper) :=
      hX.toIsLevyProcess.unitIntervalPathLaw_measure_corridorReturnEvent
        1 lower upper coreLower coreUpper

/-- The centered path-space corridor has the same probability as the
corresponding complete-segment corridor of a stable Lévy process with the
same increment law. The path law starts at zero almost surely, and the
terminal condition in the transfer theorem follows from the uniform corridor
margin. -/
theorem IsStableClockProcessLaw.measure_stableProcessCenteredCorridor_eq
    {α : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q) (a : ℝ) :
    P (stableProcessCenteredCorridor a) =
      centeredCorridorProbability Q X a := by
  have hstart := hP.ae_start_eq_zero
  have hpathSet :
      stableProcessCenteredCorridor a =ᵐ[P]
        Skorokhod.rangeInOpenInterval (-a) a := by
    filter_upwards [hstart] with f hf
    simp [stableProcessCenteredCorridor, Skorokhod.corridorStartingAtZero, hf]
  have hpathMeasure :
      P (stableProcessCenteredCorridor a) =
        P (Skorokhod.rangeInOpenInterval (-a) a) :=
    measure_congr hpathSet
  have hterminal :
      Skorokhod.rangeInOpenInterval (-a) a =
        Skorokhod.rangeInOpenIntervalEndsIn (-a) a (-a) a := by
    ext f
    rw [Skorokhod.mem_rangeInOpenIntervalEndsIn_iff]
    constructor
    · intro hf
      refine ⟨hf, ?_⟩
      obtain ⟨margin, hmargin, hpath⟩ := hf
      have htop := hpath ⊤
      constructor <;> linarith
    · exact fun hf => hf.1
  have hprocessEvent :
      fullSegmentCorridorReturnEvent X 0 1 (-a) a (-a) a =
        fullSegmentCorridorEvent X 0 1 (-a) a := by
    ext ω
    simp only [fullSegmentCorridorReturnEvent, segmentCorridorEndpointEvent,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · exact fun h => h.1
    · intro h
      rcases h with ⟨margin, hmargin, hpath⟩
      refine ⟨⟨margin, hmargin, hpath⟩, ?_⟩
      have htop := hpath ⊤
      constructor <;> linarith
  calc
    P (stableProcessCenteredCorridor a) =
        P (Skorokhod.rangeInOpenInterval (-a) a) := hpathMeasure
    _ = P (Skorokhod.rangeInOpenIntervalEndsIn (-a) a (-a) a) := by
      rw [hterminal]
    _ = Q (fullSegmentCorridorReturnEvent X 0 1 (-a) a (-a) a) :=
      hP.measure_corridorReturnEvent_eq hX (-a) a (-a) a
    _ = Q (fullSegmentCorridorEvent X 0 1 (-a) a) := by
      rw [hprocessEvent]

/-- Lemma 1(II) of A. A. Mogul'skii, “Small Deviations in a Space of
Trajectories,” as a path-law consequence of the centered and range-tube
comparison. A stable-clock path law and a stable Lévy-process realization
with the same increment law have the same centered-corridor escape constant.
The source is A. A. Mogul'skii, “Small deviations in the sample function
space,” Lemma 1(II), *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974),
755--765; see also the English translation, “Small Deviations in a Space of
Trajectories,” *Theory of Probability and Its Applications* 19(4) (1975),
726--736, DOI 10.1137/1119081. -/
theorem IsStableClockProcessLaw.exists_centeredCorridorEscapeRate_of_isStableLevyProcess
    {α : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ C : ℝ, C < 0 ∧ HasStableCenteredCorridorEscapeRate α μ P C := by
  obtain ⟨C, hC, _, hcenter⟩ := hX.exists_centeredCorridor_escape_rate hcdf
  have hpositive : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      0 < (P (stableProcessCenteredCorridor a)).toReal := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [hP.measure_stableProcessCenteredCorridor_eq hX a]
    have ⟨hnegative, hpositive⟩ :=
      hX.increments.strictlyStable.twoSidedMass_of_cdfAtZero hcdf
    have hcorridor : 0 < centeredCorridorProbability Q X a := by
      dsimp [centeredCorridorProbability]
      have ha' : 0 < a := by simpa using ha
      exact hX.measure_fullSegmentCorridor_pos (-a) a (neg_neg_of_pos ha') ha'
        hpositive hnegative
    exact ENNReal.toReal_pos_iff.mpr
      ⟨hcorridor, measure_lt_top Q _⟩
  have hrate : Tendsto
      (fun a : ℝ => a ^ α *
        Real.log ((P (stableProcessCenteredCorridor a)).toReal))
      (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have heq : (fun a : ℝ => a ^ α *
        Real.log ((P (stableProcessCenteredCorridor a)).toReal)) =
        fun a => stableCenteredLogRate Q X α a := by
      funext a
      simp [stableCenteredLogRate,
        hP.measure_stableProcessCenteredCorridor_eq hX a]
    rw [heq]
    exact hcenter
  refine ⟨C, hC, hP, ?_⟩
  exact ⟨hP.strictlyStable.1, hC, hpositive, hrate⟩

/-- Transfer a common positive lower bound on finitely many strict-stable
endpoint windows to the corresponding open endpoint events under a càdlàg
stable path law. The stable-process estimate is applied to smaller `Ioc`
windows; their strict containment in the requested `Ioo` windows makes the
Portmanteau input genuinely open. -/
theorem IsStableClockProcessLaw.exists_finite_openEndpointCorridor_lowerBound
    {α : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (innerLower innerUpper outerLower outerUpper : ι → ℝ)
    (hstableLower : ∀ i, -1 ≤ (1 + 1 / 16 : ℝ) * innerLower i)
    (hinner : ∀ i, innerLower i < innerUpper i)
    (hstableUpper : ∀ i, (1 + 1 / 16 : ℝ) * innerUpper i ≤ 1)
    (houterLower : ∀ i, outerLower i < innerLower i)
    (houterUpper : ∀ i, innerUpper i < outerUpper i) :
    ∃ β : ℝ, ∃ q : ℝ≥0∞, 0 < β ∧ β < 1 / 2 ∧ 0 < q ∧
      ∀ i, q ≤ P (Skorokhod.rangeInOpenIntervalEndsIn (-β) β
        (β * outerLower i) (β * outerUpper i)) := by
  obtain ⟨β, q, hβ, hβsmall, hq, hqle⟩ :=
    hX.exists_finite_endpointCorridorIoc_lowerBound hcdf
      innerLower innerUpper hstableLower hinner hstableUpper
  refine ⟨β, q, hβ, hβsmall, hq, ?_⟩
  intro i
  have hwindow :
      Set.Ioc (β * innerLower i) (β * innerUpper i) ⊆
        Set.Ioo (β * outerLower i) (β * outerUpper i) := by
    intro x hx
    simp only [Set.mem_Ioc, Set.mem_Ioo] at hx ⊢
    exact ⟨by nlinarith [hβ, houterLower i],
      by nlinarith [hβ, houterUpper i]⟩
  have hsubset :
      fullSegmentCorridorIocReturnEvent X 0 1 (-β) β
          (β * innerLower i) (β * innerUpper i) ⊆
        fullSegmentCorridorReturnEvent X 0 1 (-β) β
          (β * outerLower i) (β * outerUpper i) := by
    change segmentCorridorEndpointEvent X 0 1 (-β) β
        (Set.Ioc (β * innerLower i) (β * innerUpper i)) ⊆
      segmentCorridorEndpointEvent X 0 1 (-β) β
        (Set.Ioo (β * outerLower i) (β * outerUpper i))
    exact segmentCorridorEndpointEvent_mono X 0 1 le_rfl le_rfl hwindow
  have hprocess :
      q ≤ Q (fullSegmentCorridorReturnEvent X 0 1 (-β) β
        (β * outerLower i) (β * outerUpper i)) :=
    (hqle i).trans (measure_mono hsubset)
  rw [← hP.measure_corridorReturnEvent_eq hX (-β) β
    (β * outerLower i) (β * outerUpper i)] at hprocess
  exact hprocess

/-- A stable path law on the unit interval has the same tube probabilities,
and hence the same escape rate, as any stable Lévy process with the same
increment specification. The reference process supplies the process-level
long-horizon escape-rate theorem; no path-space extension theorem is assumed.
-/
theorem IsStableClockProcessLaw.hasStableProcessEscapeRate_of_isStableLevyProcess
    {α : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ C, HasStableProcessEscapeRate α μ P C := by
  have hprob (a : ℝ) :=
    hP.measure_stableProcessTube_eq_rationalRangeProbability hX a
  obtain ⟨C, hC, hlim⟩ := hX.exists_rationalRange_escape_rate hcdf
  have hα : 0 < α := hP.strictlyStable.1
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      0 < (P (stableProcessTube a)).toReal := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hRa : 0 < rationalRangeProbability Q X a :=
      hX.rationalRangeProbability_pos_of_cdf hcdf ha
    rw [hprob]
    exact ENNReal.toReal_pos_iff.mpr
      ⟨hRa, measure_lt_top Q (rationalHorizonTubeEvent X 1 (2 * a))⟩
  refine ⟨C, hP, hα, hC, hpos, ?_⟩
  have hrate :
      (fun a => a ^ α * Real.log ((P (stableProcessTube a)).toReal)) =
        stableRangeLogRate Q X α := by
    funext a
    simp [stableRangeLogRate, hprob]
  rw [hrate]
  exact hlim

/-- The centered-corridor and range escape constants in Mogul'skii (1974),
Lemma 1(I), agree under the same stable path law. -/
theorem IsStableLevyProcess.exists_jointCorridorEscapeRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {μ : Measure ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStableLevyProcess α μ Y P)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ C : ℝ, C < 0 ∧
      HasStableCenteredCorridorEscapeRate α μ
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      HasStableProcessEscapeRate α μ
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C := by
  have hQ := hY.isStableClockProcessLaw_unitIntervalPathLaw
  obtain ⟨C, hC, hEscape⟩ := hQ.exists_centeredCorridorEscapeRate_of_isStableLevyProcess hY hcdf
  obtain ⟨D, hRange⟩ := hQ.hasStableProcessEscapeRate_of_isStableLevyProcess hY hcdf
  obtain ⟨E, _, hbaseE, hcenterE⟩ := hY.exists_centeredCorridor_escape_rate hcdf
  have hcenterC : Tendsto (stableCenteredLogRate P Y α) (𝓝[>] (0 : ℝ)) (nhds C) := by
    have heq : (fun a : ℝ => a ^ α * Real.log
        ((hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor a)).toReal) = stableCenteredLogRate P Y α := by
      funext a
      rw [hQ.measure_stableProcessCenteredCorridor_eq hY a]
      rfl
    rw [← heq]
    exact hEscape.tendsto
  have hEC : E = C := tendsto_nhds_unique hcenterE hcenterC
  have hDC : D = C := tendsto_nhds_unique
    (hRange.tendsto_stableRangeLogRate_of_isStableLevyProcess hY) (hEC ▸ hbaseE)
  subst D
  exact ⟨C, hC, hEscape, hRange⟩

theorem HasStableProcessEscapeRate.centeredCorridor
    {α C : ℝ} {μ : Measure ℝ} {P : Measure (CadlagPath unitInterval ℝ)}
    [IsProbabilityMeasure P] (h : HasStableProcessEscapeRate α μ P C)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    HasStableCenteredCorridorEscapeRate α μ P C := by
  let hY := iidUnitPathBlockProcess_isStableLevyProcess h.1
  obtain ⟨D,hD,hcent,hRange⟩ := hY.exists_jointCorridorEscapeRate hcdf
  have heq : hY.unitIntervalPathLaw = (⟨P,inferInstance⟩ : ProbabilityMeasure _) :=
    iidUnitPathBlockProcess_isStableLevyProcess_unitIntervalPathLaw_eq h.1
  have hcent' : HasStableCenteredCorridorEscapeRate α μ P D := by
    simpa only [heq, ProbabilityMeasure.coe_mk] using hcent
  have hRange' : HasStableProcessEscapeRate α μ P D := by
    simpa only [heq, ProbabilityMeasure.coe_mk] using hRange
  have hDC : D = C := tendsto_nhds_unique hRange'.2.tendsto h.2.tendsto
  simpa only [hDC] using hcent'


end ProbabilityTheory

end
