/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Topology.Order.Limit

public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.RelativeApproximation
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.InnerOuter

namespace BranchProc

/-!
# Relative `M` approximations and path-law rates

The source path space can be a proper subset of the ambient càdlàg path
space. This file lets an `M₃` approximation sandwich a target only relative
to that domain, and transfers the sandwich to probabilities when every
sample path lies in the domain.

## Public declarations

* `FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate`
  derives `E(B) ≤ E(A)` from inclusion of the corresponding path events and
  their logarithmic probability rates.
* `RelativeFiniteCorridorUnionApproximation.energyLimits_of_probabilityRate`
  gives common limits of the inner and outer energies from the finite-union
  rate hypotheses, with all sample paths constrained to the domain.
* `RelativeFiniteCorridorUnionEnergyLimits.commonEnergy_eq_of_approximation`
  shows the common energy is independent of the relative approximation.
* `tendsto_inner_outer_log_probability_ratio_of_RelativeFiniteCorridorUnionApproximation`
  gives matching inner-measure and outer-probability limits
  `log(·)/g → κ * H`, together with `0 < H ≤ E(A.inner 0)`.
* `existsUnique_inner_outer_log_probability_ratio_of_hasRelativeVanishingEnergyGapApproximation`
  obtains the unique common rate and matching inner- and outer-measure limits
  for a relative approximation with vanishing energy gap.

For an approximation relative to the path domain, the limits are
`\(\log(P.innerMeasure(G_n).toReal)/g_n\to\kappa H\)` and
`\(\log(P(G_n).toReal)/g_n\to\kappa H\)`,
with `\(0<H\le E(A.inner(0))\)`.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology

open ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability

@[expose] public section

namespace ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.ProbabilityTheory

theorem FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α κ : ℝ} {I : Type*} {l : Filter I} [NeBot l]
    (paths : I → Ω → CadlagPath unitInterval ℝ) (g : I → ℝ)
    (hg : Tendsto g l atBot) (hκ : 0 < κ)
    (A B : FiniteCorridorUnion α)
    (hAB : ∀ x, {ω | paths x ω ∈ A.toSet} ⊆
      {ω | paths x ω ∈ B.toSet})
    (hApos : ∀ᶠ x in l, 0 < (P {ω | paths x ω ∈ A.toSet}).toReal)
    (hBpos : ∀ᶠ x in l, 0 < (P {ω | paths x ω ∈ B.toSet}).toReal)
    (hArate : Tendsto
      (fun x => Real.log ((P {ω | paths x ω ∈ A.toSet}).toReal) / g x)
      l (nhds (κ * A.realEnergy)))
    (hBrate : Tendsto
      (fun x => Real.log ((P {ω | paths x ω ∈ B.toSet}).toReal) / g x)
      l (nhds (κ * B.realEnergy))) :
    B.realEnergy ≤ A.realEnergy := by
  have hAfinite (x : I) : P {ω | paths x ω ∈ A.toSet} ≠ ⊤ := by
    apply ne_of_lt
    calc
      P {ω | paths x ω ∈ A.toSet} ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hBfinite (x : I) : P {ω | paths x ω ∈ B.toSet} ≠ ⊤ := by
    apply ne_of_lt
    calc
      P {ω | paths x ω ∈ B.toSet} ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hneg : ∀ᶠ x in l, g x < 0 := hg.eventually (eventually_lt_atBot 0)
  have hratio :
      (fun x => Real.log ((P {ω | paths x ω ∈ B.toSet}).toReal) / g x) ≤ᶠ[l]
      (fun x => Real.log ((P {ω | paths x ω ∈ A.toSet}).toReal) / g x) := by
    filter_upwards [hApos, hBpos, hneg] with x hAx hBx hgx
    have hmeasure : P {ω | paths x ω ∈ A.toSet} ≤
        P {ω | paths x ω ∈ B.toSet} := measure_mono (hAB x)
    have hreal := ENNReal.toReal_mono (hBfinite x) hmeasure
    have hlog := Real.log_le_log hAx hreal
    exact (div_le_div_right_of_neg hgx).2 hlog
  have hlim := le_of_tendsto_of_tendsto hBrate hArate hratio
  nlinarith [hκ]

/-- Cross-order of relative inner and outer energies, together with the
vanishing energy gap, gives a common energy limit. The order is obtained from
the component `M₃` probability rates along paths supported on the domain. -/
noncomputable def RelativeFiniteCorridorUnionApproximation.energyLimits_of_probabilityRate
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α κ : ℝ} {I : Type*} {l : Filter I} [NeBot l]
    (paths : I → Ω → CadlagPath unitInterval ℝ) (domain : Set (CadlagPath unitInterval ℝ))
    (hpaths : ∀ x ω, paths x ω ∈ domain)
    (g : I → ℝ) (hg : Tendsto g l atBot) (hκ : 0 < κ)
    {G : Set (CadlagPath unitInterval ℝ)}
    (A : RelativeFiniteCorridorUnionApproximation α domain G)
    (hFiniteUnionRate : ∀ C : FiniteCorridorUnion α,
      (∀ x, NullMeasurableSet {ω | paths x ω ∈ C.toSet} P) ∧
      (∀ᶠ x in l, 0 < (P {ω | paths x ω ∈ C.toSet}).toReal) ∧
      Tendsto
        (fun x => Real.log ((P {ω | paths x ω ∈ C.toSet}).toReal) / g x)
        l (nhds (κ * C.realEnergy))) :
    RelativeFiniteCorridorUnionEnergyLimits A := by
  apply RelativeFiniteCorridorUnionApproximation.energyLimits_of_crossOrder A
  intro n m
  apply FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate
    P paths g hg hκ (A.inner n) (A.outer m)
  · intro x ω hω
    exact (A.subset_outer m (A.inner_subset n ⟨hpaths x ω, hω⟩)).2
  · exact (hFiniteUnionRate (A.inner n)).2.1
  · exact (hFiniteUnionRate (A.outer m)).2.1
  · exact (hFiniteUnionRate (A.inner n)).2.2
  · exact (hFiniteUnionRate (A.outer m)).2.2

/-- For a relative `M₃` approximation, both the inner and outer probabilities
of the target event have the common logarithmic rate. The only support
assumption is that every sampled path belongs to the domain relative to which
the approximation is defined. The target event need not be measurable. -/
theorem tendsto_inner_outer_log_probability_ratio_of_RelativeFiniteCorridorUnionApproximation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α κ : ℝ} {I : Type*} {l : Filter I} [NeBot l]
    (paths : I → Ω → CadlagPath unitInterval ℝ)
    (domain : Set (CadlagPath unitInterval ℝ))
    (hpaths : ∀ x ω, paths x ω ∈ domain)
    (g : I → ℝ) (hg : Tendsto g l atBot) (hκ : 0 < κ)
    {G : Set (CadlagPath unitInterval ℝ)}
    (A : RelativeFiniteCorridorUnionApproximation α domain G)
    (hFiniteUnionRate : ∀ C : FiniteCorridorUnion α,
      (∀ x, NullMeasurableSet {ω | paths x ω ∈ C.toSet} P) ∧
      (∀ᶠ x in l, 0 < (P {ω | paths x ω ∈ C.toSet}).toReal) ∧
      Tendsto
        (fun x => Real.log ((P {ω | paths x ω ∈ C.toSet}).toReal) / g x)
        l (nhds (κ * C.realEnergy))) :
    ∃ hLimits : RelativeFiniteCorridorUnionEnergyLimits A,
      (∀ᶠ x in l,
        0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths x ω ∈ G}).toReal) ∧
      (∀ᶠ x in l,
        0 < (P {ω | paths x ω ∈ G}).toReal) ∧
      Tendsto
        (fun x => Real.log
          ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths x ω ∈ G}).toReal) / g x)
        l (nhds (κ * hLimits.commonEnergy)) ∧
      Tendsto
        (fun x => Real.log ((P {ω | paths x ω ∈ G}).toReal) / g x)
        l (nhds (κ * hLimits.commonEnergy)) ∧
      0 < hLimits.commonEnergy ∧ hLimits.commonEnergy ≤ FiniteCorridorUnion.realEnergy (A.inner 0) := by
  classical
  let lowerEvent : I → ℕ → Set Ω := fun x n =>
    {ω | paths x ω ∈ (A.inner n).toSet}
  let upperEvent : I → ℕ → Set Ω := fun x n =>
    {ω | paths x ω ∈ (A.outer n).toSet}
  let targetEvent : I → Set Ω := fun x => {ω | paths x ω ∈ G}
  let lowerRatio : ℕ → I → ℝ := fun n x =>
    Real.log ((P (lowerEvent x n)).toReal) / g x
  let upperRatio : ℕ → I → ℝ := fun n x =>
    Real.log ((P (upperEvent x n)).toReal) / g x
  let innerTargetRatio : I → ℝ := fun x =>
    Real.log ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x)).toReal) / g x
  let outerTargetRatio : I → ℝ := fun x =>
    Real.log ((P (targetEvent x)).toReal) / g x

  let hLimits : RelativeFiniteCorridorUnionEnergyLimits A :=
    RelativeFiniteCorridorUnionApproximation.energyLimits_of_probabilityRate
      P paths domain hpaths g hg hκ A hFiniteUnionRate

  have hPfinite (s : Set Ω) : P s < ⊤ := by
    calc
      P s ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hInnerFinite (x : I) :
      BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x) ≠ ⊤ := by
    exact (lt_of_le_of_lt
      (Measure.innerMeasure_le_measure P (targetEvent x))
      (hPfinite (targetEvent x))).ne
  have hLowerSubset (x : I) (n : ℕ) : lowerEvent x n ⊆ targetEvent x := by
    intro ω hω
    exact A.inner_subset n ⟨hpaths x ω, hω⟩
  have hTargetSubsetUpper (x : I) (n : ℕ) :
      targetEvent x ⊆ upperEvent x n := by
    intro ω hω
    exact (A.subset_outer n hω).2
  have hLowerMeasureLeInner (x : I) (n : ℕ) :
      P (lowerEvent x n) ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x) := by
    apply Measure.measure_le_innerMeasure_of_nullMeasurableSet_subset
      P ((hFiniteUnionRate (A.inner n)).1 x)
    exact hLowerSubset x n

  have hInnerPositive : ∀ᶠ x in l,
      0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x)).toReal := by
    filter_upwards [(hFiniteUnionRate (A.inner 0)).2.1] with x hx
    have hreal : (P (lowerEvent x 0)).toReal ≤
        (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x)).toReal :=
      ENNReal.toReal_mono (hInnerFinite x) (hLowerMeasureLeInner x 0)
    exact lt_of_lt_of_le hx hreal
  have hOuterPositive : ∀ᶠ x in l,
      0 < (P (targetEvent x)).toReal := by
    filter_upwards [hInnerPositive] with x hx
    have hreal : (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x)).toReal ≤
        (P (targetEvent x)).toReal :=
      ENNReal.toReal_mono (hPfinite (targetEvent x)).ne
        (Measure.innerMeasure_le_measure P (targetEvent x))
    exact lt_of_lt_of_le hx hreal

  have hneg : ∀ᶠ x in l, g x < 0 :=
    hg.eventually (eventually_lt_atBot 0)
  have hUpperApproxLowerBound (n : ℕ) :
      upperRatio n ≤ᶠ[l] innerTargetRatio := by
    filter_upwards [hInnerPositive, hneg] with x htargetPos hgx
    have hmeasure : BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (targetEvent x) ≤ P (upperEvent x n) := by
      calc
        (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)) (targetEvent x) ≤ P (targetEvent x) :=
          Measure.innerMeasure_le_measure P (targetEvent x)
        _ ≤ P (upperEvent x n) := measure_mono (hTargetSubsetUpper x n)
    have hreal := ENNReal.toReal_mono (hPfinite (upperEvent x n)).ne hmeasure
    have hlog := Real.log_le_log htargetPos hreal
    exact (div_le_div_right_of_neg hgx).2 hlog
  have hUpperApproxLowerBoundOuter (n : ℕ) :
      upperRatio n ≤ᶠ[l] outerTargetRatio := by
    filter_upwards [hOuterPositive, hneg] with x htargetPos hgx
    have hmeasure : P (targetEvent x) ≤ P (upperEvent x n) :=
      measure_mono (hTargetSubsetUpper x n)
    have hreal := ENNReal.toReal_mono (hPfinite (upperEvent x n)).ne hmeasure
    have hlog := Real.log_le_log htargetPos hreal
    exact (div_le_div_right_of_neg hgx).2 hlog
  have hLowerApproxUpperBound (n : ℕ) :
      innerTargetRatio ≤ᶠ[l] lowerRatio n := by
    filter_upwards [hInnerPositive, (hFiniteUnionRate (A.inner n)).2.1, hneg]
      with x htargetPos hlowerPos hgx
    have hreal := ENNReal.toReal_mono (hInnerFinite x)
      (hLowerMeasureLeInner x n)
    have hlog := Real.log_le_log hlowerPos hreal
    exact (div_le_div_right_of_neg hgx).2 hlog
  have hLowerApproxUpperBoundOuter (n : ℕ) :
      outerTargetRatio ≤ᶠ[l] lowerRatio n := by
    filter_upwards [hOuterPositive, (hFiniteUnionRate (A.inner n)).2.1, hneg]
      with x htargetPos hlowerPos hgx
    have hmeasure : P (lowerEvent x n) ≤ P (targetEvent x) :=
      measure_mono (hLowerSubset x n)
    have hreal := ENNReal.toReal_mono (hPfinite (targetEvent x)).ne hmeasure
    have hlog := Real.log_le_log hlowerPos hreal
    exact (div_le_div_right_of_neg hgx).2 hlog

  have hLowerRate (n : ℕ) :
      Tendsto (lowerRatio n) l (nhds (κ * FiniteCorridorUnion.realEnergy (A.inner n))) := by
    simpa [lowerRatio, lowerEvent] using (hFiniteUnionRate (A.inner n)).2.2
  have hUpperRate (n : ℕ) :
      Tendsto (upperRatio n) l (nhds (κ * FiniteCorridorUnion.realEnergy (A.outer n))) := by
    simpa [upperRatio, upperEvent] using (hFiniteUnionRate (A.outer n)).2.2
  have hInnerEnergyRate :
      Tendsto (fun n => κ * FiniteCorridorUnion.realEnergy (A.inner n)) atTop
        (nhds (κ * hLimits.commonEnergy)) := by
    simpa [RelativeFiniteCorridorUnionEnergyLimits.commonEnergy] using
      (tendsto_const_nhds.mul hLimits.inner_tendsto)
  have hOuterEnergyRate :
      Tendsto (fun n => κ * FiniteCorridorUnion.realEnergy (A.outer n)) atTop
        (nhds (κ * hLimits.commonEnergy)) := by
    have heq : hLimits.outerLimit = hLimits.commonEnergy :=
      hLimits.commonEnergy_eq_outerLimit.symm
    simpa [RelativeFiniteCorridorUnionEnergyLimits.commonEnergy, heq] using
      (tendsto_const_nhds.mul hLimits.outer_tendsto)
  have hEnergyBounds :
      0 < hLimits.commonEnergy ∧ hLimits.commonEnergy ≤ FiniteCorridorUnion.realEnergy (A.inner 0) := by
    have hOuter0LeInner (n : ℕ) :
        FiniteCorridorUnion.realEnergy (A.outer 0) ≤ FiniteCorridorUnion.realEnergy (A.inner n) := by
      apply FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate
        P paths g hg hκ (A.inner n) (A.outer 0)
      · intro x ω hω
        exact (A.subset_outer 0
          (A.inner_subset n ⟨hpaths x ω, hω⟩)).2
      · exact (hFiniteUnionRate (A.inner n)).2.1
      · exact (hFiniteUnionRate (A.outer 0)).2.1
      · exact (hFiniteUnionRate (A.inner n)).2.2
      · exact (hFiniteUnionRate (A.outer 0)).2.2
    have hinnerLower : FiniteCorridorUnion.realEnergy (A.outer 0) ≤ hLimits.innerLimit :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hLimits.inner_tendsto
        (Filter.Eventually.of_forall hOuter0LeInner)
    have hOuterLeInner0 (n : ℕ) :
        FiniteCorridorUnion.realEnergy (A.outer n) ≤ FiniteCorridorUnion.realEnergy (A.inner 0) := by
      apply FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate
        P paths g hg hκ (A.inner 0) (A.outer n)
      · intro x ω hω
        exact (A.subset_outer n
          (A.inner_subset 0 ⟨hpaths x ω, hω⟩)).2
      · exact (hFiniteUnionRate (A.inner 0)).2.1
      · exact (hFiniteUnionRate (A.outer n)).2.1
      · exact (hFiniteUnionRate (A.inner 0)).2.2
      · exact (hFiniteUnionRate (A.outer n)).2.2
    have houterUpper : hLimits.outerLimit ≤ FiniteCorridorUnion.realEnergy (A.inner 0) :=
      le_of_tendsto_of_tendsto hLimits.outer_tendsto tendsto_const_nhds
        (Filter.Eventually.of_forall hOuterLeInner0)
    refine ⟨?_, ?_⟩
    · exact (FiniteCorridorUnion.realEnergy_pos (A.outer 0)).trans_le hinnerLower
    · calc
        hLimits.commonEnergy = hLimits.outerLimit := hLimits.innerLimit_eq_outerLimit
        _ ≤ FiniteCorridorUnion.realEnergy (A.inner 0) := houterUpper

  refine ⟨hLimits, hInnerPositive, hOuterPositive, ?_, ?_, hEnergyBounds⟩
  · exact tendsto_of_eventually_sandwiched_by_convergent_approximants innerTargetRatio upperRatio lowerRatio
      (fun n => κ * FiniteCorridorUnion.realEnergy (A.outer n))
      (fun n => κ * FiniteCorridorUnion.realEnergy (A.inner n))
      (κ * hLimits.commonEnergy)
      hUpperApproxLowerBound hLowerApproxUpperBound hUpperRate hLowerRate
      hOuterEnergyRate hInnerEnergyRate
  · exact tendsto_of_eventually_sandwiched_by_convergent_approximants outerTargetRatio upperRatio lowerRatio
      (fun n => κ * FiniteCorridorUnion.realEnergy (A.outer n))
      (fun n => κ * FiniteCorridorUnion.realEnergy (A.inner n))
      (κ * hLimits.commonEnergy)
      hUpperApproxLowerBoundOuter hLowerApproxUpperBoundOuter hUpperRate hLowerRate
      hOuterEnergyRate hInnerEnergyRate

/-- The common energy attached to a relative `M` set is independent of its
relative approximation witness, whenever all component `M₃` rates hold. -/
theorem RelativeFiniteCorridorUnionEnergyLimits.commonEnergy_eq_of_approximation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α κ : ℝ} {I : Type*} {l : Filter I} [NeBot l]
    (paths : I → Ω → CadlagPath unitInterval ℝ)
    (domain : Set (CadlagPath unitInterval ℝ))
    (hpaths : ∀ x ω, paths x ω ∈ domain)
    (g : I → ℝ) (hg : Tendsto g l atBot) (hκ : 0 < κ)
    {G : Set (CadlagPath unitInterval ℝ)}
    (A B : RelativeFiniteCorridorUnionApproximation α domain G)
    (hA : RelativeFiniteCorridorUnionEnergyLimits A) (hB : RelativeFiniteCorridorUnionEnergyLimits B)
    (hFiniteUnionRate : ∀ C : FiniteCorridorUnion α,
      (∀ x, NullMeasurableSet {ω | paths x ω ∈ C.toSet} P) ∧
      (∀ᶠ x in l, 0 < (P {ω | paths x ω ∈ C.toSet}).toReal) ∧
      Tendsto
        (fun x => Real.log ((P {ω | paths x ω ∈ C.toSet}).toReal) / g x)
        l (nhds (κ * C.realEnergy))) :
    hA.commonEnergy = hB.commonEnergy := by
  have hAouterLeBinner (n : ℕ) :
      FiniteCorridorUnion.realEnergy (A.outer n) ≤ FiniteCorridorUnion.realEnergy (B.inner n) := by
    apply FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate
      P paths g hg hκ (B.inner n) (A.outer n)
    · intro x ω hω
      exact (A.subset_outer n
        (B.inner_subset n ⟨hpaths x ω, hω⟩)).2
    · exact (hFiniteUnionRate (B.inner n)).2.1
    · exact (hFiniteUnionRate (A.outer n)).2.1
    · exact (hFiniteUnionRate (B.inner n)).2.2
    · exact (hFiniteUnionRate (A.outer n)).2.2
  have hBouterLeAinner (n : ℕ) :
      FiniteCorridorUnion.realEnergy (B.outer n) ≤ FiniteCorridorUnion.realEnergy (A.inner n) := by
    apply FiniteCorridorUnion.realEnergy_antitone_of_eventSubset_of_probabilityRate
      P paths g hg hκ (A.inner n) (B.outer n)
    · intro x ω hω
      exact (B.subset_outer n
        (A.inner_subset n ⟨hpaths x ω, hω⟩)).2
    · exact (hFiniteUnionRate (A.inner n)).2.1
    · exact (hFiniteUnionRate (B.outer n)).2.1
    · exact (hFiniteUnionRate (A.inner n)).2.2
    · exact (hFiniteUnionRate (B.outer n)).2.2
  have hAleB : hA.commonEnergy ≤ hB.commonEnergy := by
    calc
      hA.commonEnergy = hA.outerLimit := hA.commonEnergy_eq_outerLimit
      _ ≤ hB.innerLimit := le_of_tendsto_of_tendsto
        hA.outer_tendsto hB.inner_tendsto
        (Filter.Eventually.of_forall hAouterLeBinner)
      _ = hB.commonEnergy := rfl
  have hBleA : hB.commonEnergy ≤ hA.commonEnergy := by
    calc
      hB.commonEnergy = hB.outerLimit := hB.commonEnergy_eq_outerLimit
      _ ≤ hA.innerLimit := le_of_tendsto_of_tendsto
        hB.outer_tendsto hA.inner_tendsto
        (Filter.Eventually.of_forall hBouterLeAinner)
      _ = hA.commonEnergy := rfl
  exact le_antisymm hAleB hBleA

/-- Every relative `M` set has one common inner/outer logarithmic rate. The
target itself need not be measurable, and the value is independent of the
chosen relative approximation witness. -/
theorem existsUnique_inner_outer_log_probability_ratio_of_hasRelativeVanishingEnergyGapApproximation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α κ : ℝ} {I : Type*} {l : Filter I} [NeBot l]
    (paths : I → Ω → CadlagPath unitInterval ℝ)
    (domain : Set (CadlagPath unitInterval ℝ))
    (hpaths : ∀ x ω, paths x ω ∈ domain)
    (g : I → ℝ) (hg : Tendsto g l atBot) (hκ : 0 < κ)
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasRelativeVanishingEnergyGapApproximation α domain G)
    (hFiniteUnionRate : ∀ C : FiniteCorridorUnion α,
      (∀ x, NullMeasurableSet {ω | paths x ω ∈ C.toSet} P) ∧
      (∀ᶠ x in l, 0 < (P {ω | paths x ω ∈ C.toSet}).toReal) ∧
      Tendsto
        (fun x => Real.log ((P {ω | paths x ω ∈ C.toSet}).toReal) / g x)
        l (nhds (κ * C.realEnergy))) :
    ∃! H : ℝ,
      ∃ A : RelativeFiniteCorridorUnionApproximation α domain G,
        ∃ hLimits : RelativeFiniteCorridorUnionEnergyLimits A,
          H = hLimits.commonEnergy ∧
          (∀ᶠ x in l,
            0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths x ω ∈ G}).toReal) ∧
          (∀ᶠ x in l,
            0 < (P {ω | paths x ω ∈ G}).toReal) ∧
          Tendsto
            (fun x => Real.log
              ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths x ω ∈ G}).toReal) / g x)
            l (nhds (κ * H)) ∧
          Tendsto
            (fun x => Real.log ((P {ω | paths x ω ∈ G}).toReal) / g x)
            l (nhds (κ * H)) := by
  rcases hG with ⟨A⟩
  obtain ⟨hLimits, hInnerPos, hOuterPos, hInnerRate, hOuterRate, hBounds⟩ :=
    tendsto_inner_outer_log_probability_ratio_of_RelativeFiniteCorridorUnionApproximation
      P paths domain hpaths g hg hκ A hFiniteUnionRate
  let H : ℝ := hLimits.commonEnergy
  refine ⟨H, ⟨A, hLimits, rfl, hInnerPos, hOuterPos, ?_, ?_⟩, ?_⟩
  · simpa [H] using hInnerRate
  · simpa [H] using hOuterRate
  · intro H' hH'
    obtain ⟨A', hLimits', hEq', _hInnerPos', _hOuterPos', _hInnerRate',
      _hOuterRate'⟩ := hH'
    have hEq := RelativeFiniteCorridorUnionEnergyLimits.commonEnergy_eq_of_approximation
      P paths domain hpaths g hg hκ A' A hLimits' hLimits hFiniteUnionRate
    exact hEq'.trans hEq

end ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability

end
