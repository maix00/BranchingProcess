/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.PathLaw
public import BranchProc.Probability.Process.Levy.PathLaw.Corridor
public import BranchProc.Probability.ConvergenceInDistribution.CadlagPath.Corridor.Boundary

namespace BranchProc

/-!
# Stable-attraction corridor transfer at continuity widths

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_of_stable_attraction`:
  every width has the limiting open-corridor liminf bound, and every strictly
  wider open corridor bounds the limsup; no boundary-null premise is imposed.
- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_countable_exceptionalWidths_corridor_of_stable_attraction`:
  under scalar stable attraction with Mogul'skii's index-one sine centering,
  there is a countable set `D` such that, for every `r ∉ D`,
  `P(∃η>0, ∀t∈[0,1], -rBₙ+η ≤ X(nt)-X(0) ≤ rBₙ-η)` converges
  to the limiting stable path law's open corridor mass `Q(O(-r,r))`.

The process is the existing càdlàg Lévy model. Tightness and functional
convergence are derived, and no boundary-null assumption or moment assumption
is supplied. The countable exception is genuine for arbitrary path laws;
this result does not assert boundary nullity for every stable width. It
provides continuity widths for A. A. Mogul'skii, “Small deviations in the
sample function space”, Theorem 4, §5, reusing equations (38)--(41), p. 762,
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English
translation, *Theory of Probability and Its Applications* 19(4) (1975),
726--736, DOI:10.1137/1119081. The passage from the source's right-continuous
model to the càdlàg interface remains separate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Every width has the lower open-corridor bound, while any strictly wider
open corridor bounds the limsup. This is width squeeze in Mogul'skii
(1974), Theorem 4, §5, (38)--(41), without a limiting-boundary assumption. -/
theorem corridor_probability_bounds_of_stable_attraction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {r s : ℝ} (hrs : r < s) :
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-r) r) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (n : ℝ≥0)
        (-(r * normalization n)) (r * normalization n))) ∧
    atTop.limsup (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (n : ℝ≥0)
        (-(r * normalization n)) (r * normalization n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-s) s) := by
  have hpath := h.tendsto_normalizedPathLaw_of_stable_attraction ν μ hν hY hDOA hcenter
  have hb := ProbabilityMeasure.centeredCorridor_probability_bounds_of_tendsto_scale_of_lt
    hpath (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
    (by norm_num : (0 : ℝ) < 1) hrs
  simp only [div_one] at hb
  have heq : (fun n : ℕ =>
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map (scalePath (normalization n)⁻¹)) :
        Measure (CadlagPath unitInterval ℝ)) (rangeInOpenInterval (-r) r)) =ᶠ[atTop]
      (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (n : ℝ≥0)
        (-(r * normalization n)) (r * normalization n))) := by
    filter_upwards [hDOA.eventually_scale_pos] with n hn
    simpa only [div_inv_eq_mul, neg_mul] using
      h.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval (n : ℝ≥0) (inv_pos.2 hn) (-r) r
  simpa only [liminf_congr heq, limsup_congr heq] using hb

/-- The fixed-tube transfer of Mogul'skii (1974), Theorem 4, §5,
equations (38)--(41), at every continuity width. Only countably many widths
are excluded, without assuming boundary nullity or finite increment variance. -/
theorem exists_countable_exceptionalWidths_corridor_of_stable_attraction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ r ∉ D,
      Tendsto (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (n : ℝ≥0)
        (-(r * normalization n)) (r * normalization n))) atTop
        (nhds ((hY.toIsLevyProcess.unitIntervalPathLaw 1 :
          Measure (CadlagPath unitInterval ℝ)) (rangeInOpenInterval (-r) r))) := by
  let Q := hY.toIsLevyProcess.unitIntervalPathLaw 1
  let D : Set ℝ := {r | (Q : Measure (CadlagPath unitInterval ℝ))
    (rangeInClosedInterval (-r) r \ rangeInOpenInterval (-r) r) ≠ 0}
  have hD : D.Countable := by
    simpa only [zero_sub, zero_add] using
      BranchProc.MeasureTheory.Measure.countable_centeredCorridorBoundary (μ := (Q : Measure (CadlagPath unitInterval ℝ))) 0
  refine ⟨D, hD, ?_⟩
  intro r hr
  have hz : (Q : Measure (CadlagPath unitInterval ℝ))
      (rangeInClosedInterval (-r) r \ rangeInOpenInterval (-r) r) = 0 := by
    simpa only [D, Set.mem_ofPred_eq, not_not] using hr
  have hpath := h.tendsto_normalizedPathLaw_of_stable_attraction ν μ hν hY hDOA hcenter
  have hprob := ProbabilityMeasure.tendsto_measure_corridor_of_tendsto_scale
    hpath (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
    (by norm_num : (0 : ℝ) < 1) (-r) r (by simpa only [div_one] using hz)
  simp only [div_one] at hprob
  apply hprob.congr'
  filter_upwards [hDOA.eventually_scale_pos] with n hn
  simpa only [div_inv_eq_mul, neg_mul] using
    h.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval (n : ℝ≥0) (inv_pos.2 hn) (-r) r

end ProbabilityTheory.IsLevyProcess

end
