/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.FixedWidth
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.SlowVariation
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

open BranchProc

/-!
# Recovered direct inverse-time corridor proof

Recovered from root `c81bd2e0b0ba45ebcfe781bc5aac9c6a812614b5` before the general block-time-ratio transfer.
The original direct fixed-inverse-time proof is retained, rather than calling
the new transfer. This is a preserved formalization of the (39)--(41) step,
not a claim that the article prints the exact Lean statement.

# Corridors on the rounded inverse stable time scale

## Public declarations

- `ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_on_inverseScale`:
  for scalar stable attraction along `Bₙ`, the source inverse relation
  `κ(Bₙ)/n → 1`, `xₙ → ∞`, and fixed `a>0`, put `mₙ=⌊κ(a xₙ)⌋`.
  Then the probabilities of the physical corridor `(-xₙ,xₙ)` up to `mₙ`
  have liminf at least `Q(O(-1/a,1/a))` and limsup at most
  `Q(C(-1/a,1/a))`.

Here `κ(u)=u^α/L*(u)` is computed from the time-one law, and `Q` is the
specified strictly stable unit-interval path law. Its slow variation, the
rounded inverse limit `B(mₙ)/xₙ → a`, and functional convergence are derived.
The inverse relation is the one explicitly required in A. A. Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5, reusing
(39)--(41), p. 762 of *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI:10.1137/1119081. It is not
silently inferred for an arbitrary normalization of the limiting stable law.
No finite variance, full-prefix positivity, boundary-nullity or smallness
condition `xₙ/Bₙ → 0` is needed for this fixed-multiplier step. The source's
right-continuous-to-càdlàg packaging and later slow-multiplier limit are
separate obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology _root_.NNReal

namespace LiteratureProofTest.Mogulskii1974.InverseTimeCorridor

/-- The rounded-time probability comparison in Mogul'skii (1974), Theorem 4,
§5, equations (39)--(41), with open and closed limiting events kept distinct. -/
theorem inverse_time_corridor_bounds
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
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    let time := Asymptotics.floorBlockLength
      (fun n => stableScaleTime α (ν : Measure ℝ) (a * scale n))
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-1 / a) (1 / a)) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ∧
    atTop.limsup (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInClosedInterval (-1 / a) (1 / a)) := by
  let time := Asymptotics.floorBlockLength
    (fun n => stableScaleTime α (ν : Measure ℝ) (a * scale n))
  have hs := hY.increments.strictlyStable
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hs
  have hα₀ := hs.isAlphaStable.alpha_pos
  have hα₂ := hs.isAlphaStable.alpha_le_two
  have hnormTop := hDOA.tendsto_scale_atTop hs.isAlphaStable
  have hax := hscale.const_mul_atTop ha
  have ht : Tendsto time atTop atTop :=
    Asymptotics.tendsto_floorBlockLength_atTop
      ((stableScaleTime_tendsto_atTop_of_stableSlowVariation hα₀ hα₂ hslow).comp hax)
  have hratio0 := tendsto_floorBlock_normalization_div_scale hnormTop hinverse
    hα₀ hα₂ hslow hax (by norm_num : (0 : ℝ) < 1)
  have hratio : Tendsto (fun n => normalization (time n) / scale n) atTop (nhds a) := by
    have hmul := hratio0.mul_const a
    simp only [one_mul, Real.one_rpow] at hmul
    apply hmul.congr'
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    dsimp [time, Asymptotics.floorBlockLength]
    field_simp [ha.ne', hn.ne']
  have hpath := (h.tendsto_normalizedPathLaw_of_stable_attraction ν μ hν hY hDOA hcenter).comp ht
  have hb := ProbabilityMeasure.corridor_probability_bounds_of_tendsto_scale
    hpath hratio ha (-1) 1
  have heq : (fun n : ℕ =>
      (((h.unitIntervalPathLaw (time n : ℝ≥0)).map (scalePath (normalization (time n))⁻¹)) :
        Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-1 / (normalization (time n) / scale n))
          (1 / (normalization (time n) / scale n)))) =ᶠ[atTop]
      (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) := by
    filter_upwards [ht.eventually hDOA.eventually_scale_pos, hscale.eventually_gt_atTop 0]
      with n hB hx
    rw [h.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval _ (inv_pos.2 hB)]
    congr 2 <;> field_simp [hB.ne', hx.ne']
  simpa only [Function.comp_def, liminf_congr heq, limsup_congr heq] using hb

end LiteratureProofTest.Mogulskii1974.InverseTimeCorridor

end

#print axioms LiteratureProofTest.Mogulskii1974.InverseTimeCorridor.inverse_time_corridor_bounds
