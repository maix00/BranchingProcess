/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.InverseTime
public import BranchProc.Probability.Process.Path.Regularity.RightContinuous

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Skorokhod _root_.Set
open scoped _root_.NNReal _root_.Topology

/-!
Right-continuous coordinatewise modifications are compared under an arbitrary
measure, without measurability or moment premises. A deterministic continuous
zero-start path has positive mass on a corridor shell, so no-fixed-time-jump
information alone cannot justify exact probability transfer at every radius.
The actual index-one source transfer uses only its scalar attraction and
original sine-centering condition, with no assumed boundary-null condition.
-/

example {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [T2Space E]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → E}
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (h : ∀ t, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) :=
  ae_isCadlag_of_rightContinuous_modification hX hY h

example : ∃ f : CadlagPath unitInterval ℝ, Continuous f ∧ f ⊥ = 0 ∧
    Measure.dirac f (rangeInClosedInterval (-1) 1 \ rangeInOpenInterval (-1) 1) = 1 := by
  let f : CadlagPath unitInterval ℝ := ⟨fun t => (t : ℝ), continuous_subtype_val.isCadlag⟩
  refine ⟨f, continuous_subtype_val, rfl, Measure.dirac_apply_of_mem ?_⟩
  constructor
  · intro t
    exact ⟨by linarith [t.property.1], t.property.2⟩
  · rintro ⟨margin, hmargin, hf⟩
    have hh := (hf ⊤).2
    change (1 : ℝ) ≤ 1 - margin at hh
    linarith

example {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    {μ : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    (hμ : Tendsto μs l (nhds μ)) {scales : ι → ℝ}
    (hc : Tendsto scales l (nhds 1)) :
    Dense {r : ℝ | Tendsto
      (fun i => (μs i : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-r / scales i) (r / scales i))) l
      (nhds ((μ : Measure (CadlagPath unitInterval ℝ)) (rangeInOpenInterval (-r) r)))} := by
  simpa only [zero_sub, zero_add] using
    ProbabilityMeasure.dense_tendsto_measure_centeredCorridor hμ hc 0

example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 1 (μ : Measure ℝ) Y P')
    {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hcenter : RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered (ν : Measure ℝ) B) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ r ∉ D,
      Tendsto (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (n : ℝ≥0)
        (-(r * B n)) (r * B n))) atTop
        (nhds ((hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
          (rangeInOpenInterval (-r) r))) :=
  h.exists_countable_exceptionalWidths_corridor_of_stable_attraction ν μ hν hY hDOA
    (fun _ => hcenter)

-- The rounded inverse-time comparison derives slow variation and path
-- tightness. Only the inverse ratio printed in the source is a scale input;
-- no global positivity, finite variance or boundary-nullity premise is added.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 2 (μ : Measure ℝ) Y P')
    {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hinverse : Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (B n) / (n : ℝ))
      atTop (nhds 1)) (hscale : Tendsto scale atTop atTop) {a : ℝ} (ha : 0 < a) :
    let time := Asymptotics.floorBlockLength
      (fun n => stableScaleTime 2 (ν : Measure ℝ) (a * scale n))
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-1 / a) (1 / a)) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ∧
    atTop.limsup (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInClosedInterval (-1 / a) (1 / a)) :=
  h.corridor_probability_bounds_on_inverseScale ν μ hν hY hDOA
    (by intro hh; norm_num at hh) hinverse hscale ha

#print axioms BranchProc.IsRightContinuous.comp_monotone_continuous
#print axioms BranchProc.IsRightContinuous.range_subset_of_dense
#print axioms BranchProc.IsRightContinuous.eq_of_eqOn_dense
#print axioms BranchProc.Skorokhod.rangeInClosedInterval_subset_rangeInOpenInterval
#print axioms BranchProc.ProbabilityTheory.indist_of_ae_eq_of_rightContinuous
#print axioms BranchProc.ProbabilityTheory.ae_isCadlag_of_rightContinuous_modification
#print axioms BranchProc.MeasureTheory.Measure.countable_centeredCorridorBoundary
#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.centeredCorridor_probability_bounds_of_tendsto_scale_of_lt
#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.dense_tendsto_measure_centeredCorridor
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_of_stable_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_countable_exceptionalWidths_corridor_of_stable_attraction

#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isSlowlyVarying_stableSlowVariation_of_strictStable
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_on_inverseScale
