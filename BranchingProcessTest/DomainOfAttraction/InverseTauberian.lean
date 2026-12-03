module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

open BranchProc

@[expose] public section

/-! Public API checks for the inverse Tauberian chain from stable attraction
to tails and truncated second moments. Intermediate positivity, Potter
bounds, and the Mellin limit are proved internally, not supplied by callers. -/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology

example {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hstable : ProbabilityTheory.IsAlphaStable α limit)
    {scale center : ℕ → ℝ}
    (h : @ProbabilityTheory.IsInDomainOfAttractionAlong ν limit inferInstance
      hstable.isProbabilityMeasure scale center)
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    Asymptotics.IsRegularlyVaryingAtTop
      (fun x : ℝ => ν.real {y : ℝ | x < |y|}) (-α) :=
  h.isRegularlyVarying_twoSidedTail hstable hα₀ hα₂

example {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hstable : ProbabilityTheory.IsAlphaStable α limit)
    {scale center : ℕ → ℝ}
    (h : @ProbabilityTheory.IsInDomainOfAttractionAlong ν limit inferInstance
      hstable.isProbabilityMeasure scale center)
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    Tendsto
      (fun x : ℝ => ProbabilityTheory.truncatedSecondMoment ν x /
        (x ^ 2 * (1 - ‖charFun ν x⁻¹‖ ^ 2)))
      atTop
      (nhds (1 / (2 * (2 - α) *
        Analysis.Fourier.CosineTauberian.cosineTauberianCosineMoment α))) :=
  h.tendsto_truncatedSecondMoment_div_scaledCosineDefect
    hstable hα₀ hα₂

example {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hstable : ProbabilityTheory.IsAlphaStable α limit)
    {scale center : ℕ → ℝ}
    (h : @ProbabilityTheory.IsInDomainOfAttractionAlong ν limit inferInstance
      hstable.isProbabilityMeasure scale center)
    (hα₂ : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun n : ℕ => ProbabilityTheory.stableScaleTime α ν (scale n) / (n : ℝ))
        atTop
        (nhds ((2 - α) *
          Analysis.Fourier.CosineTauberian.cosineTauberianCosineMoment α / c)) :=
  h.exists_pos_tendsto_stableScaleTime_div hstable hα₂

example {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hstable : ProbabilityTheory.IsAlphaStable α limit)
    {scale center : ℕ → ℝ}
    (h : @ProbabilityTheory.IsInDomainOfAttractionAlong ν limit inferInstance
      hstable.isProbabilityMeasure scale center)
    (hα₂ : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      ∃ normalizedScale : ℕ → ℝ,
        ProbabilityTheory.IsStableNorming α ν normalizedScale ∧
        normalizedScale =ᶠ[atTop]
          (fun n => ProbabilityTheory.stableNormingSpatialFactor α c * scale n) ∧
        ∃ hmap : IsProbabilityMeasure
          (limit.map fun x =>
            (ProbabilityTheory.stableNormingSpatialFactor α c)⁻¹ * x),
          ProbabilityTheory.IsAlphaStable α
            (limit.map fun x =>
              (ProbabilityTheory.stableNormingSpatialFactor α c)⁻¹ * x) ∧
          @ProbabilityTheory.IsInDomainOfAttractionAlong ν
            (limit.map fun x =>
              (ProbabilityTheory.stableNormingSpatialFactor α c)⁻¹ * x)
            inferInstance hmap normalizedScale center :=
  h.exists_stableNorming_rescaling hstable hα₂

#print axioms BranchProc.ProbabilityTheory.twoSidedTail_div_symmetrized_tendsto_half
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isRegularlyVarying_symmetrizedCosineDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_potter_bound_symmetrizedCosineDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_potter_envelope_symmetrizedCosineDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_secondTailIntegral_ratio
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isRegularlyVarying_symmetrizedTwoSidedTail
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isRegularlyVarying_twoSidedTail
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isSlowlyVarying_stableSlowVariation
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_symmetrizedTail_div_cosineDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_twoSidedTail_div_cosineDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_truncatedSecondMoment_div_scaledCosineDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_pos_tendsto_stableScaleTime_div
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_stableNorming_rescaling
