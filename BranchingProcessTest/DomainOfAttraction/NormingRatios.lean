module

public import BranchProc.MeasureTheory.Measure.CharacteristicFunction.Convergence
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.RegularVariation

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology

example {μ : ℕ → Measure ℝ} {μLimit : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μLimit]
    {K : Set ℝ} (hK : IsCompact K)
    (hcf : ∀ t : ℝ, Tendsto (fun n => charFun (μ n) t) atTop
      (nhds (charFun μLimit t))) :
    TendstoUniformlyOn (fun n t => charFun (μ n) t) (charFun μLimit) atTop K :=
  MeasureTheory.tendstoUniformlyOn_charFun_of_tendsto hK hcf

example {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hstable : IsAlphaStable α limit) {scale center : ℕ → ℝ}
    (h : @IsInDomainOfAttractionAlong ν limit inferInstance
      hstable.isProbabilityMeasure scale center)
    (m : ℕ → ℕ) (r : ℝ) (hr : 0 < r)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n : ℕ => scale (m n) / scale n) atTop
      (nhds (Real.rpow r α⁻¹)) :=
  h.tendsto_norming_ratio hstable m r hr hm

example {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hstable : IsAlphaStable α limit) {scale center : ℕ → ℝ}
    (h : @IsInDomainOfAttractionAlong ν limit inferInstance
      hstable.isProbabilityMeasure scale center)
    (s : ℝ) (hs : 0 < s) :
    Tendsto
      (fun u : ℝ =>
        (1 - ‖charFun ν (s * u)‖ ^ 2) /
          (1 - ‖charFun ν u‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (nhds (s ^ α)) :=
  h.tendsto_normDefect_ratio_nhdsGT_zero hstable s hs

#print axioms BranchProc.MeasureTheory.tendstoUniformlyOn_charFun_of_tendsto
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_norming_ratio
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_norming_succ_ratio
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_scale_atTop
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_tendstoUniformlyOn_normDefect
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_normDefect_ratio_nhdsGT_zero
