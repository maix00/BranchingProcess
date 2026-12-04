module
public import BranchProc.Analysis.Asymptotics.Scale.Power.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

open BranchProc _root_.Filter
open scoped _root_.Topology

-- The source inverse-width equation needs neither a continuous root selection
-- nor a supplied asymptotic equivalent.
example {θ w : ℕ → ℝ} {α K : ℝ} (hα : 0 < α)
    (hθ : Tendsto θ atTop atTop) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hc : ∀ᶠ n in atTop, θ n=K*(w n)^(-α)-w n/(α+1)) :
    Tendsto (fun n => (θ n)^(1/α)*w n) atTop (𝓝 (K^(1/α))) := by
  apply (Asymptotics.tendsto_powerBalance_root hα
    (show 0 < α+1 by linarith) (show 0 ≤ 1/(α+1) by positivity) hθ hw ?_).2
  filter_upwards [hw,hc] with n hn hc
  have hp : (w n)^α≠0 := (Real.rpow_pos_of_pos hn _).ne'
  rw [Real.rpow_neg hn.le] at hc
  rw [hc,Real.rpow_add hn,Real.rpow_one]
  field_simp
  ; ring

-- A genuine stable attraction supplies the critical sequence, rather than
-- requiring one as an independent model hypothesis.
example {ν limit : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (h : ProbabilityTheory.IsInDomainOfAttractionAlong ν limit B (fun _ => 0))
    (hs : ProbabilityTheory.IsAlphaStable α limit) :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧
      Tendsto (fun n => a n*ProbabilityTheory.stableScaleTime α ν (a n)/n)
        atTop (𝓝 1) := by
  exact ProbabilityTheory.StableScaleTime.exists_criticalScale_of_stableSlowVariation
    hs.alpha_pos hs.alpha_le_two
    (h.isSlowlyVarying_stableSlowVariation_of_strictStable
      (h.isStrictlyAlphaStable_of_zeroCenter hs))

#print axioms BranchProc.Asymptotics.tendsto_powerBalance_root

#print axioms BranchProc.ProbabilityTheory.StableScaleTime.tendsto_scale_div_of_criticalClock_ratio

#print axioms BranchProc.Asymptotics.tendsto_apply_inverseScale_floor_div
#print axioms BranchProc.ProbabilityTheory.StableScaleTime.exists_criticalScale_of_stableSlowVariation
