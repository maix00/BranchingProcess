module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology

/-- The compact-uniform ratio API is available for monotone power functions. -/
example {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn
      (fun x c : ℝ => (c * x) ^ ρ / x ^ ρ) (fun c => c ^ ρ)
      atTop (Set.Icc 1 2) := by
  have hmono : Asymptotics.IsEventuallyMonotoneAtTop (fun x : ℝ => x ^ ρ) := by
    refine ⟨0, ?_⟩
    intro x y hx hxy
    exact Real.rpow_le_rpow hx hxy hρ
  have hreg := Asymptotics.IsRegularlyVaryingAtTop.rpow ρ
  exact hreg.tendstoUniformlyOn_ratio_of_eventuallyMonotone
    hmono (by norm_num) (by norm_num)

example {f : ℝ → ℝ} {ρ r : ℝ} {x y : ℕ → ℝ}
    (hreg : Asymptotics.IsRegularlyVaryingAtTop f ρ)
    (hmono : Asymptotics.IsEventuallyMonotoneAtTop f)
    (hρ : 0 < ρ) (hr : 0 < r)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hvalue : Tendsto (fun n => f (y n) / f (x n)) atTop (nhds (r ^ ρ))) :
    Tendsto (fun n => y n / x n) atTop (nhds r) :=
  Asymptotics.IsRegularlyVaryingAtTop.tendsto_div_of_tendsto_value_ratio
    hreg hmono hρ hr hx hy hvalue

example {V : ℝ → ℝ} {β q r : ℝ} {x y : ℕ → ℝ}
    (hV : Asymptotics.IsRegularlyVaryingAtTop V β)
    (hVmono : Asymptotics.IsEventuallyMonotoneAtTop V)
    (hβ : 0 ≤ β) (hβq : β < q) (hr : 0 < r)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hquotient : Tendsto
      (fun n => y n ^ q / V (y n) / (x n ^ q / V (x n))) atTop
      (nhds (r ^ (q - β)))) :
    Tendsto (fun n => y n / x n) atTop (nhds r) :=
  Asymptotics.IsRegularlyVaryingAtTop.tendsto_div_of_tendsto_powerQuotient_ratio
    hV hVmono hβ hβq hr hx hy hquotient

example {α : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization scale : ℕ → ℝ} {constant : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop
      (ProbabilityTheory.stableSlowVariation α ν))
    (hnorm : ProbabilityTheory.IsStableNorming α ν normalization)
    (hscale : Tendsto scale atTop atTop) (hconstant : 0 < constant) :
    Tendsto
      (fun n => normalization
        (Asymptotics.floorBlockLength
          (fun n => constant * ProbabilityTheory.stableScaleTime α ν (scale n)) n) /
        scale n)
      atTop (nhds (constant ^ (1 / α))) :=
  ProbabilityTheory.tendsto_floorBlock_normalization_div_scale
    hnorm.2.1 hnorm.2.2 hα₀ (le_of_lt hα₂) hslow hscale hconstant

example {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization scale : ℕ → ℝ} {constant : ℝ}
    (hslow : Asymptotics.IsSlowlyVaryingAtTop
      (ProbabilityTheory.truncatedSecondMoment ν))
    (hnormTop : Tendsto normalization atTop atTop)
    (hnormRatio : Tendsto (fun n => ProbabilityTheory.stableScaleTime 2 ν (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    (hscale : Tendsto scale atTop atTop) (hconstant : 0 < constant) :
    Tendsto
      (fun n => normalization
        (Asymptotics.floorBlockLength
          (fun n => constant * ProbabilityTheory.stableScaleTime 2 ν (scale n)) n) /
        scale n)
      atTop (nhds (constant ^ (1 / (2 : ℝ)))) := by
  have hslow' : Asymptotics.IsSlowlyVaryingAtTop
      (ProbabilityTheory.stableSlowVariation 2 ν) := by
    have hEq : ProbabilityTheory.stableSlowVariation 2 ν =
        ProbabilityTheory.truncatedSecondMoment ν := by
      funext u
      exact ProbabilityTheory.stableSlowVariation_two ν u
    rw [hEq]
    exact hslow
  simpa using
    ProbabilityTheory.tendsto_floorBlock_normalization_div_scale
      hnormTop hnormRatio (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 2)
      hslow' hscale hconstant

/-- A non-unit raw clock is retained, including at the Gaussian index. -/
example {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B scale : ℕ → ℝ} {A : ℝ}
    (hB : Tendsto B atTop atTop)
    (htime : Tendsto (fun n => ProbabilityTheory.stableScaleTime 2 ν (B n) / (n : ℝ))
      atTop (nhds 4))
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (ProbabilityTheory.stableSlowVariation 2 ν))
    (hscale : Tendsto scale atTop atTop) (hA : 0 < A) :
    Tendsto (fun n => B (Asymptotics.floorBlockLength
      (fun n => A * ProbabilityTheory.stableScaleTime 2 ν (scale n)) n) / scale n)
      atTop (nhds ((4 * A) ^ (1 / (2 : ℝ)))) :=
  ProbabilityTheory.tendsto_floorBlock_normalization_div_scale_of_timeConstant
    hB htime (by norm_num) (by norm_num) (by norm_num) hslow hscale hA

#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.tendstoUniformlyOn_ratio_of_eventuallyMonotone
#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.tendsto_div_of_tendsto_value_ratio
#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.tendsto_div_of_tendsto_powerQuotient_ratio
#print axioms BranchProc.ProbabilityTheory.truncatedSecondMoment_isRegularlyVarying_of_stableSlowVariation
#print axioms BranchProc.ProbabilityTheory.stableScaleTime_tendsto_atTop_of_stableSlowVariation
#print axioms BranchProc.ProbabilityTheory.tendsto_floorBlock_normalization_div_scale

#print axioms BranchProc.ProbabilityTheory.tendsto_normalization_div_scale_of_blockLengthRatio

#print axioms BranchProc.ProbabilityTheory.tendsto_normalization_div_scale_of_blockLengthRatio_and_timeConstant
#print axioms BranchProc.ProbabilityTheory.tendsto_floorBlock_normalization_div_scale_of_timeConstant
