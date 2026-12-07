/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableLower
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableUpper

/-!
# Two-sided stable barrier bounds with common clock constants

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.exists_eventually_survival_bounds`:
  for countably indexed offspring and a measurable real potential, original stable
  attraction and the weighted reproductive tail give common constants d>0 and C<0.
  At any scale a_n with a_n κ(a_n)/n → 1, survival below θ a_n j/n is between
  exp(-(((K/θ)^(1/α))+ε)a_n) and exp((-w+ε)a_n), where
  K=-d C 2^α and θ=K w^(-α)-w/(α+1). No nonextinction, child-count moment,
  finite raw increment variance or additional clock normalization is assumed.

This combines the existing original-law upper and lower estimates without
repeating their crossing or MRCA proofs. B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, Theorem 3.1, pp.8–11, at the original
increment clock. The historical natural-index source argument remains in
Research's `Mallein2018Stable/BarrierBounds.lean`.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingProcess
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem exists_width {α K θ : ℝ} (hα : 0 < α) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ w : ℝ, 0 < w ∧ θ=K*w^(-α)-w/(α+1) := by
  let R := ((K+1)/θ)^(1/α)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos (by linarith) hθ) _
  have hpow : R^α=(K+1)/θ := by
    dsimp [R]
    rw [← Real.rpow_mul (div_pos (by linarith) hθ).le,
      one_div_mul_cancel hα.ne',Real.rpow_one]
  let f := fun w : ℝ => (θ+w/(α+1))*w^α
  have hcont : ContinuousOn f (Set.Icc 0 R) := by
    dsimp [f]
    fun_prop (disch := exact Or.inr hα.le)
  have hzero : f 0=0 := by simp [f,Real.zero_rpow hα.ne']
  have hlarge : K < f R := by
    dsimp [f]
    rw [hpow]
    have hmul : θ*((K+1)/θ)=K+1 := by field_simp
    have hpos : 0 ≤ R/(α+1)*((K+1)/θ) := by positivity
    nlinarith
  obtain ⟨w,hw,he⟩ := intermediate_value_Ioo hR.le hcont (show K∈Set.Ioo (f 0) (f R) by
    rw [hzero]; exact ⟨hK,hlarge⟩)
  refine ⟨w,hw.1,?_⟩
  have hp : 0 < w^α := Real.rpow_pos_of_pos hw.1 _
  have he' : (θ+w/(α+1))*w^α=K := he
  rw [Real.rpow_neg hw.1.le]
  change θ=K/(w^α)-w/(α+1)
  apply (eq_sub_iff_add_eq).2
  exact (eq_div_iff hp.ne').2 he'

/-- Both original-law bounds use the same derived clock and escape constants. -/
theorem exists_eventually_survival_bounds
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ,i) then 1 else 0) ∂μ).toReal) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧
          ∀ θ : ℝ, 0 < θ → ∃ w : ℝ, 0 < w ∧
            θ=(-d*C*2^α)*w^(-α)-w/(α+1) ∧
            ∀ (scale : ℕ → ℝ), Tendsto scale atTop atTop →
              Tendsto (fun n => scale n*stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
                (scale n)/n) atTop (𝓝 1) →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
                ENNReal.ofReal (Real.exp (-(((-d*C*2^α)/θ)^(1/α)+ε)*scale n)) ≤
                  offspringFieldLaw μ (hasPathHistoryIn φ n 0
                    {h | ∀ j : Fin (n+1), h j ≤ (θ*scale n/n)*j}) ∧
                offspringFieldLaw μ (hasPathHistoryIn φ n 0
                    {h | ∀ j : Fin (n+1), h j ≤ (θ*scale n/n)*j}) ≤
                  ENNReal.ofReal (Real.exp ((-w+ε)*scale n)) := by
  let : MeasurableSpace ι := ⊤
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hLower⟩ :=
    eventually_measure_survival_ge_exp_of_critical_scale φ μ hb hDOA hStable hcdf htail
  refine ⟨d,hd,hclock,P,hP,C,hEscape,?_⟩
  intro θ hθ
  have hK : 0 < -d*C*2^α := by
    have h := mul_pos (mul_pos hd (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α)
    simpa only [neg_mul,mul_neg] using h
  obtain ⟨w,hw,hroot⟩ := exists_width hStable.alpha_pos hK hθ
  refine ⟨w,hw,hroot,?_⟩
  intro scale hscale hbalance ε hε
  have hu := eventually_measure_survival_le_exp_of_critical_scale
    φ μ hb hDOA hEscape hd hclock hθ.le hw hroot scale hscale hbalance ε hε
  filter_upwards [hLower θ hθ scale hscale hbalance ε hε,hu] with n hn hu
  refine ⟨hn,?_⟩
  have hform (j : Fin (n+1)) :
      (θ*scale n/n)*(j : ℝ)=scale n*(θ*((j : ℝ)/n)) := by ring
  simp_rw [hform]
  simpa only [mul_comm] using hu


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
