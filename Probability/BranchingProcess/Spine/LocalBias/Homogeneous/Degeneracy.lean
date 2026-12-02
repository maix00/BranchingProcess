/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Probability.BranchingProcess.Spine.LocalBias.Homogeneous.LogSlope
public import Probability.BranchingProcess.Spine.LocalBias.Density.AddressGrowth

/-!
# Degeneracy under a positive homogeneous spinal logarithmic mean

## Public declarations

* `ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_positive_homogeneous_logMean`
  proves that the original density martingale has zero limit when its
  original-law weighted absolute log-factor moment is finite and its
  weighted log-factor mean is strictly positive. No `Y log⁺Y` assumption
  or finite offspring count is needed.

This is the strict-positive log-density case in Russell Lyons, *A Simple
Path to Biggins' Martingale Convergence for Branching Random Walk* (1997),
(4), (5), (7), p. 4, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. It does not cover critical
zero drift or the infinite family log-moment route, and asserts no full iff.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open MeasureTheory Combinatorics.Branching Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false

private lemma limsup_top_of_positive_log_slope {R : ℕ → ℝ≥0∞} {a : ℝ}
    (ha : 0 < a) (hpos : ∀ n, R n ≠ 0) (hfin : ∀ n, R n ≠ ∞)
    (hs : Tendsto (fun n => Real.log (R n).toReal / (n : ℝ)) atTop (𝓝 a)) :
    limsup R atTop = ∞ := by
  have hb : ∀ᶠ (n : ℕ) in atTop, a / 2 * (n : ℝ) ≤ Real.log (R n).toReal := by
    filter_upwards [(tendsto_order.mp hs).1 (a/2) (by linarith),
      eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ((lt_div_iff₀ hnR).mp hn).le
  have hl : Tendsto (fun n => Real.log (R n).toReal) atTop atTop :=
    tendsto_atTop_mono' atTop hb
      ((tendsto_const_mul_atTop_of_pos (by linarith : (0 : ℝ) < a/2)).mpr
        tendsto_natCast_atTop_atTop)
  have ht : Tendsto R atTop (𝓝 ∞) :=
    (ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp hl)).congr
    (fun n => by
      have hpR : 0 < (R n).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
        (ENNReal.toReal_ne_zero.mpr ⟨hpos n, hfin n⟩).symm
      change ENNReal.ofReal (Real.exp (Real.log (R n).toReal)) = R n
      rw [Real.exp_log hpR, ENNReal.ofReal_toReal (hfin n)])
  exact ht.limsup_eq

/-- Lyons (1997), strict case following (7), corrected version p. 4:
strictly positive actual log-density drift forces a zero original density
limit, with no assumption on the family logarithmic moment. -/
theorem ae_limsup_totalWeight_eq_zero_of_positive_homogeneous_logMean
    {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hlogFactor : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) < ∞)
    (hdrift : 0 < ∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ)
    (s : S) :
    (fun t => limsup (fun n => totalWeight (ofFamilyDensity r) n (State.treeHistory n t)) atTop)
      =ᵐ[State.treeKernel (Kernel.const S μ) (some s)] 0 := by
  classical
  have hι : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hmass
  let d : ι := Classical.choice hι
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  apply ae_limsup_totalWeight_eq_zero_of_addressWeight_limsup_top Q B hB v
    (fun n t => spinePrefix d t n)
  filter_upwards [ae_homogeneous_spineLog_slope μ r hr hmass hs hlogFactor s d,
    ae_spineWeight_ne_zero Q B hB v d,
    ae_spineWeights_finite Q B hB v d] with t ht hp hf
  have htop := limsup_top_of_positive_log_slope hdrift hp (fun n => (hf n).1) ht
  have he (n : ℕ) : spineWeight B d n t =
      addressWeight B n (spinePrefix d t n) (State.treeHistory n
        (fun a => (t a).map (Sum.elim id Subtype.val))) :=
    addressWeight_comap B (Sum.elim id Subtype.val) n _ _
  simpa only [he] using htop

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
