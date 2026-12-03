/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.LogSlope
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.AddressGrowth
public import BranchProc.Probability.Process.RandomWalk.Fluctuation.Oscillation
public import BranchProc.Probability.Sequence.IID.TailGrowth
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.Growth

namespace BranchProc

/-!
# Degeneracy of homogeneous density martingales

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_positive_homogeneous_logMean`
  proves that the original density martingale has zero limit when its
  original-law weighted absolute log-factor moment is finite and its
  weighted log-factor mean is strictly positive. No `Y log⁺Y` assumption
  or finite offspring count is needed.

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_zero_homogeneous_logMean`
  proves the critical mean-zero case when the weighted absolute log-factor
  moment is finite and nonzero. No second moment or family log moment is needed.

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_infinite_homogeneous_logMoment`
  proves zero original density limit under infinite original family `Y log⁺Y`
  moment and finite weighted negative log-factor moment, without a drift sign.

These are the drift and infinite-family-moment cases in Russell Lyons, *A Simple
Path to Biggins' Martingale Convergence for Branching Random Walk* (1997),
(4), (5), (7), p. 4, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The critical theorem excludes the genuinely degenerate zero-increment case.
No full source iff or exclusion of every zero-increment exception is asserted.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Filter
open scoped _root_.ENNReal _root_.Topology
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

private lemma limsup_top_of_unbounded_log {R : ℕ → ℝ≥0∞}
    (hpos : ∀ n, R n ≠ 0) (hfin : ∀ n, R n ≠ ∞)
    (hunbounded : ¬BddAbove (Set.range (fun n => Real.log (R n).toReal))) :
    limsup R atTop = ∞ := by
  by_contra hn
  obtain ⟨b, hb, hbfin⟩ := exists_between (lt_top_iff_ne_top.mpr hn)
  have he : ∀ᶠ n in atTop, R n < b := eventually_lt_of_limsup_lt hb
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  obtain ⟨c, hc⟩ := (Set.finite_range (fun n : Fin k =>
    Real.log (R n.val).toReal)).bddAbove
  apply hunbounded
  refine ⟨max c (Real.log b.toReal), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hnk : n < k
  · exact (hc (Set.mem_range_self (⟨n, hnk⟩ : Fin k))).trans (le_max_left _ _)
  · have hp : 0 < (R n).toReal := ENNReal.toReal_pos (hpos n) (hfin n)
    exact (Real.log_le_log hp (ENNReal.toReal_mono hbfin.ne (hk n (by omega)).le)).trans
      (le_max_right _ _)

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

/-- Lyons (1997), critical case following (7), corrected version p. 4:
zero actual log-density mean and a nonzero weighted absolute log-factor
moment force zero original density limit. The explicit nondegeneracy is
essential for arbitrary homogeneous family weights. No variance is assumed. -/
theorem ae_limsup_totalWeight_eq_zero_of_zero_homogeneous_logMean
    {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hlogFactor : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) < ∞)
    (hdrift : (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) = 0)
    (hnontrivial : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0)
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
  let ν := familyChildKernel Q B s
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  let X := fun p : Step ι S × ι => Real.log (r p.1 p.2).toReal
  have hrjoint : Measurable (fun p : Step ι S × ι => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  have hX : Measurable X := by fun_prop
  have hi : Integrable X ν := (integrable_familyChildKernel_iff μ r hr s hX).mpr hlogFactor
  have hraw : Integrable id (ν.map X) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).mpr hi
  have hmean : (∫ x : ℝ, x ∂ν.map X) = 0 := by
    rw [integral_map (f := fun x : ℝ => x) hX.aemeasurable
      measurable_id.aestronglyMeasurable]
    exact (integral_familyChildKernel_normalized μ r hr hmass s hX hi).trans hdrift
  have hne : ¬(id : ℝ → ℝ) =ᵐ[ν.map X] 0 := by
    intro he
    have he' : X =ᵐ[ν] 0 := ae_of_ae_map hX.aemeasurable he
    have hz : (∫⁻ p, ENNReal.ofReal |X p| ∂ν) = 0 := by
      calc
        _ = ∫⁻ _p, (0 : ℝ≥0∞) ∂ν := lintegral_congr_ae
          (he'.mono (fun p hp => by simp [hp]))
        _ = 0 := by simp
    have hlin := lintegral_familyChildKernel Q B
      (fun i => (hr i).comp measurable_snd)
      (g := fun p => ENNReal.ofReal |X p|) (by fun_prop) s
    apply hnontrivial
    exact hlin.symm.trans hz
  have hInc (n : ℕ) : Measurable (spineLogIncrement B d n) :=
    measurable_spineLogIncrement B hB.measurableSet_domain hB.measurable_density d n
  have hLaw : HasLaw (fun t n => spineLogIncrement B d n t) (iidSequenceLaw (ν.map X))
      (treeKernel Q B hB (some (Sum.inr v))) :=
    ⟨(measurable_pi_iff.mpr hInc).aemeasurable,
      treeKernel_spineLogIncrementPath μ r hr hmass hs s d⟩
  have ht := BranchProc.ProbabilityTheory.HasLaw.ae_not_bddAbove_displacement_of_zeroMean (hX := hLaw) hraw hmean hne
  apply ae_limsup_totalWeight_eq_zero_of_addressWeight_limsup_top Q B hB v
    (fun n t => spinePrefix d t n)
  filter_upwards [ht, ae_spineWeight_ne_zero Q B hB v d,
    ae_spineWeights_finite Q B hB v d] with t ht hp hf
  have hh : ¬BddAbove (Set.range (fun n => Real.log (spineWeight B d n t).toReal)) := by
    simpa only [AdditivePath.displacement, sum_spineLogIncrement] using ht
  have htop := limsup_top_of_unbounded_log hp (fun n => (hf n).1) hh
  have he (n : ℕ) : spineWeight B d n t =
      addressWeight B n (spinePrefix d t n) (State.treeHistory n
        (fun a => (t a).map (Sum.elim id Subtype.val))) :=
    addressWeight_comap B (Sum.elim id Subtype.val) n _ _
  simpa only [he] using htop

/-- Lyons (1997), the infinite log-family moment argument following (7),
corrected version p. 4. Infinite `Y log⁺Y` forces a zero original density
limit whenever the selected negative logarithmic moment is finite. The
spinal mean may have either sign; no extra independence premise is supplied. -/
theorem ae_limsup_totalWeight_eq_zero_of_infinite_homogeneous_logMoment
    {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hlogFactorNeg : (∑' i, ∫⁻ ξ, r ξ i *
      ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hlogFamily : (∫⁻ ξ, (∑' i, r ξ i) *
      ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) = ∞)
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
  let P := treeKernel Q B hB (some (Sum.inr v))
  let ν := familyChildKernel Q B s
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  let g := fun p : Step ι S × ι => max (Real.log (∑' i, r p.1 i).toReal) 0
  have hg : Measurable g := by
    have hm : Measurable (fun p : Step ι S × ι => ∑' i, r p.1 i) :=
      (Measurable.tsum hr).comp measurable_fst
    fun_prop
  let F := fun (t : List ι → Option (S ⊕ B.domain)) n =>
    generationFamilyChild Subtype.val d n (fun p => t (List.ofFn p.2))
  have hF : Measurable F := by fun_prop
  have hmap : P.map F = iidSequenceLaw ν := treeKernel_spineFamilyPath μ r hr hmass hs s d
  have hZ : Measurable (fun t n => max (Real.log (spineFamilyWeight B d n t).toReal) 0) := by
    apply measurable_pi_iff.mpr
    intro n
    have hm := measurable_spineFamilyWeight B hB.measurableSet_domain hB.measurable_density d n
    fun_prop
  have hLaw : HasLaw (fun t n => max (Real.log (spineFamilyWeight B d n t).toReal) 0)
      (iidSequenceLaw (ν.map g)) P := by
    refine ⟨hZ.aemeasurable, ?_⟩
    rw [← iidSequenceLaw_map_coordinatewise ν g hg, ← hmap,
      Measure.map_map (by fun_prop) hF]
    apply Measure.map_congr
    filter_upwards [ae_homogeneous_spineScores μ r hr hmass hs s d] with t ht
    funext n
    exact congrArg (fun z : ℝ≥0∞ => max (Real.log z.toReal) 0) (ht n).1
  have hi : (∫⁻ x, ENNReal.ofReal x ∂ν.map g) = ∞ := by
    rw [lintegral_map ENNReal.measurable_ofReal hg]
    exact (lintegral_familyChildKernel_family μ r hr s
      (g := fun ξ => ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0))
      (by
        have hsum : Measurable (fun ξ : Step ι S => ∑' i, r ξ i) := Measurable.tsum hr
        fun_prop)).trans hlogFamily
  let X := fun p : Step ι S × ι => Real.log (r p.1 p.2).toReal
  have hrjoint : Measurable (fun p : Step ι S × ι => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  have hX : Measurable X := by fun_prop
  have hneg : Integrable (fun p => min (X p) 0) ν := by
    apply (integrable_familyChildKernel_iff μ r hr s (hX.min measurable_const)).mpr
    have he (x : ℝ) : |min x 0| = max (-x) 0 := by
      by_cases hx : x ≤ 0
      · rw [min_eq_left hx, abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]
      · rw [min_eq_right (by linarith), abs_zero, max_eq_right (by linarith)]
    simpa only [X, he] using hlogFactorNeg
  have hraw : Integrable (fun x : ℝ => min x 0) (ν.map X) :=
    (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hneg
  have hInc (n : ℕ) : Measurable (spineLogIncrement B d n) :=
    measurable_spineLogIncrement B hB.measurableSet_domain hB.measurable_density d n
  have hLawX : HasLaw (fun t n => spineLogIncrement B d n t)
      (iidSequenceLaw (ν.map X)) P :=
    ⟨(measurable_pi_iff.mpr hInc).aemeasurable,
      treeKernel_spineLogIncrementPath μ r hr hmass hs s d⟩
  let a := (∫ x : ℝ, min x 0 ∂ν.map X) - 1
  let c := max 1 (1-a)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hgap : 0 < a + c := by have := le_max_right (1 : ℝ) (1-a); dsimp [c]; linarith
  have hlarge := BranchProc.ProbabilityTheory.HasLaw.ae_frequently_mul_nat_lt_of_infinite_positiveMoment (hX := hLaw) hi hc
  have hlower := BranchProc.ProbabilityTheory.HasLaw.ae_eventually_sum_ge_mul_nat_of_integrable_negativePart (hX := hLawX) hraw
  apply ae_limsup_totalWeight_eq_zero_of_familyWeight_limsup_top Q B hB v
    (fun n t => spinePrefix d t n)
  filter_upwards [hlarge, hlower, ae_spineWeight_ne_zero Q B hB v d,
    ae_spineWeights_finite Q B hB v d] with t hy ht hp hf
  have hR : ∀ᶠ (n : ℕ) in atTop,
      a * (n : ℝ) ≤ Real.log (spineWeight B d n t).toReal := by
    simpa only [sum_spineLogIncrement, a] using ht
  have hh := Asymptotics.limsup_mul_eq_top_of_log_rate_gap hc hgap hp
    (fun n => (hf n).1) hR hy
  have he (n : ℕ) : spineWeight B d n t =
      addressWeight B n (spinePrefix d t n) (State.treeHistory n
        (fun a => (t a).map (Sum.elim id Subtype.val))) :=
    addressWeight_comap B (Sum.elim id Subtype.val) n _ _
  simpa only [he, spineFamilyWeight, stepWeight_comap] using hh

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
