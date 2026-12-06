/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Speed
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Affine
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Affine
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Domain
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Normalization
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.SpinalWeightTail.Affine
public import Mathlib.Probability.IdentDistrib

namespace BranchProc

/-!
# Speeds in the original coordinates

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_drift_logSq_limit`:
  the actual original raw process has the same deterministic speed from every
  nonempty finite initial cloud of size at most capacity, almost surely and in
  `L¹`. With `β>0`, `E Σ exp(-β X)=exp(-βv)`, centered tilted increment
  `Y=β(X-v)` of positive finite variance `σ_Y²`, Mallein's weak reproductive
  tail and a physical leftmost positive first moment,
  `(log N)² (v_N-v) → π²σ_Y²/(2β)`.
  The raw law need not be ordered or boundary-normalized; no neighboring
  exponential moment or derivatives of the log-Laplace transform are required.

The proof uses the positive affine normalization in B. Jaffuel, “The critical
barrier for the survival of branching random walk with absorption,” AIHP 48
(2012), §1 p. 990, DOI 10.1214/11-AIHP453, then the subsequent AI-developed first-moment speed
extension of the original result of WANG Yiyang, *Asymptotic Speed of the N-Branching Random Walk with
Infinite Offspring* (unpublished Fudan University dissertation, 2026), March 24, 2026
version, Theorem 1.2
with B. Mallein's weak condition (1.9), arXiv:1503.03762v2.
This is a finite-variance theorem, not the full stable-spine speed theorem.
-/

@[expose] public section

open _root_.Asymptotics _root_.BranchProc.Asymptotics _root_.MeasureTheory
open _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

set_option backward.isDefEq.respectTransparency false

/-- The original-model speed formula, without assuming the original Laplace
quantity is one. Both finite-capacity convergences refer to the actual raw law. -/
theorem exists_speed_with_drift_logSq_limit
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    {beta drift sigma : ℝ} (hbeta : 0 < beta)
    (hnonempty : μ nonemptySupport = 1)
    (hweight : (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ) =
      ENNReal.ofReal (Real.exp (-beta * drift)))
    (htail : BranchProc.MeasureTheory.HasVanishingQuadraticTail
      (tiltedFamilyChildLaw realPotential (-beta) μ)
      (fun p => Real.log (totalPotentialWeight realPotential (-beta) p.1).toReal +
        beta * p.1.potentialValue' realPotential p.2))
    (hfirst : Integrable (fun ξ : Step ℕ ℝ => max ((ξ.ranked realPotential 0).getD 0) 0) μ)
    (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      ((ENNReal.ofReal (Real.exp (beta * drift)) • tiltedPotentialLaw realPotential (-beta) μ).map
        (fun x => beta * (x - drift))) (sigma ^ 2))
 :
    ∃ speed : ℕ → ℝ,
      (∀ N m : ℕ, 0 < m → m ≤ N → ∀ initial : Fin m → ℝ,
        let P := finiteRootStepFieldLaw μ m
        let endpoint := fun field n =>
          RootIndexed.selectedPopulationEndpointWithParameter m N n (initial, field)
        (∀ᵐ field ∂P, HasAsymptoticSpeed (𝕜 := ℝ) (endpoint field) (speed N)) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field =>
          (n : ℝ)⁻¹ * endpoint field n - speed N) 1 P) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * (speed N - drift)) atTop
        (𝓝 (((Real.pi ^ 2 / 2) * sigma ^ 2) / beta)) := by
  have hfinite : (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ) ≠ ∞ := by
    rw [hweight]
    exact ENNReal.ofReal_ne_top
  let L := StepLaw.ranked realPotential μ
    (ae_lowerFinite_of_finite_exponentialWeight realPotential μ (neg_neg_of_pos hbeta) hfinite)
  let LY := L.affine beta (-beta * drift) hbeta.le
  let _ : IsProbabilityMeasure L.raw := by change IsProbabilityMeasure μ; infer_instance
  let _ : IsProbabilityMeasure LY.raw := by change IsProbabilityMeasure μ; infer_instance
  have hboundary : HasBoundaryNormalization LY.potential LY.raw := by
    change HasBoundaryNormalization (realPotential.affine beta (-beta * drift)) μ
    simpa only [hweight, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp] using
      hasBoundaryNormalization_affine_logLaplace realPotential μ beta
        (by rw [hweight]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hfinite
  have htailY : HasSpinalWeightTail LY.potential LY.raw :=
    (hasSpinalWeightTail_affine_iff realPotential μ beta (-beta * drift)
      (ae_totalPotentialWeight_ne_top realPotential μ (-beta) hfinite)).2 htail
  have hfirstL : HasLeftmostFirstMoment L := by
    change Integrable (fun ξ : Step ℕ ℝ =>
      max ((ξ.ranked realPotential).potentialValue' realPotential 0) 0) μ
    simpa [Step.potentialValue', Step.potentialAt?, realPotential] using hfirst
  have hfirstY : HasLeftmostFirstMoment LY := L.affine_hasLeftmostFirstMoment
    hfirstL beta (-beta * drift) hbeta.le
  have hspineY : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) LY.sortedPotentialImage) (sigma ^ 2) := by
    rw [LY.tiltedPotentialLaw_sortedPotentialImage]
    change IsCenteredSecondMoment
      (tiltedPotentialLaw (realPotential.affine beta (-beta * drift)) (-1) μ) _
    rw [tiltedPotentialLaw_affine]
    have hs := hspine
    rw [Measure.map_smul _ (show Measurable (fun x : ℝ => beta * (x - drift))
      from by fun_prop).aemeasurable] at hs
    simpa only [neg_one_mul, neg_mul, one_mul, neg_neg, sub_eq_add_neg, mul_add, mul_neg] using hs
  have hnormLaw : LY.sortedPotentialImage =
      L.sorted.map (Step.map (fun x => beta * x + -beta * drift)) := rfl
  obtain ⟨speedY, hspeedY, hlogY⟩ := exists_speed_with_logSq_limit LY
    hnonempty hboundary htailY hfirstY hsigma hspineY
  let speed (N : ℕ) := drift + speedY N / beta
  refine ⟨speed, ?_, ?_⟩
  · intro N m hm hmN initial
    let _ : MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ) := ⊤
    let P := finiteRootStepFieldLaw μ m
    let PY := finiteRootStepFieldLaw LY.sortedPotentialImage m
    let endpoint := fun (field : FiniteRootStepField m ℕ ℝ) n =>
      RootIndexed.selectedPopulationEndpointWithParameter m N n (initial, field)
    let endpointY := fun (field : FiniteRootStepField m ℕ ℝ) n =>
      RootIndexed.selectedPopulationEndpointWithParameter m N n ((fun r => beta * initial r), field)
    have he : Measurable endpoint := Measurable.of_eval fun n =>
      (RootIndexed.measurable_selectedPopulationEndpointWithParameter m N n).comp
        (measurable_const.prodMk measurable_id)
    have heY : Measurable endpointY := Measurable.of_eval fun n =>
      (RootIndexed.measurable_selectedPopulationEndpointWithParameter m N n).comp
        (measurable_const.prodMk measurable_id)
    have hid : IdentDistrib endpointY (fun field n => beta * endpoint field n +
        (n : ℝ) * (-beta * drift)) PY P := by
      refine ⟨heY.aemeasurable, ?_, ?_⟩
      · exact (Measurable.of_eval fun n =>
          (measurable_const.mul ((measurable_pi_apply n).comp he)).add
            measurable_const).aemeasurable
      · change (finiteRootStepFieldLaw LY.sortedPotentialImage m).map _ = _
        rw [hnormLaw]
        exact RootIndexed.endpointTrajectoryLaw_affine_sorted m N hm hmN L
          (ae_isLeftLocallyFinite_of_exponentialMoment μ hbeta hfinite) hnonempty
          initial beta (-beta * drift) hbeta
    obtain ⟨hasY, hl1Y⟩ := hspeedY N m hm hmN (fun r => beta * initial r)
    have hpositive : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact_mod_cast hn.ne'
    constructor
    · have hmSpeed : MeasurableSet {p : ℕ → ℝ | HasAsymptoticSpeed (𝕜 := ℝ) p (speedY N)} := by
        exact measurableSet_tendsto (𝓝 (speedY N)) fun n =>
          measurable_const.mul (measurable_pi_apply n)
      have hraw := hid.ae_snd hmSpeed hasY
      filter_upwards [hraw] with field hf
      have ht := (hf.add_const (beta * drift)).div_const beta
      apply (tendsto_congr' _).1 (show Tendsto _ atTop (𝓝 (speed N)) from by
        convert ht using 1 <;> dsimp [speed] <;> field_simp [hbeta.ne'] <;> ring)
      filter_upwards [hpositive] with n hn
      simp only [smul_eq_mul, div_eq_mul_inv, mul_add, mul_sub]
      field_simp [hbeta.ne', hn]
      ring
    · have hnorms (n : ℕ) : eLpNorm (fun field =>
          (n : ℝ)⁻¹ * endpointY field n - speedY N) 1 PY =
        eLpNorm (fun field => (n : ℝ)⁻¹ *
          (beta * endpoint field n + (n : ℝ) * (-beta * drift)) - speedY N) 1 P :=
        (hid.comp (show Measurable (fun p : ℕ → ℝ => (n : ℝ)⁻¹ * p n - speedY N)
          from by fun_prop)).eLpNorm_eq 1
      have hscaled : Tendsto (fun n : ℕ => eLpNorm (fun field =>
          (n : ℝ)⁻¹ * (beta * endpoint field n + (n : ℝ) * (-beta * drift)) - speedY N)
          1 P) atTop (𝓝 0) := (tendsto_congr hnorms).1 hl1Y
      have hres := ENNReal.Tendsto.const_mul hscaled
        (Or.inr (by simp : ‖beta⁻¹‖ₑ ≠ ∞))
      simp only [mul_zero] at hres
      apply (tendsto_congr' _).1 hres
      filter_upwards [hpositive] with n hn
      rw [← eLpNorm_const_smul]
      congr 1
      funext field
      dsimp [speed]
      field_simp [hbeta.ne', hn]
      ring
  · have h := hlogY.div_const beta
    convert h using 1
    funext N
    dsimp [speed]
    ring

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed

end
