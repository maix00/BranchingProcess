/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.CubicSurvival

/-!
# Exponential population calibration and summable lower-tail bounds

## Public declarations

* `eventually_exp_floor_mul_cubic_survival_ge`: If q≥exp(−aδ), floor(exp(aB))q/4≥exp(a(B−δ−τ)) eventually.
* `eventually_cubic_survival_ge_of_small_mesh`: If k≤nη³, a cubic survival lower bound implies q≥exp(−Cη n^(1/3)).
* `exists_uniform_cubic_survival_ge_of_small_mesh`: For every δ>0, choose η>0 uniformly over diverging k≤nη³ to obtain survival ≥exp(−δ n^(1/3)).
* `summable_linear_mul_exp_neg_exp_cubicRoot`: The sequence (n+1) exp(−exp(c n^(1/3))) is summable for c>0.
* `eventually_exp_floor_failure_le_doubleExp`: The conditional exponential failure is eventually at most a double exponential.
* `summable_of_eventually_linear_mul_doubleExp_bound`: A nonnegative sequence eventually bounded by the double-exponential envelope is summable.
* `measure_iUnion_fin_le_card_mul`: A finite union of events of measure ≤b has measure ≤card(I)b.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem eventually_exp_floor_mul_cubic_survival_ge
    (B δ τ : ℝ) (hB : 0 < B) (hτ : 0 < τ)
    (q : ℕ → ℝ) (hq : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n:ℝ)^(1/3:ℝ))*δ) ≤ q n) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      Real.exp (a*(B-δ-τ)) ≤ (⌊Real.exp (a*B)⌋₊:ℝ)*q n/4 := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hBlim := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hB)
  have hτlim := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hτ)
  filter_upwards [hBlim.eventually_ge_atTop 2,hτlim.eventually_ge_atTop 8,hq] with n hBn hτn hqn
  dsimp only at *
  let a := (n:ℝ)^(1/3:ℝ)
  change 2 ≤ Real.exp (a*B) at hBn
  change 8 ≤ Real.exp (a*τ) at hτn
  change Real.exp (-a*δ) ≤ q n at hqn
  have hfloor : Real.exp (a*B)/2 ≤ (⌊Real.exp (a*B)⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.exp (a*B))]
  have hmul : Real.exp (a*(B-δ-τ))*Real.exp (a*τ) =
      Real.exp (a*B)*Real.exp (-a*δ) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h1 := mul_le_mul_of_nonneg_left hτn (Real.exp_nonneg (a*(B-δ-τ)))
  have h2 := mul_le_mul hfloor hqn (Real.exp_nonneg _) (by positivity : (0:ℝ) ≤ (⌊Real.exp (a*B)⌋₊:ℝ))
  change Real.exp (a*(B-δ-τ)) ≤ (⌊Real.exp (a*B)⌋₊:ℝ)*q n/4
  rw [hmul] at h1
  nlinarith

theorem eventually_cubic_survival_ge_of_small_mesh
    (C η : ℝ) (hC : 0 < C) (hη : 0 < η)
    (k : ℕ → ℕ) (q : ℕ → ℝ)
    (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ (n : ℝ) * η^3)
    (hq : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((k n : ℝ)^(1/3:ℝ))*C) ≤ q n) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n:ℝ)^(1/3:ℝ))*(C*η)) ≤ q n := by
  filter_upwards [hk,hq] with n hn hqn
  have hr : (k n : ℝ)^(1/3:ℝ) ≤ ((n:ℝ)*η^3)^(1/3:ℝ) :=
    Real.rpow_le_rpow (by positivity) hn (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hr
  have he : (η^3)^(1/3:ℝ) = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]
    norm_num
  rw [he] at hr
  apply le_trans _ hqn
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hr hC.le]

theorem exists_uniform_cubic_survival_ge_of_small_mesh
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ))
    (htail : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1 + Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      (∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ (n:ℝ)*η^3) →
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-((n:ℝ)^(1/3:ℝ))*δ) ≤
          (offspringFieldLaw μ (hasPathHistoryIn φ (k n) 0
            {h | ∀ j : Fin (k n+1), h j ≤ (k n:ℝ)^(1/3:ℝ)})).toReal := by
  obtain ⟨C,hC,hq⟩ := eventually_constantBarrier_survival_ge_exp_cubic_simple φ μ hb hcenter hvar htail
  refine ⟨δ/C,div_pos hδ hC,?_⟩
  intro k hklim hk
  let q := fun n : ℕ => (offspringFieldLaw μ (hasPathHistoryIn φ (k n) 0
    {h | ∀ j : Fin (k n+1), h j ≤ (k n:ℝ)^(1/3:ℝ)})).toReal
  have hqk : ∀ᶠ n : ℕ in atTop, Real.exp (-((k n:ℝ)^(1/3:ℝ))*C) ≤ q n := by
    filter_upwards [hklim.eventually hq] with n hn
    dsimp only at hn
    rw [show -C * (k n:ℝ)^(1/3:ℝ) = -((k n:ℝ)^(1/3:ℝ))*C by ring] at hn
    have hfinite : offspringFieldLaw μ (hasPathHistoryIn φ (k n) 0
      {h | ∀ j : Fin (k n+1), h j ≤ (k n:ℝ)^(1/3:ℝ)}) ≠ ∞ :=
      measure_ne_top _ _
    have ht := ENNReal.toReal_mono hfinite hn
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at ht
  have h := eventually_cubic_survival_ge_of_small_mesh C (δ/C) hC
    (div_pos hδ hC) k q hk hqk
  rw [show C*(δ/C) = δ by field_simp] at h
  exact h

theorem summable_linear_mul_exp_neg_exp_cubicRoot (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*Real.exp (-Real.exp (c*(n:ℝ)^(1/3:ℝ)))) := by
  apply (BranchProc.Asymptotics.summable_linear_mul_exp_neg_cubicRoot hc).of_nonneg_of_le
    (fun n => by positivity)
  intro n
  have he : c*(n:ℝ)^(1/3:ℝ) ≤ Real.exp (c*(n:ℝ)^(1/3:ℝ)) := by
    linarith [Real.add_one_le_exp (c*(n:ℝ)^(1/3:ℝ))]
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

theorem eventually_exp_floor_failure_le_doubleExp
    (B δ τ : ℝ) (hB : 0 < B) (hτ : 0 < τ)
    (q : ℕ → ℝ) (hq : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n:ℝ)^(1/3:ℝ))*δ) ≤ q n) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      Real.exp (-((⌊Real.exp (a*B)⌋₊:ℝ)*q n/4)) ≤
        Real.exp (-Real.exp (a*(B-δ-τ))) := by
  filter_upwards [eventually_exp_floor_mul_cubic_survival_ge B δ τ hB hτ q hq] with n hn
  dsimp only at *
  exact Real.exp_le_exp.mpr (neg_le_neg hn)

theorem summable_of_eventually_linear_mul_doubleExp_bound
    (c : ℝ) (hc : 0 < c) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (h : ∀ᶠ n : ℕ in atTop, p n ≤ ((n:ℝ)+1)*
      Real.exp (-Real.exp (c*(n:ℝ)^(1/3:ℝ)))) :
    Summable p := by
  apply (summable_linear_mul_exp_neg_exp_cubicRoot c hc).of_norm_bounded_eventually_nat
  filter_upwards [h] with n hn
  rwa [Real.norm_of_nonneg (hp n)]

theorem measure_iUnion_fin_le_card_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (k : ℕ) (A : Fin (k+1) → Set Ω) (b : ℝ≥0∞)
    (h : ∀ j, μ (A j) ≤ b) :
    μ (⋃ j, A j) ≤ ((k+1:ℕ):ℝ≥0∞)*b := by
  calc
    μ (⋃ j, A j) ≤ ∑' j, μ (A j) := measure_iUnion_le A
    _ = ∑ j, μ (A j) := tsum_fintype _
    _ ≤ ∑ _j : Fin (k+1), b := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [nsmul_eq_mul]

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
