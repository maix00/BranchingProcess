/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Tail
public import BranchProc.Probability.Process.RandomWalk.Path.Truncation.Concentration
import BranchProc.Probability.ConvergenceInDistribution.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace BranchProc

/-!
# Stable-domain truncation bias from scalar attraction

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_eventually_truncationBias_bound_of_stable_attraction`:
  a canonical stable norming with 0<α<2, regularly varying two-sided tail, and
  convergence of the uncentered normalized sums imply, for every r>0,
  an eventual finite bound on n|m_(rB_n)|/B_n.

There is no sine-centering or moment assumption. Scalar convergence keeps
most sums in a fixed normalized interval. At a large fixed cutoff, the
existing IID union and centered-truncation second-moment inequalities force
the deterministic bias to remain bounded. Comparing cutoffs gives the
assertion for every r. The limiting law need only be a probability measure.
This supplies the missing index-one bias input for the stable functional
limit used in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Theorem 2.4, p. 5, without adding a zero-drift premise.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private lemma exists_eventually_sum_window_of_attraction
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (3 / 4 : ℝ) ≤
        iidSequenceLaw ν {path | |AdditivePath.blockSum 0 n path| ≤ R * B n} := by
  obtain ⟨K, _, hK, hmass⟩ := _root_.MeasurableSet.exists_lt_isCompact
    (μ := μ) MeasurableSet.univ
    (by rw [measure_univ, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
          (by norm_num : (7 / 8 : ℝ) < 1))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_lt
  have hmass' : ENNReal.ofReal (3 / 4 : ℝ) < μ (Set.Ioo (-R) R) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 7 / 8)).mpr
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) |>.trans_le (hmass.le.trans (measure_mono ?_))
    intro x hx
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hKR x hx)
  have hport := BranchProc.MeasureTheory.TendstoInDistribution.measure_map_le_liminf_of_isOpen
    hDOA.tendstoInDistribution (G := Set.Ioo (-R) R) isOpen_Ioo
  rw [Measure.map_id] at hport
  have hstrict := hmass'.trans_le hport
  have hbounded : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n => (iidSequenceLaw ν).map (normalizedIidSum B (fun _ => 0) n) (Set.Ioo (-R) R)) :=
    Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => bot_le)
  have hprob := eventually_lt_of_lt_liminf hstrict hbounded
  refine ⟨R, hR, ?_⟩
  filter_upwards [hprob, hDOA.eventually_scale_pos] with n hn hB
  rw [Measure.map_apply (normalizedIidSum_measurable _ _ _) measurableSet_Ioo] at hn
  refine hn.le.trans (measure_mono ?_)
  intro path hp
  have heq : normalizedIidSum B (fun _ => 0) n path =
      AdditivePath.blockSum 0 n path / B n := by
    simp only [normalizedIidSum, sub_zero, AdditivePath.blockSum_zero_start,
      AdditivePath.displacement, div_eq_mul_inv, mul_comm]
  have habs : |AdditivePath.blockSum 0 n path / B n| < R := by
    rw [← heq]
    exact abs_lt.mpr hp
  rw [abs_div, abs_of_pos hB] at habs
  exact ((div_lt_iff₀ hB).mp habs).le

private lemma exists_eventually_bias_at_large_cutoff
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ} (hnorm : IsStableNorming α ν B)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x | u < |x|}) (-α))
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0)) :
    ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |truncatedIncrementMean ν (K * B n)| / B n ≤ C := by
  obtain ⟨R, hR, hgood⟩ := exists_eventually_sum_window_of_attraction hDOA
  have htailScale : Tendsto (fun K : ℝ => ((2 - α) / α) * K ^ (-α))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα₀).const_mul ((2 - α) / α)
  obtain ⟨K, hK, hKtail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htailScale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).exists
  let M := K ^ (2 - α) + 1
  let D := 4 * (M + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have htailLimit := hnorm.tendsto_nat_mul_twoSidedTail_mul_of_regularlyVarying
    hα₀ hα₂ htail hK
  have hmomentLimit := hnorm.tendsto_nat_mul_truncatedSecondMoment_mul_div_sq
    hα₀ hα₂ htail hK
  have hTquarter : ((2 - α) / α) * K ^ (-α) < (1 / 4 : ℝ) := by linarith
  have hMmargin : K ^ (2 - α) < M := by dsimp [M]; linarith
  refine ⟨K, hK, R + D, by positivity, ?_⟩
  filter_upwards [hgood, hDOA.eventually_scale_pos, eventually_gt_atTop (0 : ℕ),
    htailLimit.eventually (gt_mem_nhds hTquarter),
    hmomentLimit.eventually (gt_mem_nhds hMmargin)]
    with n hgoodN hB hn htailN hmomentN
  by_contra hbad
  have hmean : R * B n + D * B n < (n : ℝ) * |truncatedIncrementMean ν (K * B n)| := by
    have h := (lt_div_iff₀ hB).mp (lt_of_not_ge hbad)
    nlinarith
  have hsmall := measure_abs_sum_le_of_large_truncated_mean ν hn (mul_pos hD hB) hmean
  have htailE : (n : ℝ≥0∞) * ν {x | K * B n < |x|} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    apply (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), measureReal_def] using htailN.le
  have hmoment : (n : ℝ) * truncatedSecondMoment ν (K * B n) / (D * B n) ^ 2 ≤ (1 / 4 : ℝ) := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hB)).mp hmomentN
    have hbudget : M ≤ D ^ 2 / 4 := by dsimp [D]; nlinarith [sq_nonneg M]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hD hB))).mpr
    have hh := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (B n))
    nlinarith
  have h := hgoodN.trans (hsmall.trans (add_le_add htailE (ENNReal.ofReal_le_ofReal hmoment)))
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4)] at hreal
  norm_num at hreal

/-- Scalar attraction supplies finite normalized truncation-bias bounds for
0<α<2. No zero-sine condition or untruncated increment moment is needed. -/
theorem exists_eventually_truncationBias_bound_of_stable_attraction
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ} (hnorm : IsStableNorming α ν B)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x | u < |x|}) (-α))
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0)) :
    ∀ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |truncatedIncrementMean ν (r * B n)| / B n ≤ C := by
  obtain ⟨K, hK, C, hC, hbound⟩ :=
    exists_eventually_bias_at_large_cutoff hnorm hα₀ hα₂ htail hDOA
  intro r hr
  let k := min r K
  let M := max r K
  have hk : 0 < k := lt_min hr hK
  have hM : 0 < M := lt_of_lt_of_le hr (le_max_left _ _)
  have ht := hnorm.tendsto_nat_mul_twoSidedTail_mul_of_regularlyVarying
    hα₀ hα₂ htail hk
  let T := ((2 - α) / α) * k ^ (-α)
  have hT : 0 < T := mul_pos (div_pos (sub_pos.mpr hα₂) hα₀)
    (Real.rpow_pos_of_pos hk _)
  refine ⟨C + M * (T + 1), by positivity, ?_⟩
  filter_upwards [hbound, hDOA.eventually_scale_pos,
    ht.eventually (gt_mem_nhds (by dsimp [T]; linarith : T < T + 1))]
    with n hn hB htailN
  have hdiff := abs_truncatedIncrementMean_sub_le ν
    (r := r * B n) (s := K * B n)
    ((mul_pos hr hB).le.trans (le_max_left _ _))
  have hmin : min (r * B n) (K * B n) = k * B n := by
    dsimp [k]; exact (min_mul_of_nonneg _ _ hB.le).symm
  have hmax : max (r * B n) (K * B n) = M * B n := by
    dsimp [M]; exact (max_mul_of_nonneg _ _ hB.le).symm
  rw [hmin, hmax] at hdiff
  have htriangle := abs_add_le (truncatedIncrementMean ν (K * B n))
    (truncatedIncrementMean ν (r * B n) - truncatedIncrementMean ν (K * B n))
  have hmean : |truncatedIncrementMean ν (r * B n)| ≤
      |truncatedIncrementMean ν (K * B n)| + M * B n * ν.real {x | k * B n < |x|} := by
    have heq : truncatedIncrementMean ν (K * B n) +
        (truncatedIncrementMean ν (r * B n) - truncatedIncrementMean ν (K * B n)) =
        truncatedIncrementMean ν (r * B n) := by ring
    rw [heq] at htriangle
    exact htriangle.trans (add_le_add le_rfl hdiff)
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n)) hB.le
  have heq : (n : ℝ) * (|truncatedIncrementMean ν (K * B n)| +
      M * B n * ν.real {x | k * B n < |x|}) / B n =
        (n : ℝ) * |truncatedIncrementMean ν (K * B n)| / B n +
          M * ((n : ℝ) * ν.real {x | k * B n < |x|}) := by field_simp [hB.ne']
  rw [heq] at hscaled
  exact hscaled.trans (add_le_add hn
    (mul_le_mul_of_nonneg_left htailN.le hM.le))

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
end
