/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.RankDifference
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Kingman.Limit

/-!
# Common speed of every rank in the selected population

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.repairedInfiniteOffspringRun_allRanks_ae_and_L1_speed`:
  a nonempty ordered supercritical law with E Σ exp(−X_i)=1 and
  E[X_0²]<∞ gives one deterministic v for all ranks of the same N-particle
  process from every deterministic full initial cloud: X_n(i)/n→v almost
  surely and in L¹, with v independent of that cloud. Stable
  attraction, centering and reproductive-tail conditions are unnecessary.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.4, pp.14–15, reflected to left selection.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Combinatorics.Branching
open scoped ENNReal Topology

/-- Every rank of the same selected population shares the Kingman speed. -/
private lemma allRanks_zero_ae_and_L1_speed
    {N : ℕ} (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hordered : μ (orderedBySteps realPotential) = 1)
    (hm : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hi : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) :
    ∃ v : ℝ,
      (∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i : Fin N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i) atTop (𝓝 v)) ∧
      ∀ i : Fin N, Tendsto (fun n : ℕ => eLpNorm (fun ω : GenerationEnvironment N =>
        (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i - v)
        (1 : ℝ≥0∞) (generationEnvironmentLaw μ N)) atTop (𝓝 0) := by
  have := generationEnvironmentLaw_isProbability μ N
  have hs : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ := by
    filter_upwards [(mem_ae_iff_prob_eq_one (orderedBySteps_measurable realPotential)).mpr hordered]
      with ξ hξ
    exact hξ.isSiblingClosed
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ := by
    exact ((memLp_two_iff_integrable_sq
      ((value'_measurable 0).aestronglyMeasurable)).mpr hi).integrable (by norm_num) |>.norm
  obtain ⟨c,hmin,_⟩ := repairedInfiniteSelection_tendsto_constant_L1_of_leftmostMoment
    hN μ hb hne hordered hslot
  have hgap : ∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i j : Fin N,
      Tendsto (fun n : ℕ => (measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i -
        measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) j)/(n : ℝ)) atTop (𝓝 0) := by
    by_cases htwo : 2 ≤ N
    · exact repairedInfiniteOffspringRun_ae_rank_difference_div_tendsto_zero
        htwo μ hb hne hs hm hi (fun _ => 0)
    · have hN1 : N = 1 := by omega
      subst N
      filter_upwards [] with ω
      intro i j
      have hij : i = j := Subsingleton.elim _ _
      simp only [hij,sub_self,zero_div]
      exact tendsto_const_nhds
  have hconv : ∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i : Fin N,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i) atTop (𝓝 (-c)) := by
    filter_upwards [hmin,hgap] with ω hω hdiff
    intro i
    have h := (hdiff i ⟨0,hN⟩).add hω.neg
    convert h using 1
    · funext n
      simp only [repairedInfiniteSelectionSubadditiveArray]
      ring
    · simp
  refine ⟨-c,hconv,?_⟩
  intro i
  apply tendsto_Lp_finite_of_tendsto_ae (μ := generationEnvironmentLaw μ N)
    (p := (1 : ℝ≥0∞)) (by norm_num) (by norm_num)
  · intro n
    exact (measurable_const.mul ((measurable_pi_apply i).comp
      ((measurable_measurableRepairedInfiniteOffspringRun n).comp
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  · exact memLp_const (-c)
  · exact (uniformIntegrable_normalized_repairedInfiniteOffspringRun hN μ hb hne hordered hslot i).unifIntegrable
  · exact hconv.mono fun _ hω => hω i

/-- The same speed works for every deterministic full initial population. -/
theorem repairedInfiniteOffspringRun_allRanks_ae_and_L1_speed
    {N : ℕ} (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hordered : μ (orderedBySteps realPotential) = 1)
    (hm : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hi : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) :
    ∃ v : ℝ, ∀ initial : Fin N → ℝ,
      (∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i : Fin N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          measurableRepairedInfiniteOffspringRun n (initial,ω) i) atTop (𝓝 v)) ∧
      ∀ i : Fin N, Tendsto (fun n : ℕ => eLpNorm (fun ω : GenerationEnvironment N =>
        (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n (initial,ω) i - v)
        (1 : ℝ≥0∞) (generationEnvironmentLaw μ N)) atTop (𝓝 0) := by
  have := generationEnvironmentLaw_isProbability μ N
  obtain ⟨v,hzero,_⟩ := allRanks_zero_ae_and_L1_speed hN μ hb hne hordered hm hi
  refine ⟨v,?_⟩
  intro initial
  let C := infiniteSelectionStateNorm hN initial
  have hC : 0 ≤ C := (abs_nonneg (initial ⟨0,hN⟩)).trans
    (abs_position_le_infiniteSelectionStateNorm hN initial ⟨0,hN⟩)
  have hbound (n : ℕ) (ω : GenerationEnvironment N) (i : Fin N) :
      |measurableRepairedInfiniteOffspringRun n (initial,ω) i -
        measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i| ≤ C := by
    rw [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun,
      measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
    apply infiniteOffspringRun_abs_sub_le
    intro j
    simpa only [sub_zero] using abs_position_le_infiniteSelectionStateNorm hN initial j
  let E : ℕ → Fin N → GenerationEnvironment N → ℝ := fun n i ω =>
    (n : ℝ)⁻¹ * (measurableRepairedInfiniteOffspringRun n (initial,ω) i -
      measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i)
  have hEnorm (n : ℕ) (i : Fin N) (ω : GenerationEnvironment N) : |E n i ω| ≤ C/(n : ℝ) := by
    dsimp [E]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),div_eq_mul_inv,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound n ω i) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hEconv (i : Fin N) (ω : GenerationEnvironment N) :
      Tendsto (fun n : ℕ => E n i ω) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat C)
    · intro n; exact norm_nonneg _
    · intro n; simpa only [Real.norm_eq_abs] using hEnorm n i ω
  have hconv : ∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i : Fin N,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        measurableRepairedInfiniteOffspringRun n (initial,ω) i) atTop (𝓝 v) := by
    filter_upwards [hzero] with ω hω
    intro i
    convert (hEconv i ω).add (hω i) using 1
    · funext n; dsimp [E]; ring
    · simp
  refine ⟨hconv,?_⟩
  intro i
  have hEm (n : ℕ) : AEStronglyMeasurable (E n i) (generationEnvironmentLaw μ N) := by
    have hr (x : Fin N → ℝ) : Measurable (fun ω : GenerationEnvironment N =>
        measurableRepairedInfiniteOffspringRun n (x,ω) i) :=
      (measurable_pi_apply i).comp ((measurable_measurableRepairedInfiniteOffspringRun n).comp
        (measurable_const.prodMk measurable_id))
    exact (measurable_const.mul ((hr initial).sub (hr (fun _ => 0)))).aestronglyMeasurable
  have hEUI : UnifIntegrable (fun n => E n i) (1 : ℝ≥0∞) (generationEnvironmentLaw μ N) := by
    apply (unifIntegrable_const (ι := ℕ) (by norm_num) (by norm_num)
      (memLp_const C : MemLp (fun _ : GenerationEnvironment N => C) 1 (generationEnvironmentLaw μ N))).ae_mono hEm
    intro n
    filter_upwards [] with ω
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_of_nonneg hC]
    apply ENNReal.ofReal_le_ofReal
    apply (hEnorm n i ω).trans
    by_cases hn : n = 0
    · simp [hn,hC]
    · apply div_le_self hC
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ :=
    ((memLp_two_iff_integrable_sq ((value'_measurable 0).aestronglyMeasurable)).mpr hi).integrable (by norm_num) |>.norm
  have hui := hEUI.add (uniformIntegrable_normalized_repairedInfiniteOffspringRun
    hN μ hb hne hordered hslot i).unifIntegrable
  have hUI : UnifIntegrable (fun n : ℕ => fun ω : GenerationEnvironment N =>
      (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n (initial,ω) i)
      (1 : ℝ≥0∞) (generationEnvironmentLaw μ N) := by
    apply hui.ae_eq
    intro n
    filter_upwards [] with ω
    dsimp [E]
    ring
  apply tendsto_Lp_finite_of_tendsto_ae (μ := generationEnvironmentLaw μ N)
    (p := (1 : ℝ≥0∞)) (by norm_num) (by norm_num)
  · intro n
    exact (measurable_const.mul ((measurable_pi_apply i).comp
      ((measurable_measurableRepairedInfiniteOffspringRun n).comp
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  · exact memLp_const v
  · exact hUI
  · exact hconv.mono fun _ hω => hω i

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
