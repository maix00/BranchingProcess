/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.UniformIntegrability
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.RankDifference.Lemmas.AlmostSure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Sublinear differences between ranks of one selected population

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.repairedInfiniteOffspringRun_ae_rank_difference_div_tendsto_zero`:
  under the diameter bound assumptions, (X_n(i)−X_n(j))/n→0 almost surely,
  simultaneously for every i,j, for any deterministic initial cloud.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.repairedInfiniteOffspringRun_rank_difference_div_tendsto_L1_zero`:
  for ordered offspring under the same assumptions and zero initial cloud,
  the difference tends to zero in L¹, using the common envelope's uniform
  integrability rather than a second Kingman argument.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.4, pp.14–15. Both coordinates belong to the
same population and selection mechanism, not to reflected processes.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Combinatorics.Branching
open scoped ENNReal Topology

/-- Every same-population rank difference is sublinear, almost surely. -/
theorem repairedInfiniteOffspringRun_ae_rank_difference_div_tendsto_zero {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hs : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ)
    (hm : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hi : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (x : Fin N → ℝ) :
    ∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i j,
      Tendsto (fun n : ℕ => (measurableRepairedInfiniteOffspringRun n (x,ω) i -
        measurableRepairedInfiniteOffspringRun n (x,ω) j)/(n : ℝ)) atTop (𝓝 0) := by
  have he (k : ℕ) := ae_eventually_run_diameter_lt_linear hN μ hb hne hs hm hi x
    (by positivity : (0:ℝ)<1/((k:ℝ)+1))
  filter_upwards [ae_all_iff.mpr he] with ω hω
  intro i j
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp (hω k)
  refine ⟨max n0 1,?_⟩
  intro n hn
  have hnpos : (0:ℝ)<(n:ℝ) := by exact_mod_cast (le_max_right n0 1).trans hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hnpos]
  apply (div_lt_iff₀ hnpos).mpr
  apply lt_trans (abs_lt.mpr ⟨?_,hn0 n ((le_max_left n0 1).trans hn) i j⟩)
    (mul_lt_mul_of_pos_right hk hnpos)
  have h := hn0 n ((le_max_left n0 1).trans hn) j i
  linarith


/-- Same-population rank differences converge to zero in L¹. -/
theorem repairedInfiniteOffspringRun_rank_difference_div_tendsto_L1_zero
    {N : ℕ} (hN : 2 ≤ N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hordered : μ (orderedBySteps realPotential) = 1)
    (hm : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hi : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (i j : Fin N) :
    Tendsto (fun n : ℕ => eLpNorm (fun ω : GenerationEnvironment N =>
      (measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i -
        measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) j)/(n : ℝ))
      (1 : ℝ≥0∞) (generationEnvironmentLaw μ N)) atTop (𝓝 0) := by
  have := generationEnvironmentLaw_isProbability μ N
  have hs : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ := by
    filter_upwards [(mem_ae_iff_prob_eq_one (orderedBySteps_measurable realPotential)).mpr hordered]
      with ξ hξ
    exact hξ.isSiblingClosed
  have hpos : 0 < N := by omega
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ := by
    exact ((memLp_two_iff_integrable_sq
      ((value'_measurable 0).aestronglyMeasurable)).mpr hi).integrable (by norm_num) |>.norm
  have hui := (uniformIntegrable_normalized_repairedInfiniteOffspringRun
    hpos μ hb hne hordered hslot i).unifIntegrable.sub
    (uniformIntegrable_normalized_repairedInfiniteOffspringRun hpos μ hb hne hordered hslot j).unifIntegrable
  let f : ℕ → GenerationEnvironment N → ℝ := fun n ω =>
    (measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i -
      measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) j)/(n : ℝ)
  have hfmeas (n : ℕ) : AEStronglyMeasurable (f n) (generationEnvironmentLaw μ N) := by
    have hr : Measurable (fun ω : GenerationEnvironment N =>
        measurableRepairedInfiniteOffspringRun n ((fun _ : Fin N => 0),ω)) := (measurable_measurableRepairedInfiniteOffspringRun (N := N) n).comp
      (measurable_const.prodMk measurable_id)
    exact (((measurable_pi_apply i).comp hr).sub
      ((measurable_pi_apply j).comp hr)).div_const (n : ℝ) |>.aestronglyMeasurable
  have hui' : UnifIntegrable f (1 : ℝ≥0∞) (generationEnvironmentLaw μ N) := by
    refine (unifIntegrable_congr_ae ?_).mp hui
    intro n
    filter_upwards [] with ω
    dsimp [f]
    ring
  have hconv := repairedInfiniteOffspringRun_ae_rank_difference_div_tendsto_zero
    hN μ hb hne hs hm hi (fun _ => 0)
  have h := tendsto_Lp_finite_of_tendsto_ae (μ := generationEnvironmentLaw μ N)
    (p := (1 : ℝ≥0∞)) (by norm_num) (by norm_num) hfmeas (memLp_const (0 : ℝ)) hui'
    (hconv.mono fun _ hω => hω i j)
  convert h using 1
  funext n
  congr 1
  funext ω
  simp [f]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
