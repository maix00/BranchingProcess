/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.UniformIntegrability
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Kingman.Limit
import Mathlib.Analysis.Subadditive
import BranchProc.Probability.Sequence.IID.Basic

/-!
# Variational formula for the other selected endpoint

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_eq_sInf_normalizedMaximumMean`:
  for fixed N>0, under a nonempty ordered law with E Σ exp(−X_i)=1
  and E|X_0|<∞, if the maximum normalized position converges to v in L¹,
  then v=inf_{n≥1} E[max_i X_n(i)]/n. The maximum is the last rank of
  the zero-start left-selected population. Endpoint integrability and
  mean subadditivity are proved, not assumed.

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_eq_sSup_normalizedMinimumMean`:
  under the same first-moment assumptions, an L¹ minimum speed v equals
  sup_{n≥1} E[min_i X_n(i)]/n. This reuses the existing negative-minimum
  array bound; it does not construct another subadditive sequence.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.4 (4.5), pp.14–15, with left/right reflection.
This is the opposite-endpoint formula to the minimum supremum formula.
The proof uses Mathlib's Fekete theorem and the actual run split, rather
than defining a second Kingman array or changing the selection mechanism.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Combinatorics.Branching
open scoped ENNReal Topology
private lemma repaired_run_maximum_add_le {N : ℕ} (hN : 0 < N)
    (ω : GenerationEnvironment N) (m n : ℕ) :
    measurableRepairedInfiniteOffspringRun (m+n) ((fun _ => 0),ω) ⟨N-1,by omega⟩ ≤
      measurableRepairedInfiniteOffspringRun m ((fun _ => 0),ω) ⟨N-1,by omega⟩ +
      measurableRepairedInfiniteOffspringRun n ((fun _ => 0),fun t => ω (m+t)) ⟨N-1,by omega⟩ := by
  let last : Fin N := ⟨N-1,by omega⟩
  let b := fun t => repairGenerationBatch (ω t)
  have hg : ∀ t, IsGoodInfiniteOffspringBatch (b t) := fun t => repairGenerationBatch_isGood (ω t)
  let state := infiniteOffspringRun b hg (fun _ => 0) m
  have hmono : Monotone state := infiniteOffspringRun_monotone b hg (fun _ => 0)
    (by intro i j hij; rfl) m
  have hle : state ≤ (fun _ => state last) := by
    intro i
    exact hmono (Fin.le_iff_val_le_val.mpr (by dsimp [last]; omega))
  have hcomp := infiniteOffspringRun_mono_initial (fun t => b (m+t))
    (fun t => hg (m+t)) state (fun _ => state last) hle n last
  have hshift := congrFun (infiniteOffspringRun_shift (fun t => b (m+t))
    (fun t => hg (m+t)) (fun _ => 0) (state last) n) last
  rw [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun,
    measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun,
    measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
  change infiniteOffspringRun b hg (fun _ => 0) (m+n) last ≤
    state last + infiniteOffspringRun (fun t => b (m+t)) (fun t => hg (m+t)) (fun _ => 0) n last
  rw [infiniteOffspringRun_split]
  have ht : infiniteOffspringRun (fun t => b (m+t)) (fun t => hg (m+t))
      (fun _ => state last) n last =
      infiniteOffspringRun (fun t => b (m+t)) (fun t => hg (m+t)) (fun _ => 0) n last + state last := by
    simpa only [zero_add] using hshift
  exact hcomp.trans_eq (ht.trans (add_comm _ _))
/-- The common speed is the infimum of the normalized maximum means. -/
theorem speed_eq_sInf_normalizedMaximumMean {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hordered : μ (orderedBySteps realPotential) = 1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    {v : ℝ}
    (hL1 : Tendsto (fun n : ℕ => eLpNorm (fun ω : GenerationEnvironment N =>
      (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) ⟨N-1,by omega⟩ - v)
      (1 : ℝ≥0∞) (generationEnvironmentLaw μ N)) atTop (𝓝 0)) :
    v = sInf (Set.range fun n : ℕ =>
      (∫ ω, measurableRepairedInfiniteOffspringRun (n+1) ((fun _ => 0),ω) ⟨N-1,by omega⟩
        ∂generationEnvironmentLaw μ N)/(n+1 : ℕ)) := by
  let P := generationEnvironmentLaw μ N
  have : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let M : ℕ → GenerationEnvironment N → ℝ := fun n ω =>
    measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) ⟨N-1,by omega⟩
  let u : ℕ → ℝ := fun n => ∫ ω, M n ω ∂P
  have hUI := uniformIntegrable_normalized_repairedInfiniteOffspringRun hN μ hb hne hordered hslot ⟨N-1,by omega⟩
  have hnormint (n : ℕ) : Integrable (fun ω => (n : ℝ)⁻¹ * M n ω) P :=
    (hUI.memLp one_ne_zero n).integrable (by norm_num)
  have hint (n : ℕ) : Integrable (M n) P := by
    by_cases hn : n = 0
    · subst n; simp [M,measurableRepairedInfiniteOffspringRun]
    · convert (hnormint n).const_mul (n : ℝ) using 1
      funext ω
      rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0),one_mul]
  have hmean : Tendsto (fun n : ℕ => u n/(n : ℝ)) atTop (𝓝 v) := by
    have h := tendsto_integral_of_L1' (μ := P) (fun _ => v)
      (Eventually.of_forall hnormint) hL1
    simpa only [u,integral_const_mul,integral_const,probReal_univ,one_smul,div_eq_inv_mul] using h
  have hsub : Subadditive u := by
    intro m n
    let tail : GenerationEnvironment N → GenerationEnvironment N := fun ω t => ω (m+t)
    have ht : Measurable tail := Measurable.of_eval fun _ => measurable_pi_apply _
    have hlaw : P.map tail = P := by
      simpa only [P,tail,generationEnvironmentLaw,BranchProc.ProbabilityTheory.iidSequenceLaw] using
        BranchProc.ProbabilityTheory.iidSequenceLaw_map_natAdd (generationBatchLaw μ N) m
    have hmap : Integrable (M n) (P.map tail) := by rw [hlaw]; exact hint n
    have htail : Integrable (fun ω => M n (tail ω)) P :=
      (integrable_map_measure hmap.aestronglyMeasurable ht.aemeasurable).mp hmap
    calc
      u (m+n) ≤ ∫ ω, M m ω+M n (tail ω) ∂P := by
        apply integral_mono (hint (m+n)) ((hint m).add htail)
        intro ω
        exact repaired_run_maximum_add_le hN ω m n
      _ = u m+u n := by
        rw [integral_add (hint m) htail]
        congr 1
        rw [← integral_map ht.aemeasurable hmap.aestronglyMeasurable,hlaw]
  have hbdd := hmean.bddBelow_range
  have hv : hsub.lim = v := tendsto_nhds_unique (hsub.tendsto_lim hbdd) hmean
  symm
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.range_nonempty _)
  · rintro _ ⟨n,rfl⟩
    rw [← hv]
    exact hsub.lim_le_div hbdd (Nat.succ_ne_zero n)
  · intro a ha
    obtain ⟨n,hn⟩ := ((hmean.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds ha)).exists
    exact ⟨u (n+1)/(n+1 : ℕ),Set.mem_range_self n,hn⟩

/-- The existing negative-minimum block estimate gives the minimum supremum formula. -/
theorem speed_eq_sSup_normalizedMinimumMean {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hordered : μ (orderedBySteps realPotential) = 1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    {v : ℝ}
    (hL1 : Tendsto (fun n : ℕ => eLpNorm (fun ω : GenerationEnvironment N =>
      (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) ⟨0,hN⟩ - v)
      (1 : ℝ≥0∞) (generationEnvironmentLaw μ N)) atTop (𝓝 0)) :
    v = sSup (Set.range fun n : ℕ =>
      (∫ ω, measurableRepairedInfiniteOffspringRun (n+1) ((fun _ => 0),ω) ⟨0,hN⟩
        ∂generationEnvironmentLaw μ N)/(n+1 : ℕ)) := by
  have := generationEnvironmentLaw_isProbability μ N
  let u : ℕ → ℝ := fun n =>
    (∫ ω, measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) ⟨0,hN⟩
      ∂generationEnvironmentLaw μ N)/(n : ℝ)
  have hUI := uniformIntegrable_normalized_repairedInfiniteOffspringRun hN μ hb hne hordered hslot ⟨0,hN⟩
  have hmean : Tendsto u atTop (𝓝 v) := by
    have h := tendsto_integral_of_L1' (μ := generationEnvironmentLaw μ N) (fun _ => v)
      (Eventually.of_forall fun n => (hUI.memLp one_ne_zero n).integrable (by norm_num)) hL1
    simpa only [u,integral_const_mul,integral_const,probReal_univ,one_smul,div_eq_inv_mul] using h
  have hneg : Tendsto (fun n : ℕ => eLpNorm (fun ω => (n : ℝ)⁻¹ *
      repairedInfiniteSelectionSubadditiveArray hN ω 0 n - (-v)) 1
      (generationEnvironmentLaw μ N)) atTop (𝓝 0) := by
    convert hL1 using 1
    funext n
    rw [← eLpNorm_neg]
    congr 1
    funext ω
    simp [repairedInfiniteSelectionSubadditiveArray]
    ring
  have hbound (n : ℕ) : u (n+1) ≤ v := by
    have h := le_normalizedIntegral_repairedInfiniteSelectionSubadditiveArray hN μ hb hne
      hordered hslot hneg (Nat.succ_pos n)
    simp only [repairedInfiniteSelectionSubadditiveArray,integral_neg,neg_div,Nat.zero_add] at h
    dsimp [u]
    linarith
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _)
  · rintro _ ⟨n,rfl⟩;exact hbound n
  · intro a ha
    obtain ⟨n,hn⟩ := ((hmean.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds ha)).exists
    exact ⟨u (n+1),Set.mem_range_self n,hn⟩
end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
