/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.Step.Noise.Restriction
public import BranchProc.Probability.Sequence.Maximal.RareEvents

namespace BranchProc

/-!
# Uniform transition retention after rare noise exclusions

## Public declarations

- `BranchProc.ProbabilityTheory.Kernel.pow_apply_restrictNoise_ge_sub_error`:
  for an arbitrary measurable partial update with probability noise law `ν`,
  `K^m(x,A).toReal - m ν(acceptedᶜ) ≤ K_restricted^m(x,A).toReal`.
- `BranchProc.ProbabilityTheory.Kernel.eventually_pow_restrictNoise_ge_sub`:
  if `length_n ν(accepted_nᶜ)→0`, for every `ε>0` eventually this difference
  is at most `ε`, uniformly over all `m≤length_n`, all states and measurable
  terminal sets. The state space need only be measurable.

The mark may be correlated with the update and the terminal event. The
existing partial-step kernel and its IID prefix law are reused, with no new
process. No variance, stable index, tail power or prescribed cutoff scale is
required. This is the local exclusion step in B. Mallein, “N-branching random
walk with α-stable spine,” arXiv:1503.03762v2, Lemma 2.6, pp. 6–7, after
(2.8). Its original global threshold is retained when evaluating a shorter
block; it is not replaced by the block's length.
-/

@[expose] public section
namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal

/-- The finite-step loss is bounded by the probability of at least one
rejected noise observation, and hence by the sum of its marginals. -/
theorem pow_apply_restrictNoise_ge_sub_error
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : S → E → Option S) (hs : Measurable (Function.uncurry step))
    (accepted : Set E) (ha : MeasurableSet accepted)
    (m : ℕ) (x : S) (target : Set S) (htarget : MeasurableSet target) :
    ((ofPartialStep ν step hs ^ m) x target).toReal - (m : ℝ) * ν.real acceptedᶜ ≤
      ((ofPartialStep ν (restrictNoise step accepted)
        (measurable_restrictNoise step hs ha) ^ m) x target).toReal := by
  have hcoord (j : ℕ) : HasLaw (fun ω : ℕ → E => ω j) ν (iidSequenceLaw ν) :=
    ⟨(measurable_pi_apply j).aemeasurable, iidSequenceLaw_map_apply ν j⟩
  have h := measureReal_sub_sum_le_inter_all_of_hasLaw
    (Finset.range m) (fun j _ => hcoord j) (fun _ => acceptedᶜ) (fun _ _ => ha.compl)
    {ω | EndsInPrefix step target m x ω}
  rw [pow_apply_ofPartialStep_eq_iidSequenceLaw ν step hs htarget,
    pow_apply_ofPartialStep_eq_iidSequenceLaw ν _ _ htarget]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mem_range,
    Set.mem_compl_iff, not_not, endsInPrefix_restrictNoise_iff, Set.ofPred_and,
    Measure.real] using h

/-- Vanishing block error controls all shorter transitions at once. No
independence between rejection and state evolution is assumed. -/
theorem eventually_pow_restrictNoise_ge_sub
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : ℕ → S → E → Option S)
    (hs : ∀ n, Measurable (Function.uncurry (step n)))
    (accepted : ℕ → Set E) (ha : ∀ n, MeasurableSet (accepted n))
    {length : ℕ → ℕ}
    (herror : Tendsto (fun n => (length n : ℝ) * ν.real (accepted n)ᶜ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ≤ length n, ∀ x : S, ∀ target : Set S,
      MeasurableSet target →
      ((ofPartialStep ν (step n) (hs n) ^ m) x target).toReal - ε ≤
        ((ofPartialStep ν (restrictNoise (step n) (accepted n))
          (measurable_restrictNoise (step n) (hs n) (ha n)) ^ m) x target).toReal := by
  filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn
  intro m hm x target ht
  have hmono : (m : ℝ) * ν.real (accepted n)ᶜ ≤
      (length n : ℝ) * ν.real (accepted n)ᶜ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) measureReal_nonneg
  have h := pow_apply_restrictNoise_ge_sub_error ν (step n) (hs n)
    (accepted n) (ha n) m x target ht
  linarith

end ProbabilityTheory.Kernel

end
