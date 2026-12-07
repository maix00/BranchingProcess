/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Basic
public import BranchProc.Probability.Kernel.Survival.Basic
public import BranchProc.Probability.Kernel.Step.Endpoint
public import BranchProc.Probability.Sequence.IID.Basic

/-!
# Marked entrance boxes and endpoint continuations

## Public declarations

* `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.Moving.Entrance.entrance_endpoint_lower`:
  for an arbitrary joint increment/mark law ν, a prefix of p steps in a fixed
  box and a uniform endpoint continuation of probability at least q give
  P(corridor and endpoint at time p+r) ≥ ν(box)^p q. The prefix ends in the
  actual interval [−(y+drift)p,−(x+drift)p]; its marks and those of the suffix
  obey the same cutoff. No increment/mark independence is required.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.10. Native killed kernels and their finite products are
used directly; this statement has no branching-law or stable-attraction premise.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.Moving.Entrance
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.ENNReal _root_.Classical

private theorem prefix_endpoint_mem (p : ℕ) (x y A threshold drift width : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hdrift : 0 ≤ drift) (hA : A ≤ threshold)
    (hfit : (y + drift) * p ≤ width)
    {s : ℕ → ℝ × ℝ}
    (hs : ∀ j < p, (s j).1 ∈ Set.Icc (-y) (-x) ∧ (s j).2 ≤ A) :
    s ∈ corridorEndpointEvent (-width) 0 drift threshold p 0
      (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) := by
  have hsum (k : ℕ) (hk : k ≤ p) :
      -(y+drift)*k ≤ AdditivePath.displacement k (fun j => (s j).1-drift) ∧
        AdditivePath.displacement k (fun j => (s j).1-drift) ≤ -(x+drift)*k := by
    constructor
    · calc
        _ = ∑ j ∈ Finset.range k, (-(y+drift)) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun j hj => by
          have h := (hs j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).1.1
          linarith)
    · calc
        _ ≤ ∑ j ∈ Finset.range k, (-(x+drift)) :=
          Finset.sum_le_sum (fun j hj => by
            have h := (hs j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).1.2
            linarith)
        _ = _ := by simp; ring
  have hyd : 0 ≤ y + drift := add_nonneg (hx.trans hxy) hdrift
  refine ⟨⟨?_, fun j hj => (hs j hj).2.trans hA⟩, ?_⟩
  · intro j
    have h := hsum (j.val+1) (by omega)
    push_cast at h
    have hj : (j.val+1 : ℝ) ≤ p := by exact_mod_cast (show j.val+1 ≤ p by omega)
    have hmul := mul_le_mul_of_nonneg_left hj hyd
    simp only [zero_add, Set.mem_Icc]
    constructor
    · linarith
    · have hh : 0 ≤ (x+drift)*(j.val+1) := mul_nonneg (by positivity) (by positivity)
      exact h.2.trans (by linarith)
  · change 0 + AdditivePath.displacement p (fun j => (s j).1-drift) ∈
      Set.Icc (-(y+drift)*p) (-(x+drift)*p)
    simpa only [zero_add, Set.mem_Icc] using hsum p le_rfl

/-- The deterministic-prefix Markov step of Mallein v2 Lemma 3.4, p.10.
The statement permits p=floor(ε a_n), retains the exact prefix endpoint
interval, and uses the same cutoff on both parts of the path. -/
theorem entrance_endpoint_lower (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (p remaining : ℕ) (x y A threshold drift width : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hdrift : 0 ≤ drift) (hA : A ≤ threshold)
    (hfit : (y+drift)*p ≤ width) (target : Set ℝ) (htarget : MeasurableSet target)
    (q : ℝ≥0∞)
    (hsuffix : ∀ z ∈ Set.Icc (-(y+drift)*p) (-(x+drift)*p), q ≤
      iidSequenceLaw ν (corridorEndpointEvent (-width) 0 drift threshold remaining z target)) :
    ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} ^ p * q ≤
      iidSequenceLaw ν
        (corridorEndpointEvent (-width) 0 drift threshold (p+remaining) 0 target) := by
  let step := Kernel.restrictNoise (killedMarkedStep (-width) 0 drift) {z | z.2 ≤ threshold}
  have hm : Measurable (Function.uncurry step) :=
    Kernel.measurable_restrictNoise _ (killedMarkedStep_measurable _ _ _)
      (measurableSet_le measurable_snd measurable_const)
  let K := Kernel.ofPartialStep ν step hm
  have hkernel (r : ℕ) (z : ℝ) (D : Set ℝ) (hD : MeasurableSet D) :
      (K ^ r) z D = iidSequenceLaw ν
        (corridorEndpointEvent (-width) 0 drift threshold r z D) := by
    rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw ν step hm hD]
    simp only [step, endsInPrefix_restrictNoise_killedMarkedStep_iff, Set.ofPred_mem_eq]
  have hprefix : ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} ^ p ≤
      (K ^ p) 0 (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) := by
    rw [hkernel _ _ _ measurableSet_Icc]
    have hbox : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} :=
      (measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_le measurable_snd measurable_const)
    rw [← iidSequenceLaw_measure_forall_lt ν _ hbox p]
    apply measure_mono
    intro s hs
    exact prefix_endpoint_mem p x y A threshold drift width hx hxy hdrift hA hfit hs
  have hglue := Kernel.mul_pow_apply_le_pow_add_apply_of_mem K p remaining 0
    (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) target measurableSet_Icc htarget q
    (by intro z hz; rw [hkernel _ _ _ htarget]; exact hsuffix z hz)
  rw [hkernel _ _ _ htarget] at hglue
  calc
    _ ≤ q * (K ^ p) 0 (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) := by
      simpa only [mul_comm] using mul_le_mul_left hprefix q
    _ ≤ _ := hglue


end BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.Moving.Entrance
