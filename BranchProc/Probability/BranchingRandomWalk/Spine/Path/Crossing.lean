/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Event

namespace BranchProc

/-!
# First crossing of a lower curve before a terminally collapsing corridor

## Public declarations

- `pathHistory_mem_openLowerClosedUpper_of_no_firstDownCrossing`: a surviving path below the upper curve has strict lower bound on every prefix if no crossing occurs.
- `measure_firstDownCrossings_le_sum_exp_mul_prefix`: bound the union over first crossings by the sum of tilted closed-prefix probabilities.

In `ProbabilityTheory.BranchingRandomWalk.Spine`:

* `firstDownCrossingHistory` records a first crossing of l at generation k,
  with every strict ancestor in (l_j,u_j]. Its measurability is proved by
  `measurableSet_firstDownCrossingHistory`.
* `hasPathHistoryIn_upper_subset_iUnion_firstDownCrossing` proves that a
  surviving path below u through N must first cross l at some 1≤k≤N,
  if l_0<initial and u_N≤l_N. No probability or offspring hypotheses are used.
* `measure_upperPath_le_sum_exp_mul_spinePrefix` gives
  `P(survival below u)≤∑_(k=1)^N exp(l_k−initial) P(l_j<S_j≤u_j,j<k)`.
  Only the original exponential normalization is required, with no moments,
  finite offspring, nonextinction, continuity or stable-attraction premise.

This is the first-moment argument of B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.3, pp.8–9,
reflected to the library's exp(−X) spatial convention. The finite-path
inclusion retains actual surviving prefixes on the original tree. The
existing many-to-one event bound is reused, not reproved.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The first down-crossing at generation k, with the previous upper constraint. -/
def firstDownCrossingHistory (lower upper : ℕ → ℝ) (k : ℕ) :
    Set (Fin (k + 1) → ℝ) :=
  {p | p ⟨k, Nat.lt_succ_self k⟩ ≤ lower k ∧
    ∀ j : Fin k, lower j < p j.castSucc ∧ p j.castSucc ≤ upper j}

theorem measurableSet_firstDownCrossingHistory (lower upper : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (firstDownCrossingHistory lower upper k) := by
  have ht : MeasurableSet {p : Fin (k + 1) → ℝ | p ⟨k, Nat.lt_succ_self k⟩ ≤ lower k} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have hp : MeasurableSet {p : Fin (k + 1) → ℝ |
      ∀ j : Fin k, lower j < p j.castSucc ∧ p j.castSucc ≤ upper j} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      MeasurableSet.iInter fun j : Fin k =>
        (measurableSet_lt measurable_const (measurable_pi_apply j.castSucc)).inter
          (measurableSet_le (measurable_pi_apply j.castSucc) measurable_const)
  exact ht.inter hp

theorem pathHistory_mem_openLowerClosedUpper_of_no_firstDownCrossing
    {ι X : Type*} [MeasurableSpace X] (φ : Potential X) (N : ℕ)
    (initial : ℝ) (lower upper : ℕ → ℝ) (hstart : lower 0 < initial)
    (field : StepField ι X) (u : TreeNode ι) (hu : u.length = N)
    (hs : surviveAlong field [] u)
    (hp : ∀ j : Fin (N+1), pathHistory φ N initial field u j ≤ upper j)
    (hno : field ∉ ⋃ k : Fin N, hasPathHistoryIn (ι:=ι) φ (k+1) initial
      (firstDownCrossingHistory lower upper (k+1))) :
    ∀ j : Fin (N+1), lower j < pathHistory φ N initial field u j ∧
      pathHistory φ N initial field u j ≤ upper j := by
  intro j
  refine ⟨?_, hp j⟩
  by_contra h
  have hex : ∃ k : ℕ, ∃ hk : k ≤ N,
      pathHistory φ N initial field u ⟨k, by omega⟩ ≤ lower k :=
    ⟨j, by omega, le_of_not_gt h⟩
  let k := Nat.find hex
  obtain ⟨hkN, hk⟩ := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := Nat.eq_zero_of_not_pos h
    have hc := hk
    simp only [show Nat.find hex = k from rfl, hz, pathHistory_zero] at hc
    linarith
  have hprevious (j : ℕ) (hj : j < k) :
      lower j < pathHistory φ N initial field u ⟨j, by omega⟩ := by
    by_contra h
    have hmin := Nat.find_min' hex ⟨by omega, le_of_not_gt h⟩
    change k ≤ j at hmin
    omega
  apply hno
  apply Set.mem_iUnion.mpr
  refine ⟨⟨k-1, by omega⟩, ?_⟩
  change field ∈ hasPathHistoryIn φ (k-1+1) initial
    (firstDownCrossingHistory lower upper (k-1+1))
  rw [Nat.sub_add_cancel hkpos]
  have hsurvive : surviveAlong field [] (u.take k) :=
    surviveAlong_prefix field (u.take k) (u.drop k)
      (by simpa only [List.take_append_drop] using hs)
  have hprefix (j : Fin (k+1)) :
      pathHistory φ k initial field (u.take k) j =
        pathHistory φ N initial field u ⟨j, by omega⟩ := by
    simp only [pathHistory, List.take_take, Nat.min_eq_left j.is_le]
  refine ⟨u.take k, by rw [List.length_take, hu]; exact Nat.min_eq_left hkN, hsurvive, ?_, ?_⟩
  · rw [hprefix]
    exact hk
  · intro j
    rw [hprefix]
    exact ⟨hprevious j j.isLt, hp ⟨j, by omega⟩⟩

theorem hasPathHistoryIn_upper_subset_iUnion_firstDownCrossing
    {ι X : Type*} [MeasurableSpace X] (φ : Potential X) (N : ℕ)
    (initial : ℝ) (lower upper : ℕ → ℝ) (hstart : lower 0 < initial)
    (hend : upper N ≤ lower N) :
    hasPathHistoryIn (ι := ι) φ N initial {p | ∀ j : Fin (N + 1), p j ≤ upper j} ⊆
      ⋃ k : Fin N, hasPathHistoryIn (ι := ι) φ (k + 1) initial
        (firstDownCrossingHistory lower upper (k + 1)) := by
  rintro field ⟨u, hu, hs, hp⟩
  by_contra hno
  have h := pathHistory_mem_openLowerClosedUpper_of_no_firstDownCrossing
    φ N initial lower upper hstart field u hu hs hp hno ⟨N, Nat.lt_succ_self N⟩
  exact (not_lt_of_ge (h.2.trans hend)) h.1

theorem measure_upperPath_le_sum_exp_mul_spinePrefix
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (N : ℕ)
    (initial : ℝ) (lower upper : ℕ → ℝ) (hstart : lower 0 < initial)
    (hend : upper N ≤ lower N) :
    offspringFieldLaw μ
      (hasPathHistoryIn (ι := ι) φ N initial {p | ∀ j : Fin (N + 1), p j ≤ upper j}) ≤
      ∑ k : Fin N, ENNReal.ofReal (Real.exp (lower (k + 1) - initial)) *
        tiltedIncrementFieldLaw φ μ {increment |
          ∀ j : Fin (k + 1), lower j < history (k + 1) initial increment j.castSucc ∧
            history (k + 1) initial increment j.castSucc ≤ upper j} := by
  refine (measure_mono
    (hasPathHistoryIn_upper_subset_iUnion_firstDownCrossing φ N initial lower upper hstart hend)).trans ?_
  refine (measure_iUnion_fintype_le (offspringFieldLaw μ) _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  refine (measure_hasPathHistoryIn_le_exp_mul_spineProbability φ μ hboundary (k + 1)
    initial (lower (k + 1)) (firstDownCrossingHistory lower upper (k + 1))
    (measurableSet_firstDownCrossingHistory lower upper (k + 1)) (fun _ h => h.1)).trans ?_
  apply mul_le_mul_right
  apply measure_mono
  intro increment h
  exact h.2

theorem measure_firstDownCrossings_le_sum_exp_mul_prefix
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (N : ℕ)
    (initial : ℝ) (lower upper : ℕ → ℝ) :
    offspringFieldLaw μ (⋃ k : Fin N, hasPathHistoryIn (ι := ι) φ (k+1) initial
        (firstDownCrossingHistory lower upper (k+1))) ≤
      ∑ k : Fin N, ENNReal.ofReal (Real.exp (lower (k+1)-initial)) *
        tiltedIncrementFieldLaw φ μ {increment |
          ∀ j : Fin (k+1), lower j ≤ history k initial increment j ∧
            history k initial increment j ≤ upper j} := by
  refine (measure_iUnion_fintype_le (offspringFieldLaw μ) _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  refine (measure_hasPathHistoryIn_le_exp_mul_spineProbability φ μ hboundary (k+1)
    initial (lower (k+1)) (firstDownCrossingHistory lower upper (k+1))
    (measurableSet_firstDownCrossingHistory lower upper (k+1)) (fun _ h => h.1)).trans ?_
  apply mul_le_mul_right
  apply measure_mono
  intro increment h
  change history (k+1) initial increment ∈ firstDownCrossingHistory lower upper (k+1) at h
  intro j
  have hj := h.2 j
  have he : history (k+1) initial increment j.castSucc = history k initial increment j := by
    simp only [history_eq_fromIncrements, AdditivePath.fromIncrements, Fin.val_castSucc]
  rw [he] at hj
  exact ⟨hj.1.le, hj.2⟩


end ProbabilityTheory.BranchingRandomWalk.Spine
end
