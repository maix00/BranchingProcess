/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Ancestry
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Event
public import BranchProc.Probability.Process.Path.SlopeWindow
import Mathlib.Tactic

/-!
# A selected endpoint supplies an ordinary subtree trial

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_subtree_window_of_endpoint`:
  if every child of every selected ancestor before n has displacement at
  least -R, an endpoint whose reflected displacement exceeds
  v(n-m)+Rm supplies a selected ancestor before n-m with an ordinary
  surviving subtree path below slope -v for m generations.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 4.7, pp.16–17. This applies Lemma 4.6
along the actual selected particle's ancestors on the same pre-sampled
field. The subtree is unrestricted by subsequent selection. No probability,
nonempty or valid-sorting-domain premise is used in this pathwise implication.
-/
public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open Spine

/-- Mallein's endpoint-to-trial implication, reflected to left selection.
The endpoint excess is measured relative to its own initial root. -/
theorem selectedPopulationTotalized_subtree_window_of_endpoint
    {Root α E : Type*} [MeasurableSpace E]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (φ : Potential E)
    (ω : RootIndexed.StepField Root α E) {n m : ℕ} {v R : ℝ}
    (hv : v ≤ R) (hmn : m ≤ n)
    (hstep : ∀ k < n, ∀ q ∈ selectedPopulationTotalized N roots initial φ id k ω,
      ∀ i, survive (ω q.1 q.2) i → -R ≤ (ω q.1 q.2).potentialValue' φ i)
    {p : RootIndexed.TreeNode Root α}
    (hp : p ∈ selectedPopulationTotalized N roots initial φ id n ω)
    (hend : v*(n-m : ℕ)+R*m < -pathPotential φ (ω p.1) p.2) :
    ∃ k ≤ n-m, ∃ q ∈ selectedPopulationTotalized N roots initial φ id k ω,
      (fun u => ω q.1 (q.2++u)) ∈ hasPathHistoryIn φ m 0
        {h | ∀ j : Fin (m+1), h j ≤ -v*j} := by
  have hlen := selectedPopulationTotalized_depth N roots initial φ id n ω p hp
  have hsurv := selectedPopulationTotalized_surviveAlong N roots initial φ id n ω p hp
  let x := fun k => -pathPotential φ (ω p.1) (p.2.take k)
  have hx : ∀ k < n, x (k+1)-x k ≤ R := by
    intro k hk
    have hklen : k < p.2.length := by omega
    have hq := selectedPopulationTotalized_prefix_mem N roots initial φ id ω hp k (by omega)
    have hs := (surviveAlong_root_iff_forall_fin (ω p.1) p.2).mp hsurv ⟨k,hklen⟩
    have hb := hstep k hk (p.1,p.2.take k) hq p.2[k] hs
    dsimp [x]
    rw [List.take_succ_eq_append_getElem hklen, pathPotential_append]
    simp only [Spine.pathPotential_cons, Spine.pathPotential_nil, add_zero]
    simp only [subtreeStepField,List.append_nil]
    linarith
  obtain ⟨k,hk,hwindow⟩ := Process.Path.exists_window_above_slope x hv hmn hx (by
    simpa [x,← hlen] using hend)
  let w := (p.2.drop k).take m
  have hklen : k ≤ p.2.length := by omega
  have hwm : w.length=m := by simp [w,List.length_take,List.length_drop]; omega
  have hpre : surviveAlong (ω p.1) [] (p.2.take (k+m)) := by
    apply surviveAlong_prefix (ω p.1) _ (p.2.drop (k+m))
    simpa using hsurv
  rw [List.take_add] at hpre
  have hws : surviveAlong (fun u => ω p.1 (p.2.take k++u)) [] w := by
    apply (surviveAlong_rebase (ω p.1) (p.2.take k) [] w).mpr
    simpa [w] using (surviveAlong_append (ω p.1) [] (p.2.take k) w).mp hpre |>.2
  refine ⟨k,hk,(p.1,p.2.take k),
    selectedPopulationTotalized_prefix_mem N roots initial φ id ω hp k (by omega),
    w,hwm,hws,?_⟩
  intro j
  have hjm : (j : ℕ) ≤ m := by omega
  have hwj := hwindow j hjm
  have ht : w.take j=(p.2.drop k).take j := by
    simp [w,List.take_take,Nat.min_eq_left hjm]
  have he := pathPotential_append φ (ω p.1) (p.2.take k) ((p.2.drop k).take j)
  rw [← List.take_add] at he
  change pathHistory φ m 0 (subtreeStepField (p.2.take k) (ω p.1)) w j ≤ _
  simp only [pathHistory,zero_add,ht]
  dsimp [x] at hwj
  linarith

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
