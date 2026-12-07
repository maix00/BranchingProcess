/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Continuation

/-!
# Finite path witnesses for the source absorbed population

## Internal proof declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.finite_growth_family`:
  a surviving-growth witness gives more than N distinct genuine terminal
  paths; their positive-time prefixes lie strictly inside the target line.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18, survival/growth event inclusion.
-/
section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower
open BranchProc BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory
set_option backward.isDefEq.respectTransparency false

lemma finite_growth_family {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (S : Step.FiniteSelection ℕ E) {m q N : ℕ} {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) {ω : StepField ℕ E}
    (hω : ω ∈ BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.hasSurvivingGrowth φ S m q N ν ε) :
    ∃ F : Finset (TreeNode ℕ), N < F.card ∧ ∀ w ∈ F,
      w.length=m+q ∧ surviveAlong ω [] w ∧
      ∀ k : Fin (m+q+1),
        pathHistory φ (m+q) 0 ω w k ∈
          (if k.val=0 then Set.Iic 0 else Set.Iio ((1+2*ε)*ν*k)) := by
  classical
  obtain ⟨u,hu,hs,hprefix,hcard,hphysical⟩ := hω
  let G := Selection.Stepwise.population S q (subtreeStepField u ω)
  let F := G.image (fun v => u++v)
  have hinj : Function.Injective (fun v : TreeNode ℕ => u++v) := fun _ _ h => List.append_cancel_left h
  refine ⟨F,?_,?_⟩
  · simpa only [F,Finset.card_image_of_injective _ hinj] using hcard
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  have hvlen := Selection.Stepwise.population_depth S (subtreeStepField u ω) q v hv
  refine ⟨by simp [hu,hvlen],(hphysical q le_rfl v hv).1,?_⟩
  intro k
  by_cases hk0 : k.val=0
  · simp [hk0,pathHistory]
  rw [ite_eq_right hk0]
  change pathHistory φ (m+q) 0 ω (u++v) k < (1+2*ε)*ν*k
  by_cases hk : k.val ≤ m
  · let i : Fin (m+1) := ⟨k.val,by omega⟩
    have he : pathHistory φ (m+q) 0 ω (u++v) k = pathHistory φ m 0 ω u i := by
      have hku : k.val ≤ u.length := by omega
      simp only [pathHistory,List.take_append_of_le_length hku]
      rfl
    rw [he]
    have hh := hprefix i
    have hp : 0 < ε*ν*(k.val : ℝ) := mul_pos (mul_pos hε hν) (Nat.cast_pos.mpr (by omega))
    change pathHistory φ m 0 ω u i ≤ (1+ε)*ν*(k.val : ℝ) at hh
    nlinarith
  · let j := k.val-m
    have hj : j ≤ q := by dsimp [j]; omega
    have hjq : m+j=k.val := by dsimp [j]; omega
    have hvpre := Selection.Stepwise.population_take_mem S (subtreeStepField u ω) hv hj
    have hp := (hphysical j hj (v.take j) hvpre).2
    have htake : (u++v).take k.val = u++v.take j := by
      rw [List.take_append,hu,List.take_of_length_le (by omega : u.length ≤ k.val)]
    simp only [pathHistory,zero_add,htake]
    simpa only [← Nat.cast_add,hjq] using hp

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower
