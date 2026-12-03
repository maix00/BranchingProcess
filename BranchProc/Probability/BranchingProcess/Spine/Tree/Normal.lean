/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Construction
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Normal

namespace BranchProc

/-!
# Complete descendant-tree laws of normal particles

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `treeKernel_normal` proves that the entire tree from a normal root is
  the original `Q`-tree with all present states embedded by `Sum.inl`.
* `treeKernel_normal_map` erases that role and recovers the original law:
  `Law(erase(T) | normal root s) = State.treeKernel Q s`.

* `traj_normalDescendantTrees` proves the conditional product law at distinct
  current normal nodes: `Law((erase(Tⱼ))ⱼ | history) = ⊗ⱼ P^Q_(sⱼ)`.
  The family of roots and current states is arbitrary.

These give the original-law assertion for nonspinal descendant trees used
in Zhan Shi, *Branching Random Walks* (2015), §4.5, proof of Theorem 4.3
immediately before (4.12),
[author lecture notes](https://igor-kortchemski.perso.math.cnrs.fr/MAP575/docs/brw.pdf).
These specialize `LocalBias.Tree.Normal`; the independent historical harmonic
route is retained under `LiteratureProofTest.Shi2015.NormalTrees`.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- From a normal root, the complete role-valued tree is an embedded original tree. -/
theorem treeKernel_normal (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s) (s : Option S) :
    treeKernel Q hh harmonic (s.map Sum.inl) =
      (State.treeKernel Q s).map (fun t u => (t u).map Sum.inl) := by
  exact LocalBias.treeKernel_normal Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s

/-- Forgetting normal roles gives exactly the original complete subtree law. -/
theorem treeKernel_normal_map (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s) (s : Option S) :
    (treeKernel Q hh harmonic (s.map Sum.inl)).map
      (fun t u => (t u).map (Sum.elim id Subtype.val)) = State.treeKernel Q s := by
  exact LocalBias.treeKernel_normal_map Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s

/-- Normal descendant trees are conditionally independent original trees at their current states. -/
theorem traj_normalDescendantTrees {Root J : Type*}
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (a : ℕ)
    (history : Π k : Finset.Iic a,
      (Root × (Fin k.1 → ι)) → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
    (roots : J → Root × (Fin a → ι)) (hinj : Function.Injective roots)
    (states : J → Option S)
    (hstates : ∀ j, history ⟨a, by simp⟩ (roots j) = (states j).map Sum.inl) :
    letI := reproductionKernel_isMarkovKernel Q hh harmonic
    ((Kernel.traj
      (X := fun n : ℕ => (Root × (Fin n → ι)) →
        Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
      (State.generationHistoryKernel (reproductionKernel Q h)) a history).map
      (fun x j (u : List ι) =>
        (x (a + u.length) ((roots j).1, Fin.append (roots j).2 u.get)).map
          (Sum.elim id Subtype.val))) =
      Measure.infinitePi (fun j => State.treeKernel Q (states j)) := by
  exact LocalBias.traj_normalDescendantTrees Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) a history roots hinj states hstates

end ProbabilityTheory.BranchingProcess.Spine

end
