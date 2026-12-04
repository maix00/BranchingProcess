/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.State.Observation.History
public import BranchProc.Probability.BranchingProcess.State.Observation.Line

namespace BranchProc

/-!
# Ancestral state histories on an existing state tree

## Public declarations

In `ProbabilityTheory.BranchingProcess.State`:

* `ancestralHistory d n u t` reads `(t(u.take k)).getD d`, for `0 ≤ k ≤ n`.
  The default records absent nodes without changing the underlying tree.
* `measurable_ancestralHistory` proves measurability of this finite history
  in the tree's generation information at `|u|`. Prefixes longer than `u`
  simply read `u`, so no relation between `n` and `|u|` is needed.

* `measurable_ancestralObservations` jointly reads every inherited state and
  complete strict-ancestor offspring family along a root-indexed address in its
  birth information. No probability or countable-index assumption is needed.

This is a deterministic observation with arbitrary measurable states and child
indices. It uses the existing state tree and its native generation filtration.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.State
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Finset _root_.Preorder
open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

set_option backward.isDefEq.respectTransparency false

variable {S ι : Type*} [MeasurableSpace S]

/-- Ancestral states through time `n`, with an explicit default for absence. -/
def ancestralHistory (d : S) (n : ℕ) (u : List ι) (t : List ι → Option S) :
    Fin (n + 1) → S := fun k => (t (u.take k)).getD d

/-- All prefixes of `u` are observed by generation `|u|`, including when the
requested finite history extends beyond the length of `u`. -/
theorem measurable_ancestralHistory (d : S) (n : ℕ) (u : List ι) :
    Measurable[treeFiltration u.length] (ancestralHistory d n u) := by
  let m := treeFiltration (S := S) (ι := ι) u.length
  let : MeasurableSpace (List ι → Option S) := m
  apply measurable_pi_iff.mpr
  intro k
  have hm := measurable_tree_apply (S := S) (n := u.length) (u.take k)
    (by simp only [List.length_take]; omega)
  have hget : Measurable (fun o : Option S => o.getD d) := by
    have he : (fun o : Option S => o.getD d) = (fun o => o.elim d id) := by
      funext o
      cases o <;> rfl
    rw [he]
    exact measurable_option_elim d measurable_id
  exact hget.comp hm

/-- Joint birth-state and strict-ancestor reproduction observations along a
fixed address, in the existing ancestral information. -/
theorem measurable_ancestralObservations {Root α S : Type*} [MeasurableSpace S]
    (r : Root) (u : List α) :
    Measurable[Tree.ancestralPast
      (MeasurableSpace.comap (rootStates (Root := Root) (α := α) (S := S)) inferInstance)
      (fun v => MeasurableSpace.comap (offspringStates (S := S) v) inferInstance) (r,u)]
      (fun x : Π n : ℕ, (Root × (Fin n → α)) → Option S =>
        ((fun k : Fin (u.length + 1) => stateAt (r, u.take k) x),
         (fun k : Fin u.length => offspringStates (r, u.take k) x))) := by
  let initial := MeasurableSpace.comap
    (rootStates (Root := Root) (α := α) (S := S)) inferInstance
  let coordinate := fun v : RootIndexed.TreeNode Root α =>
    MeasurableSpace.comap (offspringStates (S := S) v) inferInstance
  let : MeasurableSpace (Π n : ℕ, (Root × (Fin n → α)) → Option S) :=
    Tree.ancestralPast initial coordinate (r,u)
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro k
    exact (stateAt_measurable_ancestralPast (S := S) (r,u.take k)).mono
      (Tree.ancestralPast_mono initial coordinate ⟨rfl,List.take_prefix _ _⟩) le_rfl
  · apply measurable_pi_iff.mpr
    intro k
    apply Measurable.of_comap_le
    apply Tree.coordinate_le_ancestralPast initial coordinate
      (show RootIndexed.IsAncestor (r, u.take k) (r,u) from ⟨rfl,List.take_prefix _ _⟩)
    intro h
    have hl := congrArg (fun v : RootIndexed.TreeNode Root α => v.2.length) h
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt k.isLt)] at hl
    omega
end ProbabilityTheory.BranchingProcess.State
