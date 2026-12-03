/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight
public import BranchProc.Probability.BranchingProcess.State.Observation.Line

namespace BranchProc

/-!
# Birth information of ancestral density products

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_addressWeight_ancestralPast`
  proves that an existing address-density product is measurable in its strict
  ancestors' reproduction information. States and root/child index sets are
  arbitrary; only the eligible domain and each local density must be measurable.
  No branching probability law, normalization, countability or optional line
  is required.

This is the ancestral-factor measurability used when applying the strong
branching property to the conditional mass calculation of Biggins and Kyprianou,
*Measure change in multitype branching* (2004), Lemma 14.2, p. 578,
DOI 10.1239/aap/1086957585. It uses the existing density recursion;
no new weight or path representation is defined.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal

variable {Root α S : Type*} [MeasurableSpace S]
local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Root) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" =>
  fun u : RootIndexed.TreeNode Root α =>
    MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance
set_option backward.isDefEq.respectTransparency false

/-- A local-density product is known at birth: all its factors concern strict
ancestors' reproduction, even though each factor may read the whole family. -/
theorem measurable_addressWeight_ancestralPast
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (r : Root) (n : ℕ) (z : Fin n → α) :
    Measurable[Tree.ancestralPast initialInformation reproductionInformation (r, List.ofFn z)]
      (fun x : Π k : ℕ, (Root × (Fin k → α)) → Option S =>
        addressWeight B n z (fun k p => x k.1 (r, p.2))) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let parent : RootIndexed.TreeNode Root α := (r, List.ofFn (Fin.init z))
    let child : RootIndexed.TreeNode Root α := (r, List.ofFn z)
    have hrel : RootIndexed.IsAncestor parent child := by
      refine ⟨rfl, ?_⟩
      have he : List.ofFn z = List.ofFn (Fin.init z) ++ [z (Fin.last n)] := by
        simpa only [List.concat_eq_append, Fin.init_def] using List.ofFn_succ' z
      change List.ofFn (Fin.init z) <+: List.ofFn z
      rw [he]
      exact List.prefix_append _ _
    have hne : parent ≠ child := by
      intro he
      have hi := congrArg (fun u : RootIndexed.TreeNode Root α => u.2.length) he
      simp [parent, child] at hi
    have hsub := Tree.ancestralPast_mono initialInformation reproductionInformation hrel
    have hprev := (ih (Fin.init z)).mono hsub le_rfl
    have hs := (State.stateAt_measurable_ancestralPast (S := S) parent).mono hsub le_rfl
    have hξ : Measurable[Tree.ancestralPast initialInformation reproductionInformation child]
        (State.offspringStates (S := S) parent) :=
      Measurable.of_comap_le (Tree.coordinate_le_ancestralPast initialInformation
        reproductionInformation hrel hne)
    have he (x : Π k : ℕ, (Root × (Fin k → α)) → Option S) :
        State.offspringStates parent x =
          fun i => x (n + 1) (r, Fin.snoc (Fin.init z) i) := by
      funext i
      dsimp only [State.offspringStates, parent]
      have hlist : List.ofFn (Fin.snoc (Fin.init z) i) = List.ofFn (Fin.init z) ++ [i] := by
        simpa only [List.concat_eq_append, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] using
          List.ofFn_succ' (Fin.snoc (Fin.init z) i)
      rw [← hlist]
      exact State.stateAt_ofFn x (n + 1) (r, Fin.snoc (Fin.init z) i)
    have hn (x : Π k : ℕ, (Root × (Fin k → α)) → Option S) :
        State.stateAt parent x = x n (r, Fin.init z) :=
      State.stateAt_ofFn x n (r, Fin.init z)
    have hm := hprev.mul ((measurable_stepWeight B hD hr (z (Fin.last n))).comp
      (hs.prodMk hξ))
    change Measurable[Tree.ancestralPast initialInformation reproductionInformation child]
      (fun x => addressWeight B n (Fin.init z) (fun k p => x k.1 (r, p.2)) *
        stepWeight B (State.stateAt parent x) (State.offspringStates parent x)
          (z (Fin.last n))) at hm
    simpa only [addressWeight, he, hn] using hm

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
