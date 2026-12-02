/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Probability.BranchingProcess.Spine.LocalBias.Tree.Immigration
public import Probability.BranchingProcess.Spine.LocalBias.StoppingLine.FiniteGeneration
import all Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Lemmas.Truncation

/-!
# Total density conditioned on the normal immigration boundary

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `condLExp_totalWeight_le_immigrationMass` bounds the erased total density
  of the actual biased tree conditioned at its first-normal line:
  `E_hat[W_n(erase(T)) | F_L] ≤ mass_(L∧n)(B.comap erase,T)`.

The right side is the actual ancestral mass of immigration roots before `n`
plus the unexited generation mass. It is not an assumed compensator. The
proof reuses the existing deterministic cut decomposition, the strong branching
conditional normal-subtree law, and native conditional monotone summation.
The admissibility assumption concerns `B` under the original `Q`; the pulled
back weights are **not** assumed admissible under biased reproduction.
No moment, harmonicity, finite family, mean-preserving line, generation
observability or uniform integrability is needed, and the initial role-valued
root law is arbitrary.

This is the immigration conditional-density upper bound in Russell Lyons,
*A Simple Path to Biggins' Martingale Convergence for Branching Random Walk*
(1997), proof of (iv) ⇒ (iii), corrected author version of 20 April 2012,
p. 5, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The line mass still needs
identification with the spinal prefix/sibling series before applying that
criterion; this theorem does not assert the full Biggins equivalence.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open Classical MeasureTheory Combinatorics.Branching Combinatorics.UlamHarris Finset Preorder
open scoped ENNReal
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]

set_option backward.isDefEq.respectTransparency false

/-- Conditional immigration bound on the actual biased state-tree process,
with the original ancestral factors pulled back through role erasure. -/
theorem condLExp_totalWeight_le_immigrationMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Unit → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (n : ℕ) :
    let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
    let erase : S ⊕ B.domain → S := Sum.elim id Subtype.val
    let line := fun t : List α → Option (S ⊕ B.domain) =>
      RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
    letI := reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ x ∂State.generationPathLaw (reproductionKernel Q B) initial,
      (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
        (fun x => totalWeight B n (fun k p => (x k.1 p).map erase)) | hL.measurableSpace] x ≤
      StoppingLine.mass (B.comap erase) (fun t => RootIndexed.Line.truncate (line t) n)
        (fun u => State.stateAt ((),u) x) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let P := State.generationPathLaw (reproductionKernel Q B) initial
  let f : S ⊕ B.domain → S := Sum.elim id Subtype.val
  have hf : Measurable f := measurable_id.sumElim measurable_subtype_coe
  let Cb := B.comap f
  have hD := measurableSet_domain_comap B hf hB.measurableSet_domain
  have hr := measurable_density_comap B hf hB.measurable_density
  let tree (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) :=
    fun u => State.stateAt ((), u) x
  let line := fun t : List α → Option (S ⊕ B.domain) =>
    RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  have hline (x) : line (tree x) = normalEntranceLine B x := by
    dsimp only [line, normalEntranceLine, State.firstEntranceLine]
    congr 1
    ext ⟨r,u⟩
    cases r
    simp only [Set.mem_ofPred_eq, Set.mem_range, tree]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨Sum.inl s, ⟨s,rfl⟩, hs⟩
    · rintro ⟨_, ⟨s,rfl⟩, hs⟩
      exact ⟨s,hs⟩
  have hread (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) (m : ℕ) :
      State.treeHistory m (tree x) = frestrictLe m x := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  let X (u : List α) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) : ℝ≥0∞ :=
    if ((),u) ∈ line (tree x) ∧ u.length < n then
      addressWeight Cb u.length u.get (frestrictLe u.length x) *
        totalWeight Cb (n-u.length)
          (State.treeHistory (n-u.length) (State.descendantTree ((),u) x)) else 0
  let C (u : List α) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) : ℝ≥0∞ :=
    if ((),u) ∈ line (tree x) ∧ u.length < n then
      addressWeight Cb u.length u.get (frestrictLe u.length x) else 0
  let U (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) :=
    StoppingLine.unexitedMass Cb line n (tree x)
  have hOpt : Tree.IsOptionalLine
      (Tree.linePast (MeasurableSpace.comap State.rootStates inferInstance)
        (fun u => MeasurableSpace.comap (State.offspringStates u) inferInstance))
      (fun x => line (tree x)) := by
    simpa only [funext hline] using hL
  have hU : Measurable[hL.measurableSpace] U := by
    have hi := StoppingLine.measurable_unexitedMass Cb hD hr hOpt n
    have hs : hOpt.measurableSpace = hL.measurableSpace := by
      apply MeasurableSpace.ext
      intro A
      change (MeasurableSet A ∧ ∀ ℓ, RootIndexed.IsLine ℓ →
        MeasurableSet[Tree.linePast
          (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α)
            (S := S ⊕ B.domain)) inferInstance)
          (fun u => MeasurableSpace.comap (State.offspringStates (S := S ⊕ B.domain) u)
            inferInstance) ℓ] (A ∩ {x | RootIndexed.Line.Precedes (line (tree x)) ℓ})) ↔
        (MeasurableSet A ∧ ∀ ℓ, RootIndexed.IsLine ℓ →
        MeasurableSet[Tree.linePast
          (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α)
            (S := S ⊕ B.domain)) inferInstance)
          (fun u => MeasurableSpace.comap (State.offspringStates (S := S ⊕ B.domain) u)
            inferInstance) ℓ] (A ∩ {x | RootIndexed.Line.Precedes (normalEntranceLine B x) ℓ}))
      simp only [hline]
    rw [← hs]
    exact hi
  have hW (m : ℕ) : Measurable (fun t : List α → Option (S ⊕ B.domain) =>
      totalWeight Cb m (State.treeHistory m t)) :=
    (measurable_totalWeight Cb hD hr m).comp (State.measurable_treeHistory m)
  have hm (u : List α) : Measurable (X u) := by
    have hcond : MeasurableSet {x | ((),u) ∈ line (tree x) ∧ u.length < n} := by
      by_cases hu : u.length < n
      · simpa only [hline, hu, and_true] using hL.toIsRandomLine.measurableSet_mem ((),u)
      · simp only [hu, and_false, Set.ofPred_false]
        exact MeasurableSet.empty
    exact (((measurable_addressWeight Cb hD hr _ _).comp (measurable_frestrictLe _)).mul
      ((hW _).comp (State.descendantTree_measurable ((),u)))).ite hcond measurable_const
  have hc (u : List α) : ∀ᵐ x ∂P, P⁻[X u | hL.measurableSpace] x ≤ C u x := by
    by_cases hu : u.length < n
    · have hi := condLExp_immigrationAddressContinuation_le Q B hB initial () u.length u.get
        (fun _ => n-u.length) measurable_const
      simp only [List.ofFn_get] at hi
      have hh (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) (m : ℕ) :
          (fun k : Iic m => fun p : Unit × (Fin k.1 → α) => x k.1 ((),p.2)) =
            frestrictLe m x := by
        funext k ⟨r,z⟩
        cases r
        rfl
      simp only [← addressWeight_comap, hh] at hi
      have he : X u = {x | ((),u) ∈ normalEntranceLine B x}.indicator (fun x =>
          addressWeight Cb u.length u.get (frestrictLe u.length x) *
            totalWeight B (n-u.length) (State.treeHistory (n-u.length) (fun v =>
              (State.descendantTree ((),u) x v).map f))) := by
        funext x
        by_cases hx : ((),u) ∈ normalEntranceLine B x
        · simp only [X,hline,hu,and_true,hx,ite_true,Set.indicator_of_mem (show x ∈ {x | ((),u) ∈ normalEntranceLine B x} from hx)]
          rw [show Cb = B.comap f from rfl, totalWeight_comap]
          rfl
        · simp only [X,hline,hu,and_true,hx,ite_false,Set.indicator_of_notMem (show x ∉ {x | ((),u) ∈ normalEntranceLine B x} from hx)]
      rw [he]
      simpa only [C,hline,hu,and_true,Set.indicator,Set.mem_ofPred_eq,f,P,Cb] using hi
    · have hX : X u = 0 := by funext x; simp [X, hu]
      have hC : C u = 0 := by funext x; simp [C, hu]
      rw [hX,hC,condLExp_zero]
      exact Filter.Eventually.of_forall fun _ => le_rfl
  have hsum : ∀ᵐ x ∂P, P⁻[(fun x => ∑' u, X u x) | hL.measurableSpace] x ≤
      ∑' u, C u x := by
    have hi := condLExp_tsum (P := P) hL.measurableSpace (fun u => (hm u).aemeasurable)
    have he : (∑' u, X u) = (fun x => ∑' u, X u x) := funext fun _ => ENNReal.tsum_apply
    rw [← he]
    filter_upwards [hi, ae_all_iff.mpr hc] with x hx hcx
    rw [hx, ENNReal.tsum_apply]
    exact tsum_le_tsum hcx
  have hdecomp : (fun x => totalWeight Cb n (frestrictLe n x)) =
      (fun x => ∑' u, X u x) + U := by
    funext x
    have hi := StoppingLine.totalWeight_eq_lineContinuations_add_unexited
      Cb n (tree x) (line (tree x)) (hOpt.isLine x)
    simp only [hread] at hi
    exact hi
  have hXm : Measurable (fun x => ∑' u, X u x) := Measurable.tsum hm
  have ha := condLExp_add_left (P := P) (mΩ := hL.measurableSpace) U hXm.aemeasurable
  have hu := condLExp_eq_self hL.measurableSpace_le P hU
  change ∀ᵐ x ∂P, P⁻[(fun x => totalWeight B n (fun k p => (x k.1 p).map f)) |
    hL.measurableSpace] x ≤ _
  have hw : (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain) => totalWeight B n (fun k p => (x k.1 p).map f)) =
      (fun x => totalWeight Cb n (frestrictLe n x)) := by
    funext x
    exact (totalWeight_comap B f n _).symm
  rw [hw,hdecomp]
  filter_upwards [ha,hsum] with x hx hs
  rw [hx, Pi.add_apply, hu]
  calc
    _ ≤ (∑' u, C u x) + U x := add_le_add_left hs _
    _ = _ := by
      simpa only [hread,C,U] using
        (StoppingLine.mass_truncate_eq_lowMass_add_unexited Cb line (tree x) (hOpt.isLine x) n).symm

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
