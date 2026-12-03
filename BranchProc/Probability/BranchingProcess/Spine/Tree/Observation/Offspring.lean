/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path
public import BranchProc.Combinatorics.BranchingWalk.Step.DistinguishedChild

namespace BranchProc

/-!
# Offspring family and distinguished-index observations

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `familyChild` erases roles and reads the unique distinguished child index.
* `measurable_familyChild` proves its measurability on countably indexed families.
* `generationFamilyChild`, `measurable_generationFamilyChild`, and
  `generationFamilyChild_eq` read the distinguished child’s complete sibling
  family from one population generation, without looking at the past.
* `generationFamilyChild_eq_of_isRay` identifies the observation along any
  realized distinguished ray with its actual family and next slot.
* `familyChild_distinguishChild` recovers `(ξ,i)` from the deterministic
  eligible-child distinction. No probability or normalization is used.

This is the family/index observation in Russell Lyons, *A Simple Path to
Biggins' Martingale Convergence for Branching Random Walk* (1997), proof of
(iv) ⇒ (iii), p. 5, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. It is independent of the tree law.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching

/-- Erase roles and read the distinguished child index of a family. -/
noncomputable def familyChild {S T ι : Type*} (erase : T → S) (d : ι)
    (ξ : Step ι (S ⊕ T)) : Step ι S × ι :=
  (ξ.map (Sum.elim id erase), distinguishedIndex d ξ)

@[fun_prop]
theorem measurable_familyChild {S T ι : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSpace ι] [Countable ι]
    {erase : T → S} (he : Measurable erase) (d : ι) :
    Measurable (familyChild erase d) :=
  (Step.map_measurable (measurable_id.sumElim he)).prodMk
    (measurable_distinguishedIndex d)

/-- A distinguished eligible child retains its original family and index. -/
theorem familyChild_distinguishChild {S ι : Type*} (P : S → Prop)
    (d : ι) (ξ : Step ι S) (i : ι) {s : S}
    (hs : ξ i = some s) (hP : P s) :
    familyChild Subtype.val d (Step.distinguishChild P ξ i) = (ξ, i) := by
  apply Prod.ext (Step.distinguishChild_map P ξ i)
  apply distinguishedIndex_eq d _ i ⟨s, hP⟩
    (Step.distinguishChild_selected P ξ i hs hP)
  intro j hji
  rw [Step.distinguishChild_other P ξ i j hji]
  cases ξ j <;> simp

/-- Read the family containing the unique distinguished child in generation
`n+1`, together with that child's slot. The parent address is recovered from
this generation alone, so the observation has no dependence on future states. -/
noncomputable def generationFamilyChild {S T ι : Type*} (erase : T → S) (d : ι)
    (n : ℕ) (y : (Unit × (Fin (n+1) → ι)) → Option (S ⊕ T)) : Step ι S × ι :=
  let q := distinguishedIndex ((), fun _ => d) y
  (Step.map (Sum.elim id erase) (fun i => y (q.1, Fin.snoc (Fin.init q.2) i)),
    q.2 (Fin.last n))

@[fun_prop]
theorem measurable_generationFamilyChild {S T ι : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {erase : T → S} (he : Measurable erase) (d : ι) (n : ℕ) :
    Measurable (generationFamilyChild erase d n) := by
  let I := Unit × (Fin (n+1) → ι)
  have hm : Measurable (fun p : I × (I → Option (S ⊕ T)) =>
      (Step.map (Sum.elim id erase) (fun i => p.2 (p.1.1, Fin.snoc (Fin.init p.1.2) i)),
        p.1.2 (Fin.last n))) := by
    apply measurable_from_prod_countable_right
    intro q
    change Measurable (fun y : I → Option (S ⊕ T) =>
      (Step.map (Sum.elim id erase) (fun i => y (q.1, Fin.snoc (Fin.init q.2) i)),
        q.2 (Fin.last n)))
    exact ((Step.map_measurable (measurable_id.sumElim he)).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _)).prodMk measurable_const
  exact hm.comp ((measurable_distinguishedIndex _).prodMk measurable_id)

/-- On a population with one distinguished child the whole sibling family and
its slot are observed exactly, even if sibling states coincide. -/
theorem generationFamilyChild_eq {S T ι : Type*} (erase : T → S) (d : ι) (n : ℕ)
    (y : (Unit × (Fin (n+1) → ι)) → Option (S ⊕ T))
    (p : Unit × (Fin n → ι)) (i : ι) (v : T)
    (hv : y (p.1, Fin.snoc p.2 i) = some (Sum.inr v))
    (ho : ∀ q, q ≠ (p.1, Fin.snoc p.2 i) → (y q).any Sum.isRight ≠ true) :
    generationFamilyChild erase d n y =
      (Step.map (Sum.elim id erase) (fun j => y (p.1, Fin.snoc p.2 j)), i) := by
  have hq := distinguishedIndex_eq ((), fun _ : Fin (n+1) => d) y
    (p.1, Fin.snoc p.2 i) v hv ho
  simp only [generationFamilyChild, hq, Fin.init_snoc, Fin.snoc_last]

/-- The generation observation is the actual family and next slot along a
realized distinguished ray. This is a deterministic identity, independent of law. -/
theorem generationFamilyChild_eq_of_isRay {S T ι : Type*} (erase : T → S)
    (d : ι) (t : List ι → Option (S ⊕ T)) (f : ℕ → ι)
    (hf : Combinatorics.UlamHarris.IsRay (distinguishedNodes t) f)
    (hc : distinguishedNodes t = Set.range (Combinatorics.UlamHarris.lineagePrefix f))
    (n : ℕ) :
    generationFamilyChild erase d n (fun p => t (List.ofFn p.2)) =
      (Step.map (Sum.elim id erase)
        (fun j => t (Combinatorics.UlamHarris.lineagePrefix f n ++ [j])), f n) := by
  have hn := hf (n+1)
  change (t (Combinatorics.UlamHarris.lineagePrefix f (n+1))).any Sum.isRight = true at hn
  obtain ⟨v, hv⟩ : ∃ v, t (Combinatorics.UlamHarris.lineagePrefix f (n+1)) =
      some (Sum.inr v) := by
    cases he : t (Combinatorics.UlamHarris.lineagePrefix f (n+1)) with
    | none => rw [he] at hn; contradiction
    | some a => cases a with
      | inl a => rw [he] at hn; contradiction
      | inr v => exact ⟨v, rfl⟩
  open _root_.BranchProc.Combinatorics.UlamHarris in
  have he (i : ι) : List.ofFn (Fin.snoc (fun j : Fin n => f j) i) =
      lineagePrefix f n ++ [i] := by
    simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append, ← lineagePrefix_eq_ofFn]
  have hsel : t (List.ofFn (Fin.snoc (fun j : Fin n => f j) (f n))) =
      some (Sum.inr v) := by
    simpa only [he, Combinatorics.UlamHarris.lineagePrefix_succ] using hv
  have hrest : ∀ q : Unit × (Fin (n+1) → ι),
      q ≠ ((), Fin.snoc (fun j : Fin n => f j) (f n)) →
        (t (List.ofFn q.2)).any Sum.isRight ≠ true := by
    intro q hq htag
    have hm : List.ofFn q.2 ∈ distinguishedNodes t := htag
    rw [hc] at hm
    obtain ⟨k, hk⟩ := hm
    have hkn : k = n+1 := by simpa using congrArg List.length hk
    subst k
    apply hq
    apply Prod.ext (Subsingleton.elim _ _)
    apply List.ofFn_injective
    exact hk.symm.trans (by rw [he, Combinatorics.UlamHarris.lineagePrefix_succ])
  have hread := generationFamilyChild_eq erase d n (fun p => t (List.ofFn p.2))
    ((), fun j : Fin n => f j) (f n) v hsel hrest
  simpa only [he] using hread

end ProbabilityTheory.BranchingProcess.Spine
