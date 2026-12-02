/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Probability.BranchingProcess.Spine.Observation
public import Combinatorics.BranchingWalk.Step.DistinguishedChild

/-!
# Offspring family and distinguished-index observations

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `familyChild` erases roles and reads the unique distinguished child index.
* `measurable_familyChild` proves its measurability on countably indexed families.
* `familyChild_distinguishChild` recovers `(ξ,i)` from the deterministic
  eligible-child distinction. No probability or normalization is used.

This is the family/index observation in Russell Lyons, *A Simple Path to
Biggins' Martingale Convergence for Branching Random Walk* (1997), proof of
(iv) ⇒ (iii), p. 5, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. It is independent of the tree law.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine
open MeasureTheory Combinatorics.Branching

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

end ProbabilityTheory.BranchingProcess.Spine
