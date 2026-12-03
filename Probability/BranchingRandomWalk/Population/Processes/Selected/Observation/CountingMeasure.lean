/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import Probability.BranchingRandomWalk.Population.Candidates.RootIndexed.RealPosition
public import Combinatorics.BranchingWalk.Population.SelectedOffspring

/-!
# The actual successor population as a selected offspring measure

## Public declarations

- `RootIndexed.selectedPopulationTotalized_countingMeasure_succ_on_cell`:
  when the actual generation-`n` population equals `parents`, its successor
  position counting measure is exactly the existing first-N batch observation
  with updates `parentPosition + increment`. All present children are used.
  Finite real sublevels at each parent suffice; no probability, full-capacity,
  nonempty-offspring or exponential-moment assumption is needed. Parent and
  child labels may resolve ties differently; multiplicities are retained.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed

open MeasureTheory Combinatorics.Branching Combinatorics.UlamHarris
open Combinatorics.Branching.Population Combinatorics.Selection.NSelection
open scoped ENNReal

/-- The actual next population and the full offspring-batch selection have
identical position counting measures on each current-population cell. -/
theorem selectedPopulationTotalized_countingMeasure_succ_on_cell
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (n : ℕ)
    (parents : Finset (RootIndexed.TreeNode Root α)) [LinearOrder (parents × α)]
    (field : StepField Root α ℝ)
    (hparents : selectedPopulationTotalized N roots initial id id n field = parents)
    (hfinite : ∀ p ∈ parents, (field p.1 p.2).IsLeftLocallyFinite) :
    (∑ q ∈ selectedPopulationTotalized N roots initial id id (n + 1) field,
        Measure.dirac (observedPositionAtGeneration initial id id (n + 1) field q)) =
      selectedOffspringCountingMeasure N
        (fun (p : parents) x => some (position initial id field p.1.1 p.1.2 + x))
        (fun p : parents => field p.1.1 p.1.2) := by
  let batch : parents → Step α ℝ := fun p => field p.1.1 p.1.2
  let update : parents → ℝ → Option ℝ := fun p x => some (position initial id field p.1.1 p.1.2 + x)
  let value : parents × α → ℝ := fun q => ((batch q.1 q.2).bind (update q.1)).getD 0
  let candidates : Set (parents × α) := {q | (batch q.1 q.2).bind (update q.1) ≠ none}
  let child : parents × α → RootIndexed.TreeNode Root α :=
    fun q => Combinatorics.UlamHarris.RootIndexed.childAddress q.1.1 q.2
  have hdepth (p : RootIndexed.TreeNode Root α) (hp : p ∈ parents) : p.2.length = n :=
    selectedPopulationTotalized_depth N roots initial id id n field p (by rwa [hparents])
  have hcand (q : parents × α) : q ∈ candidates ↔ survive (batch q.1) q.2 := by
    cases h : batch q.1 q.2 <;> simp [candidates, update, h, survive]
  have hupdatefinite p a : stepPointMeasure ((batch p).filterMap (update p)) (Set.Iic a) < ∞ := by
    simp only [update, Step.filterMap_some]
    change stepPointMeasure ((batch p).map
      (fun x => position initial id field p.1.1 p.1.2 + x)) (Set.Iic a) < ∞
    have hu : Measurable (fun x : ℝ => position initial id field p.1.1 p.1.2 + x) :=
      measurable_const.add measurable_id
    rw [stepPointMeasure_map _ hu, Measure.map_apply hu measurableSet_Iic]
    have heq : (fun x => position initial id field p.1.1 p.1.2 + x) ⁻¹' Set.Iic a =
        Set.Iic (a - position initial id field p.1.1 p.1.2) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact (Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top _).mp (hfinite p.1 p.2) _
  have hbatchgood : IsLowerFiniteBy value candidates :=
    selectedOffspring_isLowerFiniteBy update batch hupdatefinite
  have hbatchspec := selectFirstNFromSetTotalized_spec N
    (fun b (q : parents × α) => ((b q.1 q.2).bind (update q.1)).getD 0)
    (fun b => {q : parents × α | (b q.1 q.2).bind (update q.1) ≠ none}) batch hbatchgood
  have hactualgood := childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite
    n parents field initial hfinite
  have hactualspec := selectedPopulationTotalized_succ_spec
    N roots initial id id n field (by simpa only [hparents] using hactualgood)
  have hposition (q : parents × α) (hq : q ∈ candidates) :
      observedPositionAtGeneration initial id id (n + 1) field (child q) = value q := by
    have hsome : ∃ x, batch q.1 q.2 = some x := (hcand q).mp hq
    obtain ⟨x, hx⟩ := hsome
    have hd : (child q).2.length = n + 1 := by
      simp [child, Combinatorics.UlamHarris.RootIndexed.childAddress, hdepth q.1.1 q.1.2]
    simp only [observedPositionAtGeneration, positionAtGeneration, hd, ↓reduceIte, id_eq]
    rw [show (child q).1 = q.1.1.1 from rfl,
      show (child q).2 = q.1.1.2 ++ [q.2] from rfl, position_append_singleton]
    simp [value, update, batch, hx, value', Step.map]
  have hbij : Set.BijOn child candidates (childrenAtGeneration n parents field) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      apply childAddress_mem_childrenAtGeneration n parents field q.1.1 q.1.2
        (hdepth q.1.1 q.1.2) q.2
      exact (hcand q).mp hq
    · intro q _ r _ heq
      have heq' : (q.1.1, q.2) = (r.1.1, r.2) :=
        Combinatorics.UlamHarris.RootIndexed.childAddress_joint_injective
          (show Combinatorics.UlamHarris.RootIndexed.childAddress q.1.1 q.2 =
            Combinatorics.UlamHarris.RootIndexed.childAddress r.1.1 r.2 from heq)
      apply Prod.ext
      · exact Subtype.ext (congrArg (fun z : RootIndexed.TreeNode Root α × α => z.1) heq')
      · exact congrArg (fun z : RootIndexed.TreeNode Root α × α => z.2) heq'
    · intro q hq
      obtain ⟨p, hp, _, i, hi, rfl⟩ := (mem_childrenAtGeneration_iff n parents field q).mp hq
      refine ⟨(⟨p, hp⟩, i), ?_, rfl⟩
      exact (hcand _).mpr hi
  simp only [hparents] at hactualspec
  have h := hbatchspec.countingMeasure_eq_of_bijOn hactualspec child hbij hposition
  exact h.symm

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
