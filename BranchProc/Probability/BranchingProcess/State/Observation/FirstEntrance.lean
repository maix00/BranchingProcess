/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.State.Observation.Line
public import BranchProc.Probability.Process.Tree.Line.FirstEntrance

namespace BranchProc

/-!
# First entrance into a set of inherited states

## Public declarations

In `ProbabilityTheory.BranchingProcess.State`:

* `firstEntranceLine A x` is the line of first present states in `A` on each
  ancestral path, read from the existing generation process.
* `mem_firstEntranceLine_state` recovers a present state in `A` at every
  member of the line.
* `isOptionalLine_firstEntranceLine` proves optionality for measurable `A`
  and countable addresses, using strict ancestors' reproduction information.

No probability law or coverage assumption is used: branches may never enter
`A`. This specializes the existing first-entry construction to inherited
states; it does not introduce another notion of optional line.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.State
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris

variable {Root α S : Type*}

/-- First present state in `A` along each ancestral path. -/
def firstEntranceLine (A : Set S)
    (x : Π n : ℕ, (Root × (Fin n → α)) → Option S) :
    Set (RootIndexed.TreeNode Root α) :=
  RootIndexed.Line.firstEntrance {u | ∃ s ∈ A, stateAt u x = some s}

/-- Membership implies a present inherited state in the target set. -/
theorem mem_firstEntranceLine_state {A : Set S}
    {x : Π n : ℕ, (Root × (Fin n → α)) → Option S}
    {u : RootIndexed.TreeNode Root α} (hu : u ∈ firstEntranceLine A x) :
    ∃ s ∈ A, stateAt u x = some s :=
  (RootIndexed.Line.mem_firstEntrance_iff u |>.mp hu).1

/-- Birth-state first entrance is optional, without inspecting reproduction
at the entering node or requiring all infinite paths to enter. -/
theorem isOptionalLine_firstEntranceLine [MeasurableSpace S]
    [Countable (RootIndexed.TreeNode Root α)] (A : Set S) (hA : MeasurableSet A) :
    Tree.IsOptionalLine
      (Tree.linePast
        (MeasurableSpace.comap (rootStates (Root := Root) (α := α) (S := S)) inferInstance)
        (fun u => MeasurableSpace.comap (offspringStates (S := S) u) inferInstance))
      (firstEntranceLine A) := by
  apply Tree.isOptionalLine_firstEntrance _ _ rootStates_measurable.comap_le
    (fun u => (offspringStates_measurable u).comap_le)
  intro u
  have hm : MeasurableSet (some '' A : Set (Option S)) :=
    measurableSet_option_some_image hA
  convert hm.preimage (stateAt_measurable_ancestralPast (Root := Root) (α := α) u) using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨s, hs, heq⟩
    exact ⟨s, hs, heq.symm⟩
  · rintro ⟨s, hs, heq⟩
    exact ⟨s, hs, heq.symm⟩

end ProbabilityTheory.BranchingProcess.State
