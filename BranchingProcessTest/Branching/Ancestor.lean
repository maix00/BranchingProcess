module

import BranchProc.Combinatorics.BranchingWalk.Basic.Sibling.ParentSibling

open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris

private def fullWalk : RootIndexed.BranchingWalk Bool ℕ Unit Unit :=
  .ofStepField (fun _ => ()) (fun _ _ _ => some ())

private def emptyWalk : RootIndexed.BranchingWalk Bool ℕ Unit Unit :=
  .ofStepField (fun _ => ()) (fun _ _ _ => none)

-- Distinct generations: reversing the arguments must change the relation.
example : IsAncestor fullWalk (false, [1]) (false, [1, 2]) :=
  isParent_isAncestor fullWalk ⟨2, rfl, by simp [fullWalk, survive]⟩

example : ¬ IsAncestor fullWalk (false, [1, 2]) (false, [1]) := by
  intro h
  have hp := (h.structural fullWalk).2.length_le
  simp at hp

example : IsDescendant fullWalk (false, [1]) (false, [1, 2]) :=
  isParent_isDescendant fullWalk ⟨2, rfl, by simp [fullWalk, survive]⟩

example : (false, [1]) ∈ ancestorsAt fullWalk (false, [1, 2]) 1 := by
  exact ⟨isParent_isAncestor fullWalk ⟨2, rfl, by simp [fullWalk, survive]⟩, by rfl⟩

example : ¬ IsAncestor fullWalk (false, [1]) (true, [1, 2]) := by
  intro h
  have hr := (h.structural fullWalk).1
  contradiction

-- Structural ancestry alone does not imply that the edge exists.
example : RootIndexed.IsAncestor (false, ([] : List ℕ)) (false, [1]) :=
  ⟨rfl, ⟨[1], rfl⟩⟩

example : ¬ IsAncestor emptyWalk (false, []) (false, [1]) := by
  change ¬ IsDescendant emptyWalk (false, []) (false, [] ++ [1])
  rw [isDescendant_child_iff]
  simp [emptyWalk, survive]

-- Suffix ancestry can hold beyond a missing root edge: global survival is separate.
private def detachedWalk : RootIndexed.BranchingWalk Bool ℕ Unit Unit :=
  .ofStepField (fun _ => ()) (fun _ u _ => if u = [] then none else some ())

example : IsAncestor detachedWalk (false, [7]) (false, [7, 9]) := by
  apply isParent_isAncestor
  exact ⟨9, rfl, by simp [detachedWalk, survive]⟩

example : (false, [7, 9]) ∉ survivingParticles detachedWalk := by
  rw [mem_survivingParticles_iff_surviveAlong]
  simp [surviveAlong, detachedWalk, survive]

example (β : RootIndexed.BranchingWalk Bool ℕ Unit Unit)
    (hq : (false, [1, 2]) ∈ survivingParticles β) :
    IsAncestor β (false, [1]) (false, [1, 2]) :=
  isAncestor_of_structural_of_mem_survivingParticles β ⟨rfl, ⟨[2], rfl⟩⟩ hq

#print axioms BranchProc.Combinatorics.Branching.IsAncestor.structural
#print axioms BranchProc.Combinatorics.Branching.isAncestor_iff_structural_and_surviveAlong
#print axioms BranchProc.Combinatorics.Branching.isAncestor_of_structural_of_mem_survivingParticles
#print axioms BranchProc.Combinatorics.Branching.isAncestor_iff_structural_of_mem_survivingParticles
#print axioms BranchProc.Combinatorics.Branching.isParent_isAncestor
