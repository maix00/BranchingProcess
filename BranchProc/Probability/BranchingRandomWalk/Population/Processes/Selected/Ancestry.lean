/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
import BranchProc.Combinatorics.BranchingWalk.Population.Genealogy

/-!
# Ancestors of actual selected particles

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_prefix_mem`:
  every depth-k prefix of a particle selected at generation n belongs to
  the actual selected population at generation k, for k≤n.

This is the ancestral identification used in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 4.7, pp.16–17. It is derived from the existing deterministic
`Population.prefix_mem_of_mem`, not a second genealogy proof. No valid-domain,
nonempty, offspring-ordering, measurability or probability premise is needed.
-/
public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.Combinatorics.Branching

/-- Selected ancestral prefixes stay selected; in particular a terminal
lineage supplies candidate trial roots at each of its earlier generations. -/
theorem selectedPopulationTotalized_prefix_mem
    {Root α Mark Position Value : Type*}
    [DecidableEq (Combinatorics.UlamHarris.RootIndexed.TreeNode Root α)] [LinearOrder (Combinatorics.UlamHarris.RootIndexed.TreeNode Root α)]
    [LinearOrder Value] [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (ω : StepField Root α Mark) {n : ℕ} {p : Combinatorics.UlamHarris.RootIndexed.TreeNode Root α}
    (hp : p ∈ selectedPopulationTotalized N roots initial d φ n ω)
    (k : ℕ) (hk : k ≤ n) :
    (p.1,p.2.take k) ∈ selectedPopulationTotalized N roots initial d φ k ω := by
  let P : Population ω := {
    particles := fun j => ↑(selectedPopulationTotalized N roots initial d φ j ω)
    depth := fun j q hq => selectedPopulationTotalized_depth N roots initial d φ j ω q hq
    successor := fun j q hq => by
      have hc := selectedPopulationTotalized_succ_subset N roots initial d φ j ω hq
      obtain ⟨r,hr,_,i,hi,rfl⟩ :=
        (Population.mem_childrenAtGeneration_iff j
          (selectedPopulationTotalized N roots initial d φ j ω) ω q).mp hc
      exact Population.mem_offspringAddressSet.mpr ⟨r,hr,i,hi,rfl⟩ }
  exact P.prefix_mem_of_mem hp k hk

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
