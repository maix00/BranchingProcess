/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.UlamHarris.Tree.Topology.Borel
public import BranchProc.Combinatorics.UlamHarris.Tree.Topology.Metric.Reciprocal

namespace BranchProc

/-!
# The single-root specialization of root-indexed trees

`RootIndexed.Tree Root α` is an indexed family of `UlamHarris.Tree α`. Under
`[LT α]` and `[Unique Root]`, the family is identified with its only
coordinate. The family
definition and its topology, metric, and measurable-space interfaces are in
the corresponding `Tree/` modules; this file records only the specialization.

## Public declarations

- `equivOfUnique` identifies a family indexed by a unique root with its sole
  tree: `RootIndexed.Tree Root α ≃ UlamHarris.Tree α`.
- `equivOfUnique_apply T = T default` and
  `equivOfUnique_symm_apply T = fun _ => T` give the equivalence on each side.
- `treeDist_apply` states that the family distance is the distance of the
  unique coordinates, and `preimage_truncationBall_eq_uniformBall` pulls a
  single-tree truncation ball back to the corresponding uniform ball:
  `treeDist T T' = Tree.treeDist (T default) (T' default)` and
  `equivOfUnique ⁻¹' Tree.truncationBall (equivOfUnique T) n =
  uniformBall T n`.
- `measurableSpace_eq_comap`, `pointwiseTopology_eq_induced`,
  `productTruncationTopology_eq_induced`, `uniformTopology_eq_induced`, and
  `metricTopology_eq_induced` identify the corresponding structures under the
  equivalence. For example,
  `uniformTopology = TopologicalSpace.induced equivOfUnique
  Tree.treeTruncationTopology`, and `borel_uniformTopology_eq_comap` states
  `@borel (RootIndexed.Tree Root α) uniformTopology =
  (@borel (UlamHarris.Tree α) Tree.treeTruncationTopology).comap equivOfUnique`.

Under a unique root, `\(equivOfUnique(T)(default)=T\)` and
`\(equivOfUnique^{-1}(T)(r)=T\)`. The distance and truncation-ball
identities are `\(treeDist\ T\ T' = Tree.treeDist\ (T\ default)\ (T'\ default)\)`
and `\(equivOfUnique ⁻¹' Tree.truncationBall (equivOfUnique T) n =
uniformBall T n\)`.
-/

open _root_.MeasureTheory
open scoped _root_.Topology

set_option linter.style.haveILetI false

@[expose] public section

namespace Combinatorics

namespace UlamHarris

namespace RootIndexed.Tree

variable {Root α : Type*} [LT α]

section Unique

variable [Unique Root]

def equivOfUnique : RootIndexed.Tree Root α ≃ UlamHarris.Tree α :=
  Equiv.funUnique Root (UlamHarris.Tree α)

@[simp]
theorem equivOfUnique_apply (T : RootIndexed.Tree Root α) :
    equivOfUnique (Root := Root) (α := α) T = T default :=
  rfl

@[simp]
theorem equivOfUnique_symm_apply (T : UlamHarris.Tree α) :
    (equivOfUnique (Root := Root) (α := α)).symm T = fun _ => T :=
  rfl

theorem treeDist_apply (T T' : RootIndexed.Tree Root α) :
    treeDist T T' = UlamHarris.Tree.treeDist (T default) (T' default) := by
  haveI : Nonempty Root := ⟨default⟩
  rw [treeDist]
  exact le_antisymm (ciSup_le fun r => by rw [Unique.eq_default r])
    (le_ciSup
      (show BddAbove (Set.range fun r : Root =>
          UlamHarris.Tree.treeDist (T r) (T' r)) from
        ⟨1, by
          rintro _ ⟨r, rfl⟩
          exact UlamHarris.Tree.treeDist_le_one _ _⟩)
      default)

theorem preimage_truncationBall_eq_uniformBall (T : RootIndexed.Tree Root α) (n : ℕ) :
    equivOfUnique (Root := Root) (α := α) ⁻¹'
        Tree.truncationBall (equivOfUnique (Root := Root) (α := α) T) n =
      uniformBall T n := by
  ext S
  rw [Set.mem_preimage, Tree.mem_truncationBall, mem_uniformBall,
    equivOfUnique_apply, equivOfUnique_apply]
  constructor
  · intro h r
    rw [Unique.eq_default r]
    exact h
  · intro h
    exact h default

theorem measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace (RootIndexed.Tree Root α)) =
      (inferInstance : MeasurableSpace (UlamHarris.Tree α)).comap
        (equivOfUnique (Root := Root) (α := α)) := by
  rw [measurableSpace_eq_iSup, iSup_unique]
  rfl

theorem pointwiseTopology_eq_induced :
    (inferInstance : TopologicalSpace (RootIndexed.Tree Root α)) =
      TopologicalSpace.induced (equivOfUnique (Root := Root) (α := α))
        Tree.treePointwiseTopology := by
  rw [pointwiseTopology_eq_iInf, iInf_unique]
  rfl

theorem productTruncationTopology_eq_induced :
    productTruncationTopology (Root := Root) (α := α) =
      TopologicalSpace.induced (equivOfUnique (Root := Root) (α := α))
        Tree.treeTruncationTopology := by
  rw [productTruncationTopology, iInf_unique]
  rfl

theorem uniformTopology_eq_induced :
    uniformTopology (Root := Root) (α := α) =
      TopologicalSpace.induced (equivOfUnique (Root := Root) (α := α))
        Tree.treeTruncationTopology := by
  have hgen : {s : Set (RootIndexed.Tree Root α) | ∃ T n, s = uniformBall T n} =
      Set.preimage (equivOfUnique (Root := Root) (α := α)) ''
        {s : Set (UlamHarris.Tree α) | ∃ T n, s = Tree.truncationBall T n} := by
    ext s
    constructor
    · rintro ⟨T, n, rfl⟩
      exact ⟨Tree.truncationBall (equivOfUnique (Root := Root) (α := α) T) n,
        ⟨equivOfUnique (Root := Root) (α := α) T, n, rfl⟩,
        preimage_truncationBall_eq_uniformBall T n⟩
    · rintro ⟨V, ⟨U, n, rfl⟩, hUV⟩
      refine ⟨(equivOfUnique (Root := Root) (α := α)).symm U, n, ?_⟩
      rw [← hUV]
      simpa using preimage_truncationBall_eq_uniformBall
        (Root := Root) (α := α)
        ((equivOfUnique (Root := Root) (α := α)).symm U) n
  rw [uniformTopology, Tree.treeTruncationTopology, induced_generateFrom_eq, hgen]

theorem metricTopology_eq_induced :
    metricTopology (Root := Root) (α := α) =
      TopologicalSpace.induced (equivOfUnique (Root := Root) (α := α))
        (Tree.treeMetricTopology α) := by
  haveI : Nonempty Root := ⟨default⟩
  rw [metricTopology_eq_uniformTopology, uniformTopology_eq_induced,
    Tree.treeMetricTopology_eq_truncationTopology]

theorem borel_uniformTopology_eq_comap :
    @borel (RootIndexed.Tree Root α) (uniformTopology (Root := Root) (α := α)) =
      (@borel (UlamHarris.Tree α) Tree.treeTruncationTopology).comap
        (equivOfUnique (Root := Root) (α := α)) := by
  rw [uniformTopology_eq_induced, borel_comap]

end Unique

end RootIndexed.Tree

end UlamHarris

end Combinatorics

end
