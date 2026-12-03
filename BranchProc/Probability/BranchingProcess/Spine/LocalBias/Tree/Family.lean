/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Offspring
public import BranchProc.Probability.BranchingProcess.State.Generation

namespace BranchProc

/-!
# Recovering the family and chosen index from distinguished reproduction

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `reproductionKernel_familyChild` identifies this observation of actual
  distinguished reproduction with `familyChildKernel Q B s`.
* `generationKernel_familyChild` gives the same law for the offspring of a
  specified distinguished parent in a whole generation; other parents need
  not have unique or ordinary roles.

This makes the family/index information in Russell Lyons, *A Simple Path to
Biggins' Martingale Convergence for Branching Random Walk* (1997), proof of
(iv) ⇒ (iii), p. 5 of the corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf, an observation of the existing
biased tree, rather than an additional stochastic law. The local identification
needs support and measurable bias data, but not unit expected mass.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching

namespace LocalBias
open _root_.ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- Recover the actual joint law without a normalization assumption. -/
theorem reproductionKernel_familyChild (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    (B : LocalBias S ι) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (d : ι) (s : B.domain)
    (hs : ∀ᵐ ξ ∂Q s, ∀ i, B.density s ξ i ≠ 0 →
      ∃ t, ξ i = some t ∧ t ∈ B.domain) :
    (reproductionKernel Q B (Sum.inr s)).map (familyChild Subtype.val d) =
      familyChildKernel Q B s := by
  rw [reproductionKernel_distinguished Q B hD s]
  have hm := Measure.map_map (μ := familyChildKernel Q B s)
    (measurable_familyChild (S := S) (T := B.domain) measurable_subtype_coe d)
    (Step.distinguishChild_measurable hD)
  change ((familyChildKernel Q B s).map
    (fun p => Step.distinguishChild B.domain.Mem p.1 p.2)).map
      (familyChild Subtype.val d) = _
  refine hm.trans ?_
  calc
    _ = (familyChildKernel Q B s).map id := by
      apply Measure.map_congr
      filter_upwards [ae_familyChildKernel_eligible Q B hD hr s hs] with p hp
      obtain ⟨t, ht, hP⟩ := hp
      exact familyChild_distinguishChild B.domain.Mem d p.1 p.2 ht hP
    _ = _ := Measure.map_id

/-- The family/index law at a specified distinguished parent is unaffected by
other parents in the generation. No uniqueness premise on that population is needed. -/
theorem generationKernel_familyChild (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (d : ι) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ B.domain))
    (p : Unit × (Fin n → ι)) (s : B.domain)
    (hp : x p = some (Sum.inr s)) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (State.generationKernel (reproductionKernel Q B) n x).map
      (fun y => familyChild Subtype.val d (fun i => y (p.1, Fin.snoc p.2 i))) =
        familyChildKernel Q B s := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have hm := Measure.map_map
    (μ := State.generationKernel (reproductionKernel Q B) n x)
    (measurable_familyChild (S := S) (T := B.domain) measurable_subtype_coe d)
    (show Measurable (fun y : (Unit × (Fin (n+1) → ι)) → Option (S ⊕ B.domain) =>
      fun i => y (p.1, Fin.snoc p.2 i)) from by fun_prop)
  refine hm.symm.trans ?_
  rw [State.generationKernel_childFamily, hp, Kernel.optionElim_some]
  exact reproductionKernel_familyChild Q B hB.measurableSet_domain
    hB.measurable_density d s (hB.supported s s.2)

end LocalBias
end ProbabilityTheory.BranchingProcess.Spine
