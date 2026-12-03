/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StateChain.Basic
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Generation

namespace BranchProc

/-!
# One-generation projection to the distinguished state

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_distinguished_state`
  identifies the pushforward of a whole generation transition by
  `distinguishedState d` with `stateKernel(s)`, for any population with exactly
  one distinguished parent in state `s`. The population need not be sampled
  from the tree law. Only the existing admissible local bias is used.

This is the one-step observation behind Shi, *Branching Random Walks* (2015),
Theorem 4.4(ii), (4.10), DOI 10.1007/978-3-319-25372-5.
Ordinary parents have no distinguished children; the existing native
one-parent marginal then identifies the observed transition.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- A generation with one distinguished parent projects to its selected-state transition. -/
theorem generationKernel_distinguished_state (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (d : B.domain) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ B.domain))
    (p : Unit × (Fin n → ι)) (s : B.domain)
    (hp : x p = some (Sum.inr s))
    (ho : ∀ q, q ≠ p → (x q).any Sum.isRight ≠ true) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (State.generationKernel (reproductionKernel Q B) n x).map (distinguishedState d) =
      stateKernel Q B hB.measurableSet_domain s := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let E := S ⊕ B.domain
  let brood (y : (Unit × (Fin (n + 1) → ι)) → Option E) (j : ι) :=
    y (p.1, Fin.snoc p.2 j)
  have hb : Measurable brood := by fun_prop
  have hm : (State.generationKernel (reproductionKernel Q B) n x).map brood =
      reproductionKernel Q B (Sum.inr s) := by
    rw [State.generationKernel_childFamily, hp, Kernel.optionElim_some]
  have heq : distinguishedState d =ᵐ[State.generationKernel (reproductionKernel Q B) n x]
      fun y => distinguishedState d (brood y) := by
    filter_upwards [ae_generationKernel_distinguishedChild Q B hB n x p s hp ho] with y hy
    obtain ⟨j, v, hv, hrest⟩ := hy
    rw [distinguishedState_eq d y (p.1, Fin.snoc p.2 j) v hv hrest]
    symm
    apply distinguishedState_eq d (brood y) j v hv
    intro k hkj
    exact hrest (p.1, Fin.snoc p.2 k) (by
      intro he
      exact hkj (by simpa using congrArg (fun q => q.2 (Fin.last n)) he))
  rw [Measure.map_congr heq]
  change (State.generationKernel (reproductionKernel Q B) n x).map
    (distinguishedState d ∘ brood) = _
  rw [← Measure.map_map (measurable_distinguishedState d) hb,
    hm, reproductionKernel_distinguished_state Q B hB.measurableSet_domain
      hB.measurable_density d s (hB.supported s.1 s.2)]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
