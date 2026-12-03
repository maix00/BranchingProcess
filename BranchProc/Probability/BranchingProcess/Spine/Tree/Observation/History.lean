/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.State.Observation.History

namespace BranchProc

/-!
# Finite history after erasing a distinguished role

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `untypedHistory erase n t` reads the finite history of the same tree after
  mapping ordinary states identically and distinguished states by `erase`.
* `measurable_untypedHistory` proves its measurability for measurable `erase`,
  with arbitrary state spaces and child indices, without a probability law.

This is the finite-tree observation in Zhan Shi, *Branching Random Walks*
(2015), Theorem 4.4(i), (4.9), DOI 10.1007/978-3-319-25372-5.
It reuses `State.treeHistory`; harmonic weights and eligible-state subtypes
are not part of this deterministic observation.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

/-- Read the ordinary finite history after a given erasure of distinguished states. -/
def untypedHistory {S T ι : Type*} (erase : T → S) (n : ℕ)
    (t : List ι → Option (S ⊕ T))
    (k : Finset.Iic n) (p : Unit × (Fin k.1 → ι)) : Option S :=
  State.treeHistory n (fun u => (t u).map (Sum.elim id erase)) k p

@[fun_prop]
theorem measurable_untypedHistory {S T ι : Type*}
    [MeasurableSpace S] [MeasurableSpace T] {erase : T → S} (he : Measurable erase)
    (n : ℕ) : Measurable (untypedHistory (ι := ι) erase n) := by
  have hm : Measurable (fun o : Option (S ⊕ T) => o.map (Sum.elim id erase)) :=
    measurable_option_map (measurable_id.sumElim he)
  unfold untypedHistory
  fun_prop

end ProbabilityTheory.BranchingProcess.Spine
