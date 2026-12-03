/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StateChain.Generation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Path
public import BranchProc.Probability.Process.Markov.Trajectory
public import BranchProc.Probability.Kernel.IonescuTulcea.Map

namespace BranchProc

/-!
# The complete state-path law of an arbitrary locally biased spine

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `treeKernel_statePath` proves that the existing tree's observed spine state
  path has exactly the native `Kernel.traj(historyKernel(stateKernel))` law,
  starting from the given eligible state.
* `statePath_isMarkovChain` derives its Markov property under the coordinate
  filtration from this law identity, with transition `stateKernel`.

The state and child-index spaces have only the assumptions used to construct
the tree; no harmonic function, finite offspring mean, moment condition or
standard Borel hypothesis is added. The proof projects the one-generation
reproduction law and uses the existing generic trajectory-map theorem.
It generalizes Shi, *Branching Random Walks* (2015), Theorem 4.4(ii), (4.10),
p. 35, DOI 10.1007/978-3-319-25372-5, and the spine-increment law following
(5) in the supplied Fudan *Branching random walk* notes (Fall 2023), p. 21.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- Reading the realized spine gives the complete selected-state Markov path law. -/
theorem treeKernel_statePath (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (d s : B.domain) :
    letI := stateKernel_isMarkovKernel Q B hB
    (treeKernel Q B hB (some (Sum.inr s))).map (statePath d) =
      Kernel.traj (X := fun _ => B.domain)
        (Kernel.historyKernel (stateKernel Q B hB.measurableSet_domain)) 0 (fun _ => s) := by
  let := stateKernel_isMarkovKernel Q B hB
  let := reproductionKernel_isMarkovKernel Q B hB
  let E := S ⊕ B.domain
  let P := State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))
  have hgood := ae_pathKernel_unique_distinguished Q B hB s
  have hstep : ∀ n, ∀ᵐ history ∂P.map (frestrictLe n),
      (State.generationHistoryKernel (reproductionKernel Q B) n history).map
        (distinguishedState d) =
      Kernel.historyKernel (stateKernel Q B hB.measurableSet_domain) n
        (fun k => distinguishedState d (history k)) := by
    intro n
    have hG : MeasurableSet {history : Π k : Iic n,
        (Unit × (Fin k.1 → ι)) → Option E |
        ∃! p, (history ⟨n, by simp⟩ p).any Sum.isRight = true} :=
      measurableSet_unique_distinguished.preimage (measurable_pi_apply _)
    have hg : ∀ᵐ history ∂P.map (frestrictLe n),
        ∃! p, (history ⟨n, by simp⟩ p).any Sum.isRight = true :=
      (ae_map_iff (measurable_frestrictLe n).aemeasurable hG).mpr
        (hgood.mono fun x hx => hx n)
    filter_upwards [hg] with history ht
    obtain ⟨p, hp, hu⟩ := ht
    obtain ⟨v, hv⟩ : ∃ v, history ⟨n, by simp⟩ p = some (Sum.inr v) := by
      cases he : history ⟨n, by simp⟩ p with
      | none => simp [he] at hp
      | some a => cases a with
        | inl a => simp [he] at hp
        | inr v => exact ⟨v, rfl⟩
    have ho : ∀ q, q ≠ p → (history ⟨n, by simp⟩ q).any Sum.isRight ≠ true :=
      fun q hqp hq => hqp (hu q hq)
    have hread := distinguishedState_eq d (history ⟨n, by simp⟩) p v hv ho
    change (State.generationKernel (reproductionKernel Q B) n
      (history ⟨n, by simp⟩)).map (distinguishedState d) =
        stateKernel Q B hB.measurableSet_domain (distinguishedState d (history ⟨n, by simp⟩))
    rw [hread]
    exact generationKernel_distinguished_state Q B hB d n _ p v hv ho
  have hpath := Kernel.map_eq_trajMeasure
    (X := fun n => (Unit × (Fin n → ι)) → Option E)
    (Y := fun _ => B.domain) id monotone_id
    (State.generationHistoryKernel (Root := Unit) (reproductionKernel Q B))
    (Kernel.historyKernel (stateKernel Q B hB.measurableSet_domain)) P
    (fun _ => distinguishedState d) (fun _ => measurable_distinguishedState d)
    hstep (fun n => State.pathKernel_oneStep _ _ n)
  have hroot : distinguishedState d
      (fun _ : Unit × (Fin 0 → ι) => (some (Sum.inr s) : Option E)) = s := by
    apply distinguishedState_eq d _ ((), fun i : Fin 0 => i.elim0) s rfl
    intro j hj
    exact False.elim (hj (Subsingleton.elim _ _))
  change P.map (fun x n => distinguishedState d (x n)) =
    Kernel.trajMeasure ((P.map (fun x => x 0)).map (distinguishedState d))
      (Kernel.historyKernel (stateKernel Q B hB.measurableSet_domain)) at hpath
  have hinit := State.pathKernel_initial (reproductionKernel Q B) (some (Sum.inr s))
  rw [hinit, Measure.map_dirac' (measurable_distinguishedState d),
    hroot] at hpath
  have htree := State.treeKernel_generations (reproductionKernel Q B) (some (Sum.inr s))
  have hobs := congrArg (Measure.map (fun x n => distinguishedState d (x n))) htree
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hobs
  change (treeKernel Q B hB (some (Sum.inr s))).map (statePath d) = _ at hobs
  rw [hobs, hpath, Kernel.trajMeasure, Measure.map_dirac' (by fun_prop),
    Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-- The identified path law satisfies the native Markov property. -/
theorem statePath_isMarkovChain (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (d s : B.domain) :
    letI := stateKernel_isMarkovKernel Q B hB
    IsMarkovChain (fun n (x : ℕ → B.domain) => x n)
      Filtration.piLE ((treeKernel Q B hB (some (Sum.inr s))).map (statePath d))
      (stateKernel Q B hB.measurableSet_domain) := by
  let := stateKernel_isMarkovKernel Q B hB
  simpa only [← treeKernel_statePath Q B hB d s] using
    isMarkovChain_traj_historyKernel (stateKernel Q B hB.measurableSet_domain) s

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
