/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Ray
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.History
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path

namespace BranchProc

/-!
# Actual spine observations under an arbitrary local bias

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `ae_treeKernel_spineRay` identifies the measurable ray observation with the
  unique realized distinguished lineage under an admissible local bias.
* `ae_pathKernel_unique_distinguished` transfers the same almost-sure uniqueness
  to every generation of the native `State.pathKernel` realization.
* `ae_treeKernel_spinePrefix` identifies `spinePrefix t n = z` with the
  distinguished-role event at `List.ofFn z`, simultaneously for all `n,z`.

These generalize Shi, *Branching Random Walks* (2015), Theorem 4.4,
(4.9)–(4.10), DOI 10.1007/978-3-319-25372-5. No harmonic function or
finite offspring mean is required. The existing unique-ray proof is reused.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
/-- The canonical tree's measurable address observation is its actual distinguished ray. -/
theorem ae_treeKernel_spineRay {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : ProbabilityTheory.Kernel S (Combinatorics.Branching.Step ι S))
    [ProbabilityTheory.IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (defaultChild : ι) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      IsRay (distinguishedNodes t) (spineRay defaultChild t) ∧
        distinguishedNodes t = Set.range (lineagePrefix (spineRay defaultChild t)) := by
  filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
  obtain ⟨f, ⟨hf, hc⟩, _⟩ := ht
  rw [spineRay_eq_of_isRay defaultChild t f hf hc]
  exact ⟨hf, hc⟩

/-- The measurable prefix observation and distinguished-node event describe the same spine. -/
theorem ae_treeKernel_spinePrefix {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : ProbabilityTheory.Kernel S (Combinatorics.Branching.Step ι S))
    [ProbabilityTheory.IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (defaultChild : ι) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n (z : Fin n → ι),
      spinePrefix defaultChild t n = z ↔ (t (List.ofFn z)).any Sum.isRight = true := by
  filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
  obtain ⟨f, ⟨hf, hc⟩, _⟩ := ht
  intro n z
  have hpref := spinePrefix_eq_of_isRay defaultChild t f hf hc n
  have hp : (t (List.ofFn (spinePrefix defaultChild t n))).any Sum.isRight = true := by
    rw [hpref]
    exact hf n
  constructor
  · intro hz
    exact hz ▸ hp
  · intro hz
    obtain ⟨p, hpt, hu⟩ := existsUnique_distinguished_generation t f hf hc n
    exact congrArg Prod.snd ((hu ((), spinePrefix defaultChild t n) hp).trans (hu ((), z) hz).symm)

/-- Every native generation contains exactly the one realized distinguished state. -/
theorem ae_pathKernel_unique_distinguished {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ x ∂State.pathKernel (reproductionKernel Q B) (some (Sum.inr s)),
      ∀ n, ∃! p : Unit × (Fin n → ι), (x n p).any Sum.isRight = true := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have hG : MeasurableSet {x : Π n : ℕ,
      (Unit × (Fin n → ι)) → Option (S ⊕ B.domain) |
      ∀ n, ∃! p, (x n p).any Sum.isRight = true} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_unique_distinguished.preimage (measurable_pi_apply n)
  rw [← State.treeKernel_generations (reproductionKernel Q B) (some (Sum.inr s))]
  apply (ae_map_iff
    (show Measurable (fun t : List ι → Option (S ⊕ B.domain) =>
      fun n (p : Unit × (Fin n → ι)) => t (List.ofFn p.2)) from by fun_prop).aemeasurable hG).mpr
  filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
  obtain ⟨f, ⟨hf, hcarrier⟩, _⟩ := ht
  exact fun n => existsUnique_distinguished_generation t f hf hcarrier n


end ProbabilityTheory.BranchingProcess.Spine.LocalBias
