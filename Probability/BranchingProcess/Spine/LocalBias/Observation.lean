/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingProcess.Spine.LocalBias.Ray
public import Probability.BranchingProcess.Spine.Tree.Observation.History
public import Probability.BranchingProcess.Spine.Tree.Observation.Path

/-!
# Actual spine observations under an arbitrary local bias

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `ae_treeKernel_spineRay` identifies the measurable ray observation with the
  unique realized distinguished lineage under an admissible local bias.
* `ae_treeKernel_spinePrefix` identifies `spinePrefix t n = z` with the
  distinguished-role event at `List.ofFn z`, simultaneously for all `n,z`.

These generalize Shi, *Branching Random Walks* (2015), Theorem 4.4,
(4.9)–(4.10), DOI 10.1007/978-3-319-25372-5. No harmonic function or
finite offspring mean is required. The existing unique-ray proof is reused.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open MeasureTheory Combinatorics.UlamHarris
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

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
