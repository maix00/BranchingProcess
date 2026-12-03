/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Ray
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path
public import BranchProc.Probability.Process.Tree.Line.Basic

namespace BranchProc

/-!
# Observing entrance of the distinguished ray into a line

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `spineHit` is entrance of the distinguished ray into a cut on the erased tree.
* `measurableSet_spineHit` needs only measurable node membership.
* `tsum_spineHit_indicator` identifies the sum of distinguished cut-node
  indicators with the entrance-event indicator, whenever the cut is an
  antichain and the distinguished nodes form a single ray.

The counting identity has no probability-law, moment or observation premise.
It is shared by generation-observable and arbitrary-optional-line compensation;
see Biggins–Kyprianou, *Measure change in multitype branching* (2004),
Lemma 14.1, pp. 577–578, DOI 10.1239/aap/1086957585.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris Combinatorics.Branching
open scoped _root_.ENNReal
variable {S ι : Type*} [MeasurableSpace S]

/-- Entrance of the realized distinguished ray into the line on its untyped tree. -/
def spineHit {bias : LocalBias S ι}
    (L : (List ι → Option S) → Set (Unit × List ι)) :
    Set (List ι → Option (S ⊕ bias.domain)) :=
  {t | ∃ u, ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
    (t u).any Sum.isRight = true}

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The actual distinguished-line entrance event is measurable. -/
theorem measurableSet_spineHit {bias : LocalBias S ι}
    {L : (List ι → Option S) → Set (Unit × List ι)} (hL : ∀ u : List ι, MeasurableSet {t | ((), u) ∈ L t}) :
    MeasurableSet (spineHit (bias := bias) L) := by
  have he : Measurable (fun t : List ι → Option (S ⊕ bias.domain) =>
      fun v => (t v).map (Sum.elim id Subtype.val)) := by
    have hm := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : bias.domain → S)))
    fun_prop
  have ht : Measurable (fun o : Option (S ⊕ bias.domain) =>
      o.any Sum.isRight) := measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hm := MeasurableSet.iUnion fun u =>
    ((hL u).preimage he).inter
      ((measurableSet_singleton true).preimage (ht.comp (measurable_pi_apply u)))
  convert hm using 1
  ext t
  simp only [spineHit, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]

omit [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem tsum_spineHit_indicator {bias : LocalBias S ι}
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : ∀ t, RootIndexed.IsLine (L t))
    (t : List ι → Option (S ⊕ bias.domain))
    (hf : ∃ f, distinguishedNodes t = Set.range (lineagePrefix f)) :
    (∑' u : List ι, if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (t u).any Sum.isRight = true then (1 : ℝ≥0∞) else 0) =
      (spineHit L).indicator (fun _ => 1) t := by
  obtain ⟨f, hf⟩ := hf
  by_cases ht : t ∈ spineHit L
  · obtain ⟨u, hu, htagu⟩ := ht
    rw [Set.indicator_of_mem (show t ∈ spineHit L from ⟨u, hu, htagu⟩)]
    rw [tsum_eq_single u]
    · exact ite_eq_left ⟨hu, htagu⟩
    · intro v hv
      apply ite_eq_right
      rintro ⟨hvmem, htagv⟩
      have huc : u ∈ distinguishedNodes t := htagu
      have hvc : v ∈ distinguishedNodes t := htagv
      rw [hf] at huc hvc
      obtain ⟨n, rfl⟩ := huc
      obtain ⟨m, rfl⟩ := hvc
      apply hv
      rcases le_total m n with hmn | hnm
      · exact congrArg Prod.snd ((hL _).eq hvmem hu ⟨rfl, lineagePrefix_prefix f hmn⟩)
      · exact (congrArg Prod.snd ((hL _).eq hu hvmem ⟨rfl, lineagePrefix_prefix f hnm⟩)).symm
  · rw [Set.indicator_of_notMem ht]
    have hz (u : List ι) : (if ((), u) ∈ L (fun v =>
        (t v).map (Sum.elim id Subtype.val)) ∧ (t u).any Sum.isRight = true
        then (1 : ℝ≥0∞) else 0) = 0 := ite_eq_right (fun hu => ht ⟨u, hu⟩)
    simp only [hz, tsum_zero]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
