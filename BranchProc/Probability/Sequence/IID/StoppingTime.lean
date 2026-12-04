/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.Sequence.IID.Blocks.Consecutive
public import BranchProc.Probability.Independence.Iterate
public import BranchProc.Probability.Sequence.Filtration
public import Mathlib.Probability.Process.Stopping
import BranchProc.MeasureTheory.Measure.Partition

namespace BranchProc
/-!
# Fresh IID tails at finite stopping times

## Public declarations

In `BranchProc.ProbabilityTheory`:
* `measurable_natStoppingTime` and `measurable_stoppedShift` prove ordinary
  measurability of a natural-valued stopping time and its shifted sequence.
* `iidSequenceLaw_measure_stoppedShift_inter` proves
  P(A ∩ {shift(T,X)∈B})=P(A)P(B) for A in the native stopped sigma-algebra,
  with T natural-valued and stopping for the strict-prefix filtration.
* `iidSequenceLaw_map_stoppedShift` identifies the complete shifted sequence
  law with the original IID law.
* `indepFun_stoppedMark_stoppedShift` states independence of any measurable
  stopped mark and the complete future tail, not independence of successive
  overlapping whole tails.

* `iIndepFun_stoppedCycleMarks` proves mutual independence of marks obtained
  by repeatedly applying the same finite stopping shift;
  `identDistrib_stoppedCycleMark` identifies each with the original mark.

No deterministic bound on T, state topology, moment or Markov assumption is
needed. Native independent coordinate subfamilies and the native stopped
sigma-algebra supply the result by summing the disjoint finite-time cells.
-/
@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory
open _root_.BranchProc.MeasureTheory
variable {E : Type*} [MeasurableSpace E]

/-- A finite natural stopping time is measurable in the ambient sequence space. -/
theorem measurable_natStoppingTime (T : (ℕ → E) → ℕ)
    (hT : IsStoppingTime (sequencePrefixFiltration (E := E))
      (fun sequence => (T sequence : WithTop ℕ))) : Measurable T := by
  apply measurable_of_Iic
  intro n
  have h := (sequencePrefixFiltration (E := E)).le n _ (hT n)
  simpa only [Set.preimage,Set.mem_Iic,← WithTop.coe_natCast,
    Nat.cast_id,WithTop.coe_le_coe] using h

/-- Measurability of deleting a measurably chosen finite prefix. -/
theorem measurable_stoppedShift (T : (ℕ → E) → ℕ) (hT : Measurable T) :
    Measurable (fun (sequence : ℕ → E) (n : ℕ) => sequence (T sequence+n)) := by
  apply Measurable.of_eval
  intro n
  have heval : Measurable (fun p : (ℕ → E) × ℕ => p.1 (p.2+n)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (k+n)
  exact heval.comp (measurable_id.prodMk hT)

private theorem measure_prefix_inter_tail (ν : Measure E) [IsProbabilityMeasure ν]
    (n : ℕ) (A B : Set (ℕ → E))
    (hA : MeasurableSet[sequencePrefixFiltration (E := E) n] A)
    (hB : MeasurableSet B) :
    iidSequenceLaw ν (A ∩ (fun sequence k => sequence (n+k)) ⁻¹' B) =
      iidSequenceLaw ν A * iidSequenceLaw ν B := by
  rw [sequencePrefixFiltration_eq_comap_blockCoordinates] at hA
  obtain ⟨C,hC,hpre⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have h := (indepFun_blockCoordinates_natAdd ν 0 n).measure_inter_preimage_eq_mul
    C B hC hB
  simp only [Nat.zero_add,hpre] at h
  have htail : iidSequenceLaw ν ((fun sequence k => sequence (n+k)) ⁻¹' B) =
      iidSequenceLaw ν B := by
    rw [← Measure.map_apply (Measurable.of_eval fun k => measurable_pi_apply (n+k)) hB,
      iidSequenceLaw_map_natAdd]
  rw [htail] at h
  exact h

/-- The entire tail after a finite stopping time is fresh relative to every
stopped event. The time need not be deterministically bounded. -/
theorem iidSequenceLaw_measure_stoppedShift_inter
    (ν : Measure E) [IsProbabilityMeasure ν] (T : (ℕ → E) → ℕ)
    (hT : IsStoppingTime (sequencePrefixFiltration (E := E))
      (fun sequence => (T sequence : WithTop ℕ)))
    (A B : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (hB : MeasurableSet B) :
    iidSequenceLaw ν (A ∩ (fun sequence k => sequence (T sequence+k)) ⁻¹' B) =
      iidSequenceLaw ν A * iidSequenceLaw ν B := by
  let cell (n : ℕ) := A ∩ {sequence | T sequence=n}
  let paired (n : ℕ) := cell n ∩ (fun sequence k => sequence (n+k)) ⁻¹' B
  have hcell (n : ℕ) : MeasurableSet[sequencePrefixFiltration (E := E) n] (cell n) := by
    have heq : cell n = (A ∩ {sequence | (T sequence : WithTop ℕ) ≤ n}) ∩
        {sequence | (T sequence : WithTop ℕ) = n} := by
      ext sequence
      change (sequence ∈ A ∧ T sequence=n) ↔
        ((sequence ∈ A ∧ (T sequence : WithTop ℕ) ≤ (n : WithTop ℕ)) ∧
          (T sequence : WithTop ℕ) = (n : WithTop ℕ))
      constructor
      · rintro ⟨ha,hn⟩
        exact ⟨⟨ha,by rw [hn]⟩,by rw [hn]⟩
      · rintro ⟨⟨ha,_⟩,hn⟩
        exact ⟨ha,WithTop.coe_injective hn⟩
    rw [heq]
    exact (hA.2 n).inter (hT.measurableSet_eq n)
  have hcm (n : ℕ) : MeasurableSet (cell n) :=
    (sequencePrefixFiltration (E := E)).le n _ (hcell n)
  have hpm (n : ℕ) : MeasurableSet (paired n) :=
    (hcm n).inter (hB.preimage (Measurable.of_eval fun k => measurable_pi_apply (n+k)))
  have hdisj : Pairwise (fun n m => Disjoint (cell n) (cell m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro sequence hn hm
    exact hnm (hn.2.symm.trans hm.2)
  have hpd : Pairwise (fun n m => Disjoint (paired n) (paired m)) := by
    intro n m hnm
    exact (hdisj hnm).mono Set.inter_subset_left Set.inter_subset_left
  have hfactor (n : ℕ) : iidSequenceLaw ν (paired n) =
      iidSequenceLaw ν (cell n) * iidSequenceLaw ν B :=
    measure_prefix_inter_tail ν n (cell n) B (hcell n) hB
  have hc : (⋃ n, cell n) = A := by
    ext sequence
    simp [cell]
  have hp : (⋃ n, paired n) =
      A ∩ (fun sequence k => sequence (T sequence+k)) ⁻¹' B := by
    ext sequence
    simp only [paired,cell,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,
      Set.mem_preimage]
    constructor
    · rintro ⟨n,⟨ha,hn⟩,hb⟩
      exact ⟨ha,hn ▸ hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨T sequence,⟨ha,rfl⟩,hb⟩
  simpa only [hc,hp] using measure_iUnion_eq_mul_of_disjoint_factor
    (iidSequenceLaw ν) cell paired (iidSequenceLaw ν B) hcm hpm hdisj hpd hfactor

/-- A finite stopping shift preserves the canonical IID sequence law. -/
theorem iidSequenceLaw_map_stoppedShift (ν : Measure E) [IsProbabilityMeasure ν]
    (T : (ℕ → E) → ℕ)
    (hT : IsStoppingTime (sequencePrefixFiltration (E := E))
      (fun sequence => (T sequence : WithTop ℕ))) :
    (iidSequenceLaw ν).map (fun sequence k => sequence (T sequence+k)) =
      iidSequenceLaw ν := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_stoppedShift T (measurable_natStoppingTime T hT)) hB]
  simpa using iidSequenceLaw_measure_stoppedShift_inter ν T hT Set.univ B
    MeasurableSet.univ hB

/-- Any measurable stopped mark is independent of the complete subsequent
IID tail. The mark may include both duration and displacement. -/
theorem indepFun_stoppedMark_stoppedShift
    {M : Type*} [MeasurableSpace M]
    (ν : Measure E) [IsProbabilityMeasure ν] (T : (ℕ → E) → ℕ)
    (hT : IsStoppingTime (sequencePrefixFiltration (E := E))
      (fun sequence => (T sequence : WithTop ℕ)))
    (mark : (ℕ → E) → M) (hm : Measurable[hT.measurableSpace] mark) :
    IndepFun mark (fun sequence k => sequence (T sequence+k)) (iidSequenceLaw ν) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have h := iidSequenceLaw_measure_stoppedShift_inter ν T hT (mark ⁻¹' A) B (hm hA) hB
  have htail := congrArg (fun μ : Measure (ℕ → E) => μ B)
    (iidSequenceLaw_map_stoppedShift ν T hT)
  rw [Measure.map_apply (measurable_stoppedShift T (measurable_natStoppingTime T hT)) hB] at htail
  rwa [htail]
/-- Successive marks of a finite stopping rule form a mutually independent
family, with no independence assumption on the overlapping shifted states. -/
theorem iIndepFun_stoppedCycleMarks {M : Type*} [MeasurableSpace M]
    (ν : Measure E) [IsProbabilityMeasure ν] (T : (ℕ → E) → ℕ)
    (hT : IsStoppingTime (sequencePrefixFiltration (E := E))
      (fun sequence => (T sequence : WithTop ℕ)))
    (mark : (ℕ → E) → M) (hm : Measurable[hT.measurableSpace] mark) :
    iIndepFun (fun k sequence => mark
      ((fun sequence n => sequence (T sequence+n))^[k] sequence)) (iidSequenceLaw ν) := by
  apply iIndepFun_iterate_of_indepFun (iidSequenceLaw ν) _
    ⟨measurable_stoppedShift T (measurable_natStoppingTime T hT),
      iidSequenceLaw_map_stoppedShift ν T hT⟩ mark
    (hm.mono hT.measurableSpace_le le_rfl)
  exact indepFun_stoppedMark_stoppedShift ν T hT mark hm

/-- Every successive stopped cycle mark has exactly the first-cycle law. -/
theorem identDistrib_stoppedCycleMark {M : Type*} [MeasurableSpace M]
    (ν : Measure E) [IsProbabilityMeasure ν] (T : (ℕ → E) → ℕ)
    (hT : IsStoppingTime (sequencePrefixFiltration (E := E))
      (fun sequence => (T sequence : WithTop ℕ)))
    (mark : (ℕ → E) → M) (hm : Measurable mark) (k : ℕ) :
    IdentDistrib (fun sequence => mark
      ((fun sequence n => sequence (T sequence+n))^[k] sequence)) mark
      (iidSequenceLaw ν) (iidSequenceLaw ν) := by
  exact identDistrib_iterate (iidSequenceLaw ν) _
    ⟨measurable_stoppedShift T (measurable_natStoppingTime T hT),
      iidSequenceLaw_map_stoppedShift ν T hT⟩ mark hm k

end ProbabilityTheory
end
