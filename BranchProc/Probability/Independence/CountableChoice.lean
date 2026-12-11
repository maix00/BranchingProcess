/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# Conditional laws of countably chosen independent observations

## Public declarations

* `BranchProc.ProbabilityTheory.map_countableChoice_restrict_of_indep`:
  observations with one common law, independent of the information used
  to choose an index, retain that law on each observed event. The law and
  independence are needed only for indices used on that event.
  Only the actual range of the choice must be countable. Independence among
  the observations is not required.
-/

@[expose] public section

namespace BranchProc.ProbabilityTheory

open _root_.MeasureTheory _root_.ProbabilityTheory

/-- A countably ranged choice made using `m` preserves the common observation
law after restricting to any `m`-measurable event. No probability or finiteness
assumption on the ambient measure is needed beyond the stated independence. -/
theorem map_countableChoice_restrict_of_indep
    {Ω ι E : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E) (hm : m ≤ mΩ) (X : ι → Ω → E)
    (hX : ∀ i, Measurable (X i))
    (chosen : Ω → ι) (hcount : (Set.range chosen).Countable)
    (hfiber : ∀ i, MeasurableSet[m] {ω | chosen ω = i})
    (A : Set Ω) (hA : MeasurableSet[m] A)
    (hindep : ∀ i ∈ chosen '' A,
      Indep m (MeasurableSpace.comap (X i) inferInstance) P)
    (hlaw : ∀ i ∈ chosen '' A, P.map (X i) = ν) :
    (P.restrict A).map (fun ω => X (chosen ω) ω) = P A • ν := by
  classical
  let S := Set.range chosen
  let : Countable S := hcount
  let C : S → Set Ω := fun i => A ∩ {ω | chosen ω = i.1}
  have hC (i : S) : MeasurableSet[m] (C i) := hA.inter (hfiber i.1)
  have hCfull (i : S) : MeasurableSet (C i) := hm _ (hC i)
  have hpair : Pairwise (fun i j : S => Disjoint (C i) (C j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj =>
      hij (Subtype.ext (hi.2.symm.trans hj.2))
  have hcover : (⋃ i : S, C i) = A := by
    ext ω
    simp only [Set.mem_iUnion, C, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, _⟩
      exact hi
    · intro hω
      exact ⟨⟨chosen ω, Set.mem_range_self ω⟩, hω, rfl⟩
  have hselected : Measurable (fun ω => X (chosen ω) ω) := by
    intro B hB
    have heq : (fun ω => X (chosen ω) ω) ⁻¹' B =
        ⋃ i : S, {ω | chosen ω = i.1} ∩ X i.1 ⁻¹' B := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hω
        exact ⟨⟨chosen ω, Set.mem_range_self ω⟩, rfl, hω⟩
      · rintro ⟨i, hi, hω⟩
        simpa only [hi] using hω
    rw [heq]
    exact MeasurableSet.iUnion fun i => (hm _ (hfiber i.1)).inter (hX i.1 hB)
  ext B hB
  rw [Measure.map_apply hselected hB, Measure.restrict_apply (hselected hB)]
  have heq : (fun ω => X (chosen ω) ω) ⁻¹' B ∩ A =
      ⋃ i : S, C i ∩ X i.1 ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iUnion, C,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hωA⟩
      exact ⟨⟨chosen ω, Set.mem_range_self ω⟩, ⟨hωA, rfl⟩, hω⟩
    · rintro ⟨i, ⟨hωA, hi⟩, hω⟩
      exact ⟨by simpa only [hi] using hω, hωA⟩
  have hfactor (i : S) : P (C i ∩ X i.1 ⁻¹' B) = P (C i) * ν B := by
    by_cases hused : i.1 ∈ chosen '' A
    · have hiB : MeasurableSet[MeasurableSpace.comap (X i.1) inferInstance]
          (X i.1 ⁻¹' B) := ⟨B, hB, rfl⟩
      have hi := (indep_iff_forall_indepSet P).mp (hindep i.1 hused)
        (C i) (X i.1 ⁻¹' B) (hC i) hiB
      rw [hi.measure_inter_eq_mul, ← Measure.map_apply (hX i.1) hB, hlaw i.1 hused]
    · have hempty : C i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hused ⟨ω, hω.1, hω.2⟩
      simp only [hempty, Set.empty_inter, measure_empty, zero_mul]
  rw [heq, measure_iUnion
    (fun i j hij => (hpair hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i => (hCfull i).inter (hX i.1 hB))]
  simp_rw [hfactor]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hpair hCfull, hcover]
  simp only [smul_apply, smul_eq_mul]

/-- Fresh observations independent of their past filtration are mutually independent. -/
theorem iIndepFun_of_fresh_filtration
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → MeasurableSpace Ω)
    (hmono : Monotone m) (X : ℕ → Ω → E)
    (hX : ∀ n, @Measurable Ω E (m (n+1)) _ (X n))
    (hfresh : ∀ n A B, MeasurableSet[m n] A → MeasurableSet B →
      P (A ∩ X n ⁻¹' B) = P A * P (X n ⁻¹' B)) : iIndepFun X P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hsets
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hnot : a ∉ s := fun ha => (lt_irrefl a) (hlt a ha)
    have hmeas : MeasurableSet[m a] (⋂ i ∈ s, X i ⁻¹' sets i) := by
      apply MeasurableSet.biInter (Finset.countable_toSet s)
      intro i hi
      exact (hX i).mono (hmono (Nat.succ_le_of_lt (hlt i hi))) le_rfl
        (hsets i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hnot, Finset.set_biInter_insert, Set.inter_comm]
    rw [hfresh a _ _ hmeas (hsets a (Finset.mem_insert_self _ _)), ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]
    exact mul_comm _ _

end BranchProc.ProbabilityTheory
