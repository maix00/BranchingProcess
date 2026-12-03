/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.Abstract.SelectedSubtree
public import BranchProc.Probability.Process.HittingTime.Declarations
import BranchProc.MeasureTheory.Measure.Partition

namespace BranchProc

/-!
# Abstract branching at a finite stopping generation

## Public declarations

In namespace `ProbabilityTheory.BranchingRandomWalk`, the public declarations
are:

- `stopped_selectedSubtreeStepField_event_factorization μ τ hτ hfinite chosen hchosen hcount hdepth A B hA hB` states
  $\nu(A\cap\Psi^{-1}(B))=\nu(A)\nu(B)$ when $A\in\mathcal F_\tau$,
  $B$ is measurable, the stopping generation $\tau$ is finite everywhere,
  and the countably ranged measurable address `chosen` has depth $\tau$.
- `stopped_selectedSubtreeStepField_independent μ τ hτ hfinite chosen hchosen hcount hdepth`
  states that the stopped past $\mathcal F_\tau$ and the selected subtree
  field $\Psi$ are independent under the step-field law.

Here $\Psi(\omega)(v)=\omega(\operatorname{chosen}(\omega)\mathbin{++}v)$.
The proof partitions by the stopping generation and selected address; each
cell reduces to the deterministic-generation branching theorem on abstract
`Step` fields.
-/

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory _root_.BranchProc.MeasureTheory



private def abstractStoppedSelectionCell {α X : Type*}
    (τ : (TreeNode α → Step α X) → WithTop ℕ)
    (chosen : (TreeNode α → Step α X) → TreeNode α)
    (A : Set (TreeNode α → Step α X))
    (p : ℕ × TreeNode α) : Set (TreeNode α → Step α X) :=
  A ∩ {ω | τ ω = p.1} ∩ {ω | chosen ω = p.2}

private lemma abstractStoppedSelectionCell_measurable
    {α X : Type*} [MeasurableSpace X]
    (τ : (TreeNode α → Step α X) → WithTop ℕ)
    (hτ : IsStoppingTime
      (generationFiltration (M := Step α X)) τ)
    (chosen : (TreeNode α → Step α X) → TreeNode α)
    (hchosen : Measurable[hτ.measurableSpace] chosen)
    (A : Set (TreeNode α → Step α X))
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (p : ℕ × TreeNode α) :
    MeasurableSet[generationFiltration (M := Step α X) p.1]
      (abstractStoppedSelectionCell τ chosen A p) := by
  have hAeq := (hτ.measurableSet_inter_eq_iff A p.1).1
    (hA.inter (hτ.measurable
      (measurableSet_singleton (p.1 : WithTop ℕ))))
  have hchoose : MeasurableSet[hτ.measurableSpace]
      {ω | chosen ω = p.2} := hchosen (measurableSet_singleton p.2)
  have hchooseEq := (hτ.measurableSet_inter_eq_iff
    {ω | chosen ω = p.2} p.1).1
      (hchoose.inter (hτ.measurable
        (measurableSet_singleton (p.1 : WithTop ℕ))))
  have heq : abstractStoppedSelectionCell τ chosen A p =
      (A ∩ {ω | τ ω = p.1}) ∩
        ({ω | chosen ω = p.2} ∩ {ω | τ ω = p.1}) := by
    ext ω
    simp [abstractStoppedSelectionCell, and_left_comm, and_assoc, and_comm]
  rw [heq]
  exact hAeq.inter hchooseEq

theorem stopped_selectedSubtreeStepField_event_factorization
    {α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (τ : (TreeNode α → Step α X) → WithTop ℕ)
    (hτ : IsStoppingTime
      (generationFiltration (M := Step α X)) τ)
    (hfinite : ∀ ω, τ ω ≠ ⊤)
    (chosen : (TreeNode α → Step α X) → TreeNode α)
    (hchosen : Measurable[hτ.measurableSpace] chosen)
    (hcount : (Set.range chosen).Countable)
    (hdepth : ∀ ω (n : ℕ), τ ω = (n : WithTop ℕ) →
      (chosen ω).length = n)
    (A B : Set (TreeNode α → Step α X))
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hB : MeasurableSet B) :
    offspringFieldLaw μ (A ∩ selectedSubtreeStepField chosen ⁻¹' B) =
      offspringFieldLaw μ A * offspringFieldLaw μ B := by
  let P := offspringFieldLaw μ
  let S : Set (TreeNode α) := Set.range chosen
  let _ : Countable S := Set.countable_coe_iff.mpr hcount
  let C := fun p : ℕ × S =>
    abstractStoppedSelectionCell τ chosen A (p.1, p.2.1)
  let D := fun p : ℕ × S => C p ∩ subtreeStepField p.2.1 ⁻¹' B
  have hCmeas (p : ℕ × S) : MeasurableSet (C p) :=
    (generationFiltration (M := Step α X) |>.le p.1) _
      (abstractStoppedSelectionCell_measurable τ hτ chosen hchosen A hA
        (p.1, p.2.1))
  have hDmeas (p : ℕ × S) : MeasurableSet (D p) :=
    (hCmeas p).inter ((subtreeStepField_measurable p.2.1) hB)
  have hcell (p : ℕ × S) : P (D p) = P (C p) * P B := by
    by_cases hp : p.2.1.length = p.1
    · have hcellGen := abstractStoppedSelectionCell_measurable
        τ hτ chosen hchosen A hA (p.1, p.2.1)
      have hcellDepth : MeasurableSet[
          generationFiltration (M := Step α X) p.2.1.length]
          (C p) := by
        rw [hp]
        exact hcellGen
      exact fixed_subtreeStepField_event_factorization μ p.2.1 (C p) B
        hcellDepth hB
    · have hempty : C p = ∅ := by
        ext ω
        simp only [C, abstractStoppedSelectionCell, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, htime⟩, hchoose⟩
        exact hp (by simpa [hchoose] using hdepth ω p.1 htime)
      simp [D, hempty]
  have hCpair : Pairwise (fun p q => Disjoint (C p) (C q)) := by
    rintro ⟨n, u⟩ ⟨k, v⟩ hpq
    apply Set.disjoint_left.mpr
    intro ω hp hq
    apply hpq
    exact Prod.ext
      (WithTop.coe_injective (hp.1.2.symm.trans hq.1.2))
      (Subtype.ext (hp.2.symm.trans hq.2))
  have hDpair : Pairwise (fun p q => Disjoint (D p) (D q)) := by
    intro p q hpq
    exact (hCpair hpq).mono Set.inter_subset_left Set.inter_subset_left
  have hCunion : (⋃ p, C p) = A := by
    ext ω
    constructor
    · simp only [Set.mem_iUnion, C, abstractStoppedSelectionCell,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      rintro ⟨p, ⟨hAω, _⟩, _⟩
      exact hAω
    · intro hAω
      cases htime : τ ω with
      | top => exact False.elim (hfinite ω htime)
      | coe n =>
          exact Set.mem_iUnion.mpr
            ⟨(n, ⟨chosen ω, Set.mem_range_self ω⟩),
              ⟨⟨hAω, htime⟩, rfl⟩⟩
  have hDunion : (⋃ p, D p) =
      A ∩ selectedSubtreeStepField chosen ⁻¹' B := by
    ext ω
    constructor
    · simp only [Set.mem_iUnion, D, C, abstractStoppedSelectionCell,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        selectedSubtreeStepField]
      rintro ⟨p, ⟨⟨⟨hAω, _⟩, hchoose⟩, hBω⟩⟩
      exact ⟨hAω, by simpa [hchoose] using hBω⟩
    · rintro ⟨hAω, hBω⟩
      cases htime : τ ω with
      | top => exact False.elim (hfinite ω htime)
      | coe n =>
          exact Set.mem_iUnion.mpr
            ⟨(n, ⟨chosen ω, Set.mem_range_self ω⟩),
              ⟨⟨⟨hAω, htime⟩, rfl⟩, hBω⟩⟩
  calc
    P (A ∩ selectedSubtreeStepField chosen ⁻¹' B) =
        P (⋃ p, D p) := by rw [hDunion]
    _ = P (⋃ p, C p) * P B :=
      measure_iUnion_eq_mul_of_disjoint_factor P C D (P B)
        hCmeas hDmeas hCpair hDpair hcell
    _ = P A * P B := by rw [hCunion]

theorem stopped_selectedSubtreeStepField_independent
    {α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (τ : (TreeNode α → Step α X) → WithTop ℕ)
    (hτ : IsStoppingTime
      (generationFiltration (M := Step α X)) τ)
    (hfinite : ∀ ω, τ ω ≠ ⊤)
    (chosen : (TreeNode α → Step α X) → TreeNode α)
    (hchosen : Measurable[hτ.measurableSpace] chosen)
    (hcount : (Set.range chosen).Countable)
    (hdepth : ∀ ω (n : ℕ), τ ω = (n : WithTop ℕ) →
      (chosen ω).length = n) :
    Indep hτ.measurableSpace
      (MeasurableSpace.comap (selectedSubtreeStepField chosen) inferInstance)
      (offspringFieldLaw μ) := by
  have hchosenFull : Measurable chosen :=
    hchosen.mono hτ.measurableSpace_le le_rfl
  have hselected :=
    selectedSubtreeStepField_measurable_of_countable_range chosen hchosenFull
      hcount
  apply (indep_iff_forall_indepSet (offspringFieldLaw μ)).2
  intro A T hA hT
  obtain ⟨B, hB, rfl⟩ := hT
  apply (indepSet_iff_measure_inter_eq_mul
    (hτ.measurableSpace_le _ hA) (hselected hB)
    (offspringFieldLaw μ)).2
  have hlaw : offspringFieldLaw μ
      (selectedSubtreeStepField chosen ⁻¹' B) = offspringFieldLaw μ B := by
    have hfactor := stopped_selectedSubtreeStepField_event_factorization μ
      τ hτ hfinite chosen hchosen hcount hdepth Set.univ B (by simp) hB
    simpa using hfactor
  rw [hlaw]
  exact stopped_selectedSubtreeStepField_event_factorization μ τ hτ hfinite
    chosen hchosen hcount hdepth A B hA hB

end ProbabilityTheory.BranchingRandomWalk
