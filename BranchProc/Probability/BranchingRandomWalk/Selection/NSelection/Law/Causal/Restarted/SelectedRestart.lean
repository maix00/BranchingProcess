/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.CountOrder
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.ShiftedTerminal
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Continuation
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily
public import BranchProc.Combinatorics.UlamHarris.Order
public import Mathlib.Data.Finset.Sort

/-! # Independent continuation from a selected generation -/

@[expose] public section

open BranchProc BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Branching.Selection.Coupling
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical ENNReal Topology
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

noncomputable local instance natAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ
noncomputable local instance finAddressOrder (N : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin N) ℕ) :=
  RootIndexed.addressLinearOrder (Fin N) ℕ
noncomputable local instance (priority := 2000) : Preorder (RootIndexed.TreeNode ℕ ℕ) := natAddressOrder.toPreorder
noncomputable local instance (priority := 2000) (N : ℕ) : Preorder (RootIndexed.TreeNode (Fin N) ℕ) := (finAddressOrder N).toPreorder

private theorem listLex_append_both_of_length_eq {α : Type*} [LinearOrder α] {a b : List α}
    (h : a < b) (hlen : a.length = b.length) (c d : List α) : a++c < b++d := by
  change List.Lex (· < ·) a b at h
  change List.Lex (· < ·) (a++c) (b++d)
  induction h with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons h ih =>
    apply List.Lex.cons
    apply ih
    simpa using hlen

/-- Sorted same-generation roots preserve the canonical tie ordering after
appending arbitrary descendant words. -/
theorem appendAddress_lt_iff_of_sorted_roots
    {N : ℕ} (roots : Fin N → RootIndexed.TreeNode ℕ ℕ) (hmono : StrictMono roots) (n : ℕ)
    (hdepth : ∀ i, (roots i).2.length = n)
    (p q : RootIndexed.TreeNode (Fin N) ℕ) :
    p < q ↔ ((roots p.1).1,(roots p.1).2++p.2) < ((roots q.1).1,(roots q.1).2++q.2) := by
  let e : RootIndexed.TreeNode (Fin N) ℕ → RootIndexed.TreeNode ℕ ℕ :=
    fun p => ((roots p.1).1,(roots p.1).2++p.2)
  have hm : StrictMono e := by
    intro p q hpq
    have h := (RootIndexed.addressLinearOrder_lt_iff (Fin N) ℕ p q).mp hpq
    apply (RootIndexed.addressLinearOrder_lt_iff ℕ ℕ (e p) (e q)).mpr
    rcases h with h | ⟨he,hs⟩
    · have hh := (RootIndexed.addressLinearOrder_lt_iff ℕ ℕ (roots p.1) (roots q.1)).mp (hmono h)
      rcases hh with hr | ⟨he,hl⟩
      · exact Or.inl hr
      · exact Or.inr ⟨he,listLex_append_both_of_length_eq hl (by rw [hdepth,hdepth]) _ _⟩
    · right
      dsimp [e]
      rw [show (roots p.1) = roots q.1 from congrArg roots he]
      exact ⟨rfl,List.Lex.append_left _ hs _⟩
  exact hm.lt_iff_lt.symm

/-- The complete finite generation, enumerated by its canonical address order.
A deterministic distinct same-depth fallback is used off the full event. -/
noncomputable def selectedRestartRoots (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m : ℕ) (field : StepField ℕ ℕ ℝ) : Fin (C m) → RootIndexed.TreeNode ℕ ℕ :=
  let S := selectedPopulationTotalizedWithCapacity C A initial id id m field
  if h : S.card = C m then S.orderEmbOfFin h else fun i => (i.val,List.replicate m 0)

theorem selectedRestartRoots_injective (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m : ℕ) (field : StepField ℕ ℕ ℝ) : Function.Injective (selectedRestartRoots C A initial m field) := by
  unfold selectedRestartRoots
  dsimp only
  split
  · rename_i h
    exact (Finset.orderEmbOfFin _ h).injective
  · intro i j h
    exact Fin.ext (congrArg Prod.fst h)

theorem selectedRestartRoots_depth (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m : ℕ) (field : StepField ℕ ℕ ℝ) (i : Fin (C m)) :
    (selectedRestartRoots C A initial m field i).2.length = m := by
  unfold selectedRestartRoots
  split
  · rename_i h
    exact selectedPopulationTotalizedWithCapacity_depth C A initial id id m field _
      (Finset.orderEmbOfFin_mem _ h i)
  · simp

theorem selectedRestartRoots_cover_of_full (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m : ℕ) (field : StepField ℕ ℕ ℝ)
    (h : (selectedPopulationTotalizedWithCapacity C A initial id id m field).card = C m) :
    Finset.univ.image (selectedRestartRoots C A initial m field) =
      selectedPopulationTotalizedWithCapacity C A initial id id m field := by
  unfold selectedRestartRoots
  dsimp only
  rw [dite_eq_left h]
  convert Finset.image_orderEmbOfFin_univ _ h using 1 <;> congr <;> apply Subsingleton.elim

theorem selectedRestartRoots_adapted (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m : ℕ) :
    Measurable[RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := ℝ) m]
      (selectedRestartRoots C A initial m) := by
  let g (S : Finset (RootIndexed.TreeNode ℕ ℕ)) : Fin (C m) → RootIndexed.TreeNode ℕ ℕ :=
    if h : S.card = C m then S.orderEmbOfFin h else fun i => (i.val,List.replicate m 0)
  exact (measurable_of_countable g).comp
    (selectedPopulationTotalizedWithCapacity_adapted C A initial id measurable_id id measurable_id m)

theorem selectedRestartField_law (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ) (m : ℕ) :
    let F := RootIndexed.selectedSubtreeStepFieldVector (selectedRestartRoots C A initial m)
    Measurable F ∧
    (RootIndexed.stepFieldLaw (Root:=ℕ) μ).map F = RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ := by
  dsimp only
  let R := selectedRestartRoots C A initial m
  have hcount : (Set.range R).Countable := Set.to_countable _
  have hf (r : Fin (C m) → RootIndexed.TreeNode ℕ ℕ) :
      MeasurableSet[RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := ℝ) m]
        {ω | R ω = r} := selectedRestartRoots_adapted C A initial m (measurableSet_singleton r)
  refine ⟨RootIndexed.selectedSubtreeStepFieldVector_measurable R hcount hf,?_⟩
  exact RootIndexed.selectedSubtreeStepFieldVector_law μ R hcount hf
    (selectedRestartRoots_depth C A initial m) (selectedRestartRoots_injective C A initial m)


/-- The initial spatial vector of the rebased population is measurable with
respect to the information up to the restart generation. -/
theorem selectedRestartInitial_adapted (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ) (m : ℕ) :
    Measurable[RootIndexed.stepFiltration (Root:=ℕ) (α:=ℕ) (X:=ℝ) m]
      (RootIndexed.selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m)) := by
  let R := selectedRestartRoots C A initial m
  apply (@measurable_pi_iff (StepField ℕ ℕ ℝ) (Fin (C m)) (fun _ => ℝ)
    (RootIndexed.stepFiltration (Root:=ℕ) (α:=ℕ) (X:=ℝ) m) (fun _ => inferInstance) _).mpr
  intro i
  have hm : Measurable[RootIndexed.stepFiltration (Root:=ℕ) (α:=ℕ) (X:=ℝ) m]
      (fun ω => R ω i) := (measurable_pi_apply i).comp (selectedRestartRoots_adapted C A initial m)
  intro B hB
  have heq :
      (fun ω => RootIndexed.selectedSubtreeInitialPosition initial id R ω i) ⁻¹' B =
      ⋃ p : RootIndexed.TreeNode ℕ ℕ, {ω | R ω i = p} ∩
        (RootIndexed.positionAtGeneration initial id m p.1 p.2) ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨R ω i,rfl,?_⟩
      simpa [RootIndexed.selectedSubtreeInitialPosition,RootIndexed.subtreeInitialPosition,
        RootIndexed.positionAtGeneration,show (R ω i).2.length=m from selectedRestartRoots_depth C A initial m ω i] using h
    · rintro ⟨p,hp,h⟩
      have hd : p.2.length = m := by rw [← hp]; exact selectedRestartRoots_depth C A initial m ω i
      simpa [RootIndexed.selectedSubtreeInitialPosition,RootIndexed.subtreeInitialPosition,RootIndexed.positionAtGeneration,hp,hd] using h
  rw [heq]
  apply MeasurableSet.iUnion
  intro p
  exact (hm (measurableSet_singleton p)).inter (RootIndexed.positionAtGeneration_measurable initial id measurable_id m p.1 p.2 hB)

/-- Conditional restart distribution: fresh descendant fields have the
original product law, independently of the entire past (including positions). -/
theorem selectedRestartInitialField_prodLaw (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ) (m : ℕ) :
    let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
    let R := selectedRestartRoots C A initial m
    let I := RootIndexed.selectedSubtreeInitialPosition initial id R
    let F := RootIndexed.selectedSubtreeStepFieldVector R
    Measurable I ∧ Measurable F ∧
      P.map (fun ω => (I ω,F ω)) = (P.map I).prod (RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ) := by
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let R := selectedRestartRoots C A initial m
  let I := RootIndexed.selectedSubtreeInitialPosition initial id R
  let F := RootIndexed.selectedSubtreeStepFieldVector R
  have hcount : (Set.range R).Countable := Set.to_countable _
  have hf (r : Fin (C m) → RootIndexed.TreeNode ℕ ℕ) :
      MeasurableSet[RootIndexed.stepFiltration (Root:=ℕ) (α:=ℕ) (X:=ℝ) m] {ω | R ω = r} :=
    selectedRestartRoots_adapted C A initial m (measurableSet_singleton r)
  have hI : Measurable[RootIndexed.stepFiltration (Root:=ℕ) (α:=ℕ) (X:=ℝ) m] I :=
    selectedRestartInitial_adapted C A initial m
  have hI' : Measurable I := hI.mono (RootIndexed.stepFiltration.le m) le_rfl
  have hF := selectedRestartField_law μ C A initial m
  have hIndep := RootIndexed.selectedSubtreeStepFieldVector_independent μ R hcount hf
    (selectedRestartRoots_depth C A initial m) (selectedRestartRoots_injective C A initial m)
  have hind : IndepFun I F P :=
    indep_of_indep_of_le_left hIndep hI.comap_le
  refine ⟨hI',hF.1,?_⟩
  rw [hind.map_prod_eq_prod_map_map hI'.aemeasurable hF.1.aemeasurable]
  rw [hF.2]

/-- On a full restart generation, the finite fresh forest exactly continues
the original selected process with shifted deterministic capacities. -/
theorem selectedRestartPopulation_eq_image (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m : ℕ) (ω : StepField ℕ ℕ ℝ)
    (hfull : (selectedPopulationTotalizedWithCapacity C A initial id id m ω).card = C m) :
    ∀ k : ℕ,
      selectedPopulationTotalizedWithCapacity C A initial id id (m+k) ω =
        (selectedPopulationTotalizedWithCapacity (fun j=>C (m+j)) Finset.univ
          (selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m) ω)
          id id k (selectedSubtreeStepFieldVector (selectedRestartRoots C A initial m) ω)).image
          (fun p => ((selectedRestartRoots C A initial m ω p.1).1,
                      (selectedRestartRoots C A initial m ω p.1).2++p.2)) := by
  have hmono : StrictMono (selectedRestartRoots C A initial m ω) := by
    unfold selectedRestartRoots
    dsimp only
    rw [dite_eq_left hfull]
    exact (Finset.orderEmbOfFin _ hfull).strictMono
  have hg := selectedPopulationTotalizedWithCapacity_eq_image_subtrees C A initial id id ω m
    (selectedRestartRoots C A initial m ω) (selectedRestartRoots_depth C A initial m ω)
    (selectedRestartRoots_injective C A initial m ω)
    (by convert selectedRestartRoots_cover_of_full C A initial m ω hfull using 1 <;> congr <;> apply Subsingleton.elim)
    (appendAddress_lt_iff_of_sorted_roots _ hmono m (selectedRestartRoots_depth C A initial m ω))
  intro k
  convert hg k using 1 <;> congr <;> apply Subsingleton.elim

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
noncomputable local instance natRestartOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ
noncomputable local instance finRestartOrder (N : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin N) ℕ) :=
  RootIndexed.addressLinearOrder (Fin N) ℕ

theorem selectedCapacitySublevelCount_restart_eq
    (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m k : ℕ) (ω : StepField ℕ ℕ ℝ) (z : ℝ)
    (hfull : (selectedPopulationTotalizedWithCapacity C A initial id id m ω).card=C m) :
    selectedCapacitySublevelCount C A initial (m+k) z ω =
      selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ
        (selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m) ω)
        k z (selectedSubtreeStepFieldVector (selectedRestartRoots C A initial m) ω) := by
  let R := selectedRestartRoots C A initial m
  let I := selectedSubtreeInitialPosition initial id R
  let F := selectedSubtreeStepFieldVector R
  let embed (p : RootIndexed.TreeNode (Fin (C m)) ℕ) : RootIndexed.TreeNode ℕ ℕ :=
    ((R ω p.1).1,(R ω p.1).2++p.2)
  have hinj : Function.Injective embed :=
    Combinatorics.UlamHarris.RootIndexed.appendAddresses_injective (R ω)
      (selectedRestartRoots_depth C A initial m ω) (selectedRestartRoots_injective C A initial m ω)
  have hpop := selectedRestartPopulation_eq_image C A initial m ω hfull k
  unfold selectedCapacitySublevelCount
  change ((selectedPopulationTotalizedWithCapacity C A initial id id (m+k) ω).filter _).card =
    ((selectedPopulationTotalizedWithCapacity (fun j=>C (m+j)) Finset.univ (I ω) id id k (F ω)).filter _).card
  rw [hpop,Finset.filter_image,Finset.card_image_of_injective _ hinj]
  apply congrArg Finset.card
  ext p
  rw [Finset.mem_filter,Finset.mem_filter]
  have hpos := position_selectedSubtreeStepFieldVector initial id R ω p.1 p.2
  change _ ∧ RootIndexed.position initial id ω (R ω p.1).1 ((R ω p.1).2++p.2) ≤ z ↔
    _ ∧ RootIndexed.position (I ω) id (F ω) p.1 p.2 ≤ z
  rw [hpos]

theorem measure_selectedRestart_count_ge_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m k r : ℕ) (z : ℝ)
    (l : (Fin (C m) → ℝ) → ℝ) (hl : Measurable l) (hlo : ∀ x i, l x ≤ x i) :
    let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
    let I := selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m)
    P {ω | (selectedPopulationTotalizedWithCapacity C A initial id id m ω).card = C m ∧
        r ≤ selectedCapacitySublevelCount C A initial (m+k) (l (I ω)+z) ω} ≤
      (RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ) {ω |
        r ≤ selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ (fun _=>0) k z ω} := by
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let I := selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m)
  let F := selectedSubtreeStepFieldVector (selectedRestartRoots C A initial m)
  let J := fun ω => (I ω,F ω)
  let E : Set ((Fin (C m)→ℝ) × StepField (Fin (C m)) ℕ ℝ) :=
    {p | r ≤ selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ p.1 k (l p.1+z) p.2}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const
      (measurable_selectedCapacitySublevelCount_parameterized (fun j=>C (m+j)) Finset.univ k _ (hl.add_const z))
  obtain ⟨hI,hF,hJ⟩ := selectedRestartInitialField_prodLaw μ C A initial m
  have hj : Measurable J := hI.prodMk hF
  have hν : IsProbabilityMeasure (P.map I) := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  calc
    _ ≤ P (J ⁻¹' E) := by
      apply measure_mono
      intro ω hω
      change r ≤ selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ (I ω) k (l (I ω)+z) (F ω)
      rw [← selectedCapacitySublevelCount_restart_eq C A initial m k ω _ hω.1]
      exact hω.2
    _ = ((P.map I).prod (RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ)) E := by
      rw [← Measure.map_apply hj hE,hJ]
    _ ≤ _ := measure_prod_selectedCapacitySublevelCount_ge_le (C m) μ hb (P.map I)
      (fun j=>C (m+j)) (by simp) k r z l hl hlo

theorem measure_selectedRestart_count_lt_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ)
    (m k r : ℕ) (z : ℝ)
    (u : (Fin (C m) → ℝ) → ℝ) (hu : Measurable u) (hup : ∀ x i, x i ≤ u x) :
    let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
    let I := selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m)
    P {ω | (selectedPopulationTotalizedWithCapacity C A initial id id m ω).card = C m ∧
        selectedCapacitySublevelCount C A initial (m+k) (u (I ω)+z) ω < r} ≤
      (RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ) {ω |
        selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ (fun _=>0) k z ω < r} := by
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let I := selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m)
  let F := selectedSubtreeStepFieldVector (selectedRestartRoots C A initial m)
  let J := fun ω => (I ω,F ω)
  let E : Set ((Fin (C m)→ℝ) × StepField (Fin (C m)) ℕ ℝ) :=
    {p | selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ p.1 k (u p.1+z) p.2 < r}
  have hE : MeasurableSet E :=
    measurableSet_lt
      (measurable_selectedCapacitySublevelCount_parameterized (fun j=>C (m+j)) Finset.univ k _ (hu.add_const z)) measurable_const
  obtain ⟨hI,hF,hJ⟩ := selectedRestartInitialField_prodLaw μ C A initial m
  have hj : Measurable J := hI.prodMk hF
  have hν : IsProbabilityMeasure (P.map I) := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  calc
    _ ≤ P (J ⁻¹' E) := by
      apply measure_mono
      intro ω hω
      change selectedCapacitySublevelCount (fun j=>C (m+j)) Finset.univ (I ω) k (u (I ω)+z) (F ω) < r
      rw [← selectedCapacitySublevelCount_restart_eq C A initial m k ω _ hω.1]
      exact hω.2
    _ = ((P.map I).prod (RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ)) E := by
      rw [← Measure.map_apply hj hE,hJ]
    _ ≤ _ := measure_prod_selectedCapacitySublevelCount_lt_le (C m) μ hb (P.map I)
      (fun j=>C (m+j)) (by simp) k r z u hu hup


end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
noncomputable local instance refNatAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ
noncomputable local instance refFinAddressOrder (N : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin N) ℕ) :=
  RootIndexed.addressLinearOrder (Fin N) ℕ
noncomputable local instance (priority := 2000) : Preorder (RootIndexed.TreeNode ℕ ℕ) := refNatAddressOrder.toPreorder
noncomputable local instance (priority := 2000) (N : ℕ) : Preorder (RootIndexed.TreeNode (Fin N) ℕ) := (refFinAddressOrder N).toPreorder

theorem map_selectedCapacitySublevelCount_fin_range
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] (C D : ℕ → ℕ)
    (H N : ℕ) (hcap : ∀ k ≤ H, C k = D k) (z : ℝ) :
    (RootIndexed.stepFieldLaw (Root:=Fin N) μ).map
        (selectedCapacitySublevelCount C Finset.univ (fun _=>0) H z) =
      (RootIndexed.stepFieldLaw (Root:=ℕ) μ).map
        (selectedCapacitySublevelCount D (Finset.range N) (fun _=>0) H z) := by
  have horder (p q : RootIndexed.TreeNode (Fin N) ℕ) :
      p < q ↔ ((p.1.val,p.2) : RootIndexed.TreeNode ℕ ℕ) < (q.1.val,q.2) := by
    rw [RootIndexed.addressLinearOrder_lt_iff,RootIndexed.addressLinearOrder_lt_iff]
    simp only [Fin.val_fin_lt, Fin.val_inj]
  have h := map_selectedCapacitySublevelCount_relabel μ (fun i : Fin N => i.val)
    Fin.val_injective horder C (fun _=>0) H z
  have hroots : Finset.univ.image (fun i : Fin N => i.val) = Finset.range N := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_range]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ i.isLt, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [hroots] at h
  simp only [Function.comp_def] at h
  rw [← h]
  congr 1
  funext ω
  unfold selectedCapacitySublevelCount
  have hp := selectedPopulationTotalizedWithCapacity_eq_of_agree C D (Finset.range N) (fun _=>0) H hcap ω
  have he : selectedPopulationTotalizedWithCapacity C (Finset.range N) (fun _=>0) id id H ω =
      selectedPopulationTotalizedWithCapacity D (Finset.range N) (fun _=>0) id id H ω := by
    convert hp using 1 <;> congr <;> apply Subsingleton.elim
  rw [he]

theorem measure_selectedCapacitySublevelCount_fin_range
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] (C D : ℕ → ℕ)
    (H N : ℕ) (hcap : ∀ k ≤ H, C k = D k) (z : ℝ)
    (E : Set ℕ) (hE : MeasurableSet E) :
    (RootIndexed.stepFieldLaw (Root:=Fin N) μ)
      ((selectedCapacitySublevelCount C Finset.univ (fun _=>0) H z) ⁻¹' E) =
    (RootIndexed.stepFieldLaw (Root:=ℕ) μ)
      ((selectedCapacitySublevelCount D (Finset.range N) (fun _=>0) H z) ⁻¹' E) := by
  rw [← Measure.map_apply (measurable_selectedCapacitySublevelCount C Finset.univ (fun _=>0) H z) hE,
    ← Measure.map_apply (measurable_selectedCapacitySublevelCount D (Finset.range N) (fun _=>0) H z) hE,
    map_selectedCapacitySublevelCount_fin_range μ C D H N hcap z]
end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
noncomputable local instance extNatAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ

noncomputable def vectorMinimum {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.inf' h x else 0
noncomputable def vectorMaximum {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h x else 0

theorem measurable_vectorMinimum (N : ℕ) : Measurable (@vectorMinimum N) := by
  classical
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · change Measurable (fun x : Fin N → ℝ => if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.inf' h x else 0)
    simp only [h,dite_eq_left]
    apply measurable_of_Iic
    intro y
    have he : (fun x : Fin N → ℝ => Finset.univ.inf' h x) ⁻¹' Set.Iic y =
        ⋃ i : Fin N, {x | x i ≤ y} := by
      ext x
      simp [Finset.inf'_le_iff]
    rw [he]
    exact MeasurableSet.iUnion fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  · change Measurable (fun x : Fin N → ℝ => if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.inf' h x else 0)
    simp only [h]
    exact measurable_const

theorem measurable_vectorMaximum (N : ℕ) : Measurable (@vectorMaximum N) := by
  classical
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · change Measurable (fun x : Fin N → ℝ => if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h x else 0)
    simp only [h,dite_eq_left]
    have hm := Finset.measurable_sup' h (f:=fun i (x : Fin N → ℝ) => x i)
      (fun i _ => measurable_pi_apply i)
    convert hm using 1
    funext x
    simp
  · change Measurable (fun x : Fin N → ℝ => if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h x else 0)
    simp only [h]
    exact measurable_const

theorem vectorMinimum_le {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    vectorMinimum x ≤ x i := by
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  simp only [vectorMinimum,show (Finset.univ : Finset (Fin N)).Nonempty from ⟨i,hi⟩,dite_eq_left]
  exact Finset.inf'_le _ hi

theorem le_vectorMaximum {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    x i ≤ vectorMaximum x := by
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  simp only [vectorMaximum,show (Finset.univ : Finset (Fin N)).Nonempty from ⟨i,hi⟩,dite_eq_left]
  exact Finset.le_sup' _ hi

theorem restartVector_extrema
    (C : ℕ → ℕ) (A : Finset ℕ) (initial : ℕ → ℝ) (m : ℕ)
    (ω : RootIndexed.StepField ℕ ℕ ℝ)
    (hfull : (selectedPopulationTotalizedWithCapacity C A initial id id m ω).card = C m)
    (hc : 0 < C m) :
    let S := selectedPopulationTotalizedWithCapacity C A initial id id m ω
    let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position initial id ω p.1 p.2
    let I := selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m) ω
    ∃ hs : S.Nonempty, vectorMinimum I = S.inf' hs v ∧ vectorMaximum I = S.sup' hs v := by
  dsimp only
  let S := selectedPopulationTotalizedWithCapacity C A initial id id m ω
  let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position initial id ω p.1 p.2
  let R := selectedRestartRoots C A initial m ω
  let I := selectedSubtreeInitialPosition initial id (selectedRestartRoots C A initial m) ω
  have hs : S.Nonempty := Finset.card_pos.mp (hfull.symm ▸ hc)
  have hu : (Finset.univ : Finset (Fin (C m))).Nonempty := ⟨⟨0,hc⟩,Finset.mem_univ _⟩
  have hcover : Finset.univ.image R = S := selectedRestartRoots_cover_of_full C A initial m ω hfull
  have hI (i) : I i = v (R i) := by rfl
  refine ⟨hs,?_,?_⟩
  · change vectorMinimum I = S.inf' hs v
    simp only [vectorMinimum,hu,dite_eq_left]
    apply le_antisymm
    · apply Finset.le_inf'
      intro p hp
      rw [← hcover,Finset.mem_image] at hp
      obtain ⟨i,hi,rfl⟩ := hp
      rw [← hI]
      exact Finset.inf'_le _ hi
    · apply Finset.le_inf'
      intro i hi
      rw [hI]
      apply Finset.inf'_le
      rw [← hcover]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  · change vectorMaximum I = S.sup' hs v
    simp only [vectorMaximum,hu,dite_eq_left]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      rw [hI]
      apply Finset.le_sup'
      rw [← hcover]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · apply Finset.sup'_le
      intro p hp
      rw [← hcover,Finset.mem_image] at hp
      obtain ⟨i,hi,rfl⟩ := hp
      rw [← hI]
      exact Finset.le_sup' _ hi

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
