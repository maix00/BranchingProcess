/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Basic

namespace BranchProc

/-!
# A single field for the installed trajectory

## Public declarations

- `RootIndexed.adaptedTargetTrajectoryField`: Assembly of the adapted-target stages into a trajectory field.
- `RootIndexed.adaptedTargetTrajectoryField_eq_stage`: The trajectory field agrees with its installed stages on all observed coordinates.
- `RootIndexed.adaptedTargetField_measurable_law`: Each adapted-target installed stage is measurable and preserves the product marginal law.
- `RootIndexed.adaptedTargetTrajectoryField_measurable_law`: The complete adapted-target trajectory field is measurable and preserves the product marginal law.

- `RootIndexed.adaptedTargetTrajectoryField` and its measurable-law theorem:
  assemble one field from any adapted finite target population, preserving the product law.
- `RootIndexed.restartedRealPositionTrajectoryField` sets
  $V(r,u)=V_{|u|+1}(r,u)$, where $V_j$ is the stage-$j$ installed field.
- `RootIndexed.restartedRealPositionTrajectoryField_eq_stage` gives
  $V(r,u)=V_n(r,u)$ for $|u|<n$.
- `RootIndexed.restartedRealPositionTrajectoryField_measurable_law`
  gives measurability and the product-field marginal $P\circ V^{-1}=Q$.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- Assemble the generic rank-installed stages into a single field. -/
noncomputable def RootIndexed.adaptedTargetTrajectoryField
    {Root α Mark : Type*}
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (target : ℕ → RootIndexed.StepField Root α Mark → Finset (RootIndexed.TreeNode Root α)) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (population : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (field : RootIndexed.StepField (Root ⊕ Root) α Mark) : RootIndexed.StepField Root α Mark :=
  fun r u => RootIndexed.adaptedTargetField target initialPosition d
    population (u.length + 1) field r u

/-- The trajectory field agrees with its installed stages on all observed coordinates. -/
theorem RootIndexed.adaptedTargetTrajectoryField_eq_stage
    {Root α Mark : Type*} [LinearOrder (RootIndexed.TreeNode Root α)]
    (target : ℕ → RootIndexed.StepField Root α Mark → Finset (RootIndexed.TreeNode Root α)) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (population : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (field : RootIndexed.StepField (Root ⊕ Root) α Mark)
    (n : ℕ) (r : Root) (u : TreeNode α) (hu : u.length < n) :
    RootIndexed.adaptedTargetTrajectoryField target initialPosition d population field r u =
      RootIndexed.adaptedTargetField target initialPosition d
        population n field r u := by
  symm
  exact RootIndexed.rankInstalledField_apply_stable _ _ _ _ _ _ field r u
    (Nat.succ_le_of_lt hu) (Nat.lt_succ_self _)

/-- Each adapted-target installed stage is measurable and preserves the product marginal law. -/
theorem RootIndexed.adaptedTargetField_measurable_law
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (target : ℕ → RootIndexed.StepField Root α ℝ → Finset (RootIndexed.TreeNode Root α))
    (htarget : ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := ℝ) n] (target n))
    (initialPosition : Root → ℝ)
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    ∀ n, Measurable (RootIndexed.adaptedTargetField target initialPosition id
      hselectedBRWPopulationFiniteSlices.toFinset n) ∧
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
        (RootIndexed.adaptedTargetField target initialPosition id
          hselectedBRWPopulationFiniteSlices.toFinset n) =
        RootIndexed.stepFieldLaw (Root := Root) μ := by
  let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
  let Q := RootIndexed.stepFieldLaw (Root := Root) μ
  let population := hselectedBRWPopulationFiniteSlices.toFinset
  let S := RootIndexed.adaptedTargetField target initialPosition id population
  have hS (n : ℕ) : Measurable (S n) ∧ P.map (S n) = Q := by
    dsimp [S, P, Q, population, RootIndexed.adaptedTargetField]
    apply RootIndexed.rankInstalledField_adaptedTargetPopulation_measurable_law
      μ target htarget initialPosition id measurable_id id measurable_id
    · intro k field p hp
      exact selectedBRWPopulation.depth k field p ((hselectedBRWPopulationFiniteSlices.mem_toFinset k field p).mp hp)
    · intro k s
      exact (hselectedBRWPopulationFiniteSlices.measurable_toFinset k) (measurableSet_singleton s)
    · intro k
      exact Set.to_countable _
    · intro k p q
      let _ : MeasurableSpace (RootIndexed.StepField (Root ⊕ Root) α ℝ) :=
        RootIndexed.stepFiltration (Root := Root ⊕ Root) (α := α) (X := ℝ) k
      apply measurable_valueKey_lt
      intro r
      exact (RootIndexed.positionAtGeneration_measurable
        initialPosition id measurable_id k r.1 r.2).comp
        (RootIndexed.StepField.reindex_filtration_measurable Sum.inl k)
  exact hS

/-- The complete adapted-target trajectory field is measurable and preserves the product marginal law. -/
theorem RootIndexed.adaptedTargetTrajectoryField_measurable_law
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (target : ℕ → RootIndexed.StepField Root α ℝ → Finset (RootIndexed.TreeNode Root α))
    (htarget : ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := ℝ) n] (target n))
    (initialPosition : Root → ℝ)
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    let V := RootIndexed.adaptedTargetTrajectoryField target initialPosition id
      hselectedBRWPopulationFiniteSlices.toFinset
    Measurable V ∧ (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map V =
      RootIndexed.stepFieldLaw (Root := Root) μ := by
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
  let Q := RootIndexed.stepFieldLaw (Root := Root) μ
  let population := hselectedBRWPopulationFiniteSlices.toFinset
  let V := RootIndexed.adaptedTargetTrajectoryField target initialPosition id population
  let S := RootIndexed.adaptedTargetField target initialPosition id population
  have hS := RootIndexed.adaptedTargetField_measurable_law μ target htarget initialPosition
    selectedBRWPopulation hselectedBRWPopulationFiniteSlices
  have hV : Measurable V := by
    apply measurable_pi_iff.mpr
    intro r
    apply measurable_pi_iff.mpr
    intro u
    exact ((measurable_pi_apply u).comp (measurable_pi_apply r)).comp (hS (u.length + 1)).1
  refine ⟨hV, ?_⟩
  change P.map V = Q
  let uncurry := (MeasurableEquiv.curry Root (TreeNode α) (Step α ℝ)).symm
  have hQ : Q.map uncurry = Measure.infinitePi (fun _ : Root × TreeNode α => μ) := by
    simpa only [Q, RootIndexed.stepFieldLaw, ProbabilityTheory.BranchingProcess.offspringFieldLaw,
      uncurry] using (Measure.infinitePi_map_curry_symm
        (μ := fun (_ : Root) (_ : TreeNode α) => μ))
  apply uncurry.map_measurableEquiv_injective
  rw [hQ]
  apply Measure.eq_infinitePi
  intro s t ht
  let n := s.sup (fun p => p.2.length + 1)
  have hbox := MeasurableSet.pi s.countable_toSet (fun p hp => ht p hp)
  rw [Measure.map_map uncurry.measurable hV, Measure.map_apply (uncurry.measurable.comp hV) hbox]
  have hevent : (uncurry ∘ V) ⁻¹' Set.pi (↑s) t =
      (uncurry ∘ S n) ⁻¹' Set.pi (↑s) t := by
    ext field
    change (∀ p ∈ s, V field p.1 p.2 ∈ t p) ↔ ∀ p ∈ s, S n field p.1 p.2 ∈ t p
    have hcoord (p : Root × TreeNode α) (hp : p ∈ s) : V field p.1 p.2 = S n field p.1 p.2 :=
      RootIndexed.adaptedTargetTrajectoryField_eq_stage target initialPosition id population field n p.1 p.2
        (Nat.lt_of_succ_le (Finset.le_sup (f := fun q : Root × TreeNode α => q.2.length + 1) hp))
    exact ⟨fun h p hp => hcoord p hp ▸ h p hp, fun h p hp => (hcoord p hp).symm ▸ h p hp⟩
  rw [hevent, ← Measure.map_apply (uncurry.measurable.comp (hS n).1) hbox,
    ← Measure.map_map uncurry.measurable (hS n).1, (hS n).2, hQ]
  exact Measure.infinitePi_pi (fun _ => μ) (fun p hp => ht p hp)



/-- Assemble the consistent rank-installed stages into one field by reading
each address at the stage immediately after its mark was installed. -/
noncomputable def RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity
    {Root α Mark : Type*}
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (population : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (field : RootIndexed.StepField (Root ⊕ Root) α Mark) : RootIndexed.StepField Root α Mark :=
  RootIndexed.adaptedTargetTrajectoryField
    (fun k field => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition d id k field)
    initialPosition d population field

/-- Fixed-capacity specialization. -/
noncomputable def RootIndexed.restartedRealPositionTrajectoryField
    {Root α Mark : Type*}
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (population : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (field : RootIndexed.StepField (Root ⊕ Root) α Mark) : RootIndexed.StepField Root α Mark :=
  RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity (fun _ => N) roots initialPosition d population field

theorem RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity_eq_stage
    {Root α Mark : Type*} [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (population : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (field : RootIndexed.StepField (Root ⊕ Root) α Mark)
    (n : ℕ) (r : Root) (u : TreeNode α) (hu : u.length < n) :
    RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity capacity roots initialPosition d population field r u =
      RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition d
        population n field r u :=
  RootIndexed.adaptedTargetTrajectoryField_eq_stage
    (fun k β => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition d id k β)
    initialPosition d population field n r u hu

/-- Fixed-capacity specialization. -/
theorem RootIndexed.restartedRealPositionTrajectoryField_eq_stage
    {Root α Mark : Type*} [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (population : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (field : RootIndexed.StepField (Root ⊕ Root) α Mark)
    (n : ℕ) (r : Root) (u : TreeNode α) (hu : u.length < n) :
    RootIndexed.restartedRealPositionTrajectoryField N roots initialPosition d population field r u =
      RootIndexed.restartedRealPositionNSelectedBRWField N roots initialPosition d
        population n field r u :=
  RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity_eq_stage (fun _ => N) roots initialPosition d population field n r u hu

/-- The single field assembled from the installed stages has the product
offspring law. Every finite set of coordinates agrees with one stage. -/
theorem RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity_measurable_law
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    let V := RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity capacity roots initialPosition id
      hselectedBRWPopulationFiniteSlices.toFinset
    Measurable V ∧ (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map V =
      RootIndexed.stepFieldLaw (Root := Root) μ :=
  RootIndexed.adaptedTargetTrajectoryField_measurable_law μ
    (fun k field => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id k field)
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initialPosition id measurable_id id measurable_id)
    initialPosition selectedBRWPopulation hselectedBRWPopulationFiniteSlices

/-- Fixed-capacity specialization. -/
theorem RootIndexed.restartedRealPositionTrajectoryField_measurable_law
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    let V := RootIndexed.restartedRealPositionTrajectoryField N roots initialPosition id
      hselectedBRWPopulationFiniteSlices.toFinset
    Measurable V ∧ (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map V =
      RootIndexed.stepFieldLaw (Root := Root) μ :=
  RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity_measurable_law μ (fun _ => N) roots initialPosition selectedBRWPopulation hselectedBRWPopulationFiniteSlices

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

end
