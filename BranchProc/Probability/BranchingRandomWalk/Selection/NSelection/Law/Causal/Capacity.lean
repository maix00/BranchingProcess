/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.SelectedPopulation
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Overflow
import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Position

namespace BranchProc

/-!
# Coupling first-N selection at different capacities

## Public declarations

- `RootIndexed.populationCouplingThroughHorizon_of_ae_selectedRepresentation`: transfer to any populations with an almost-sure adapted first-N representation.

- `RootIndexed.selectedPopulationWithAdaptedCapacityCouplingThroughHorizon_ae`: Coupling of two adapted capacity schedules on every horizon where they are ordered.

- `RootIndexed.selectedPopulationWithCapacityCoupling_of_le_const_ae`: a deterministic
  varying capacity bounded by a fixed upper capacity admits the same trajectory coupling.

- `RootIndexed.selectedPopulationCoupling_of_capacity_le_ae`: if
  $N_1\le N_2$, $N_2>0$, and the first initial cloud embeds into the
  second with positions ordered downwards, both prescribed offspring
  fields have the product marginal law and almost surely the ordered
  embeddings and the minimum order persist at every generation. The first root set has at
  most $N_2$ roots.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- Coupling for two adapted capacity schedules. Domination persists on every finite horizon
on which the realized capacities are ordered. -/
theorem RootIndexed.selectedPopulationWithAdaptedCapacityCouplingThroughHorizon_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hleftFinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (capacity capacity₂ : ℕ → RootIndexed.StepField Root α ℝ → ℕ)
    (hcapacity : ∀ n, Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := ℝ) n] (capacity n))
    (hcapacity₂ : ∀ n, Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := ℝ) n] (capacity₂ n))
    (roots₁ roots₂ : Finset Root)
    (initialPosition : Root → ℝ)
    (matchRoot : Root → Root)
    (hmatchRoot : Set.MapsTo matchRoot (↑roots₁ : Set Root) ↑roots₂)
    (hinjective : Set.InjOn matchRoot (↑roots₁ : Set Root))
    (horder : ∀ r ∈ roots₁, initialPosition (matchRoot r) ≤ initialPosition r) :
    let selected₁ := fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
      (fun k => capacity k (RootIndexed.StepField.left field)) roots₁ initialPosition id id n (RootIndexed.StepField.left field)
    let target := fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
      (fun k => capacity₂ k field) roots₂ initialPosition id id n field
    let V := RootIndexed.adaptedTargetTrajectoryField target initialPosition id selected₁
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
    ∀ᵐ field ∂P, ∀ n : ℕ,
      (∀ k < n, capacity (k + 1) (RootIndexed.StepField.left field) ≤ capacity₂ (k + 1) (V field)) →
      let walk₁ := RootIndexed.BranchingWalk.ofStepField initialPosition
        (RootIndexed.StepField.left field)
      let walk₂ := RootIndexed.BranchingWalk.ofStepField initialPosition (V field)
      let selected₂ := target n (V field)
      Nonempty (Cloud.SliceDominatingMap id
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₁ (selected₁ n field))
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₂ selected₂) ()) ∧
      selected₂.inf (fun q => ((walk₂.position id q.1 q.2 : ℝ) : WithTop ℝ)) ≤
        (selected₁ n field).inf (fun p => ((walk₁.position id p.1 p.2 : ℝ) : WithTop ℝ)) := by
  dsimp only
  let population := RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation
    (Root := Root) (α := α) capacity hcapacity roots₁ initialPosition id measurable_id id measurable_id
  let finiteSlices := RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation_finiteSlices
    (Root := Root) (α := α) capacity hcapacity roots₁ initialPosition id measurable_id id measurable_id
  have hslices : finiteSlices.toFinset =
      fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
        (fun k => capacity k (RootIndexed.StepField.left field)) roots₁ initialPosition id id n (RootIndexed.StepField.left field) := by
    funext n field
    apply Finset.coe_injective
    rw [RootIndexed.CausalPopulation.FiniteSlices.coe_toFinset]
    rfl
  have hinit : ∀ field, Cloud.SliceDominatingMap id
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.left field)) (finiteSlices.toFinset 0 field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.right field))
        (RootIndexed.selectedPopulationTotalizedWithCapacity (fun k => capacity₂ k (RootIndexed.StepField.right field)) roots₂
          initialPosition id id 0 (RootIndexed.StepField.right field))) () := by
    intro field
    rw [hslices]
    simp only [RootIndexed.selectedPopulationTotalizedWithCapacity]
    refine ⟨fun p => (matchRoot p.1, []), ?_, ?_, ?_⟩
    · intro p hp
      change p ∈ RootIndexed.initialPopulation roots₁ at hp
      obtain ⟨r, hr, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      exact RootIndexed.mem_initialPopulation_iff.mpr ⟨matchRoot r, hmatchRoot hr, rfl⟩
    · intro p hp q hq heq
      change p ∈ RootIndexed.initialPopulation roots₁ at hp
      change q ∈ RootIndexed.initialPopulation roots₁ at hq
      obtain ⟨r, hr, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      obtain ⟨s, hs, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hq
      exact congrArg (fun t => (t, [])) (hinjective hr hs (congrArg Prod.fst heq))
    · intro p hp
      change p ∈ RootIndexed.initialPopulation roots₁ at hp
      obtain ⟨r, hr, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      change RootIndexed.position initialPosition id (RootIndexed.StepField.right field)
          (matchRoot r) [] ≤
        RootIndexed.position initialPosition id (RootIndexed.StepField.left field) r []
      simpa [RootIndexed.position] using horder r hr
  have hcard (n : ℕ) (field : RootIndexed.StepField (Root ⊕ Root) α ℝ) :
      (finiteSlices.toFinset (n + 1) field).card ≤ capacity (n + 1) (RootIndexed.StepField.left field) := by
    rw [hslices]
    change (RootIndexed.selectedPopulationTotalizedWithCapacity
      (fun k => capacity k (RootIndexed.StepField.left field)) roots₁
      initialPosition id id (n + 1) (RootIndexed.StepField.left field)).card ≤ _
    rw [RootIndexed.selectedPopulationTotalizedWithCapacity]
    exact Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_card_le _ _ _ _
  obtain ⟨hm, hlaw, hleft, hcompare⟩ :=
    RootIndexed.adaptedTargetComparisonThroughHorizon_ae
      μ (fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
        (fun k => capacity₂ k field) roots₂ initialPosition id id n field)
      (RootIndexed.selectedPopulationTotalizedWithAdaptedCapacity_adapted
        capacity₂ hcapacity₂ roots₂ initialPosition id measurable_id id measurable_id)
      (fun k β q hq => RootIndexed.selectedPopulationTotalizedWithCapacity_depth
        (fun j => capacity₂ j β) roots₂ initialPosition id id k β q hq)
      capacity₂ hcapacity₂ initialPosition
      (RootIndexed.selectedPopulationTotalizedWithAdaptedCapacity_succ_spec_ae_of_leftLocallyFinite
        μ hleftFinite capacity₂ roots₂ initialPosition)
      population finiteSlices hinit
  refine ⟨?_, ?_, hleft, ?_⟩
  · simpa only [hslices] using hm
  · simpa only [hslices] using hlaw
  filter_upwards [hcompare] with field hfield
  intro n hle
  have hbound : ∀ k < n, (finiteSlices.toFinset (k + 1) field).card ≤
      capacity₂ (k + 1) (RootIndexed.adaptedTargetTrajectoryField
        (fun j β => RootIndexed.selectedPopulationTotalizedWithCapacity
          (fun l => capacity₂ l β) roots₂ initialPosition id id j β)
        initialPosition id finiteSlices.toFinset field) := by
    intro k hk
    apply (hcard k field).trans
    simpa only [hslices] using hle k hk
  simpa only [hslices] using hfield n hbound

/-- Transfer the adapted capacity coupling to populations admitting an almost-sure first-N representation. -/
theorem RootIndexed.populationCouplingThroughHorizon_of_ae_selectedRepresentation
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hleftFinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (capacity capacity₂ : ℕ → RootIndexed.StepField Root α ℝ → ℕ)
    (hcapacity : ∀ n, Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := ℝ) n] (capacity n))
    (hcapacity₂ : ∀ n, Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := ℝ) n] (capacity₂ n))
    (roots₁ roots₂ : Finset Root)
    (initialPosition : Root → ℝ)
    (population₁ population₂ : ℕ → RootIndexed.StepField Root α ℝ → Finset (RootIndexed.TreeNode Root α))
    (hrep₁ : ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ n,
      population₁ n field = RootIndexed.selectedPopulationTotalizedWithCapacity
        (fun k => capacity k field) roots₁ initialPosition id id n field)
    (hrep₂ : ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ n,
      population₂ n field = RootIndexed.selectedPopulationTotalizedWithCapacity
        (fun k => capacity₂ k field) roots₂ initialPosition id id n field)
    (matchRoot : Root → Root)
    (hmatchRoot : Set.MapsTo matchRoot (↑roots₁ : Set Root) ↑roots₂)
    (hinjective : Set.InjOn matchRoot (↑roots₁ : Set Root))
    (horder : ∀ r ∈ roots₁, initialPosition (matchRoot r) ≤ initialPosition r) :
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    ∃ V : RootIndexed.StepField (Root ⊕ Root) α ℝ → RootIndexed.StepField Root α ℝ,
      Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
      ∀ᵐ field ∂P, ∀ n : ℕ,
        (∀ k < n, capacity (k + 1) (RootIndexed.StepField.left field) ≤ capacity₂ (k + 1) (V field)) →
        let walk₁ := RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.left field)
        let walk₂ := RootIndexed.BranchingWalk.ofStepField initialPosition (V field)
        let selected₁ := population₁ n (RootIndexed.StepField.left field)
        let selected₂ := population₂ n (V field)
        Nonempty (Cloud.SliceDominatingMap id
          (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₁ selected₁)
          (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₂ selected₂) ()) ∧
        selected₂.inf (fun q => ((walk₂.position id q.1 q.2 : ℝ) : WithTop ℝ)) ≤
          selected₁.inf (fun p => ((walk₁.position id p.1 p.2 : ℝ) : WithTop ℝ)) := by
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
  let Q := RootIndexed.stepFieldLaw (Root := Root) μ
  let selected₁ := fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
    (fun k => capacity k (RootIndexed.StepField.left field)) roots₁ initialPosition id id n (RootIndexed.StepField.left field)
  let target := fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
    (fun k => capacity₂ k field) roots₂ initialPosition id id n field
  let V := RootIndexed.adaptedTargetTrajectoryField target initialPosition id selected₁
  obtain ⟨hm, hmap, hleft, hc⟩ := RootIndexed.selectedPopulationWithAdaptedCapacityCouplingThroughHorizon_ae
    μ hleftFinite capacity capacity₂ hcapacity hcapacity₂ roots₁ roots₂ initialPosition
    matchRoot hmatchRoot hinjective horder
  change Measurable V at hm
  change P.map V = Q at hmap
  change P.map RootIndexed.StepField.left = Q at hleft
  have hlm : Measurable (RootIndexed.StepField.left : RootIndexed.StepField (Root ⊕ Root) α ℝ →
      RootIndexed.StepField Root α ℝ) := by
    exact measurable_pi_iff.mpr (fun r => measurable_pi_apply (Sum.inl r))
  have ha₁ := ae_of_ae_map hlm.aemeasurable (by rw [hleft]; exact hrep₁)
  have ha₂ := ae_of_ae_map hm.aemeasurable (by rw [hmap]; exact hrep₂)
  refine ⟨V, hm, hmap, hleft, ?_⟩
  filter_upwards [hc, ha₁, ha₂] with field hgood h₁ h₂
  intro n hn
  rw [h₁ n, h₂ n]
  exact hgood n hn

/-- Coupling for two deterministic capacity schedules, ordered at each generation. -/
theorem RootIndexed.selectedPopulationWithCapacityCoupling_of_le_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hleftFinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (capacity capacity₂ : ℕ → ℕ)
    (hcapacity : ∀ n, capacity n ≤ capacity₂ n)
    (roots₁ roots₂ : Finset Root)
    (initialPosition : Root → ℝ)
    (matchRoot : Root → Root)
    (hmatchRoot : Set.MapsTo matchRoot (↑roots₁ : Set Root) ↑roots₂)
    (hinjective : Set.InjOn matchRoot (↑roots₁ : Set Root))
    (horder : ∀ r ∈ roots₁, initialPosition (matchRoot r) ≤ initialPosition r) :
    let selected₁ := fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
      capacity roots₁ initialPosition id id n (RootIndexed.StepField.left field)
    let V := RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity
      capacity₂ roots₂ initialPosition id selected₁
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
    ∀ᵐ field ∂P, ∀ n : ℕ,
      let walk₁ := RootIndexed.BranchingWalk.ofStepField initialPosition
        (RootIndexed.StepField.left field)
      let walk₂ := RootIndexed.BranchingWalk.ofStepField initialPosition (V field)
      let selected₂ := RootIndexed.selectedPopulationTotalizedWithCapacity capacity₂ roots₂
        initialPosition id id n (V field)
      Nonempty (Cloud.SliceDominatingMap id
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₁ (selected₁ n field))
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₂ selected₂) ()) ∧
      selected₂.inf (fun q => ((walk₂.position id q.1 q.2 : ℝ) : WithTop ℝ)) ≤
        (selected₁ n field).inf (fun p => ((walk₁.position id p.1 p.2 : ℝ) : WithTop ℝ)) := by
  dsimp only
  let population := RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
    (Root := Root) (α := α) capacity roots₁ initialPosition id measurable_id id measurable_id
  let finiteSlices := RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
    (Root := Root) (α := α) capacity roots₁ initialPosition id measurable_id id measurable_id
  have hslices : finiteSlices.toFinset =
      fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
        capacity roots₁ initialPosition id id n (RootIndexed.StepField.left field) := by
    funext n field
    apply Finset.coe_injective
    rw [RootIndexed.CausalPopulation.FiniteSlices.coe_toFinset]
    rfl
  have hinit : ∀ field, Cloud.SliceDominatingMap id
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.left field)) (finiteSlices.toFinset 0 field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity capacity₂ roots₂
          initialPosition id finiteSlices.toFinset 0 field)) () := by
    intro field
    rw [hslices]
    simp only [RootIndexed.selectedPopulationTotalizedWithCapacity,
      RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity]
    refine ⟨fun p => (matchRoot p.1, []), ?_, ?_, ?_⟩
    · intro p hp
      change p ∈ RootIndexed.initialPopulation roots₁ at hp
      obtain ⟨r, hr, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      exact RootIndexed.mem_initialPopulation_iff.mpr ⟨matchRoot r, hmatchRoot hr, rfl⟩
    · intro p hp q hq heq
      change p ∈ RootIndexed.initialPopulation roots₁ at hp
      change q ∈ RootIndexed.initialPopulation roots₁ at hq
      obtain ⟨r, hr, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      obtain ⟨s, hs, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hq
      exact congrArg (fun t => (t, [])) (hinjective hr hs (congrArg Prod.fst heq))
    · intro p hp
      change p ∈ RootIndexed.initialPopulation roots₁ at hp
      obtain ⟨r, hr, rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      change RootIndexed.position initialPosition id (RootIndexed.StepField.right field)
          (matchRoot r) [] ≤
        RootIndexed.position initialPosition id (RootIndexed.StepField.left field) r []
      simpa [RootIndexed.position] using horder r hr
  have hcard (n : ℕ) (field : RootIndexed.StepField (Root ⊕ Root) α ℝ) :
      (finiteSlices.toFinset (n + 1) field).card ≤ capacity₂ (n + 1) := by
    rw [hslices]
    change (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots₁
      initialPosition id id (n + 1) (RootIndexed.StepField.left field)).card ≤ _
    rw [RootIndexed.selectedPopulationTotalizedWithCapacity]
    exact (Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_card_le
      (capacity (n + 1)) _ _ _).trans (hcapacity (n + 1))
  obtain ⟨hm, hlaw, hleft, hcompare⟩ :=
    RootIndexed.restartedRealPositionComparisonWithCapacity_ae
      μ capacity₂ roots₂ initialPosition
      (RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite
        μ hleftFinite capacity₂ roots₂ initialPosition)
      population finiteSlices hinit hcard
  refine ⟨?_, ?_, hleft, ?_⟩
  · simpa only [hslices] using hm
  · simpa only [hslices] using hlaw
  simpa only [hslices] using hcompare

/-- Fixed upper-capacity specialization. -/
theorem RootIndexed.selectedPopulationWithCapacityCoupling_of_le_const_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hleftFinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (capacity : ℕ → ℕ) (N₂ : ℕ) (_hN₂ : 0 < N₂)
    (hcapacity : ∀ n, capacity n ≤ N₂)
    (roots₁ roots₂ : Finset Root) (_hroots : roots₁.card ≤ N₂)
    (initialPosition : Root → ℝ)
    (matchRoot : Root → Root)
    (hmatchRoot : Set.MapsTo matchRoot (↑roots₁ : Set Root) ↑roots₂)
    (hinjective : Set.InjOn matchRoot (↑roots₁ : Set Root))
    (horder : ∀ r ∈ roots₁, initialPosition (matchRoot r) ≤ initialPosition r) :
    let selected₁ := fun n field => RootIndexed.selectedPopulationTotalizedWithCapacity
      capacity roots₁ initialPosition id id n (RootIndexed.StepField.left field)
    let V := RootIndexed.restartedRealPositionTrajectoryField
      N₂ roots₂ initialPosition id selected₁
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
    ∀ᵐ field ∂P, ∀ n : ℕ,
      let walk₁ := RootIndexed.BranchingWalk.ofStepField initialPosition
        (RootIndexed.StepField.left field)
      let walk₂ := RootIndexed.BranchingWalk.ofStepField initialPosition (V field)
      let selected₂ := RootIndexed.selectedPopulationTotalized N₂ roots₂
        initialPosition id id n (V field)
      Nonempty (Cloud.SliceDominatingMap id
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₁ (selected₁ n field))
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₂ selected₂) ()) ∧
      selected₂.inf (fun q => ((walk₂.position id q.1 q.2 : ℝ) : WithTop ℝ)) ≤
        (selected₁ n field).inf (fun p => ((walk₁.position id p.1 p.2 : ℝ) : WithTop ℝ)) := by
  exact RootIndexed.selectedPopulationWithCapacityCoupling_of_le_ae
    μ hleftFinite capacity (fun _ => N₂) hcapacity
    roots₁ roots₂ initialPosition matchRoot hmatchRoot hinjective horder

/-- The deterministic-initial-configuration comparison of Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*
(Fudan University, 2026), Chapter 3, Lemma 3.9 and Corollary 3.10.
The initial positions use a common label space and may be assigned
independently on disjoint root sets. The same installed field is used for
the whole trajectory. -/
theorem RootIndexed.selectedPopulationCoupling_of_capacity_le_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hleftFinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (N₁ N₂ : ℕ) (hN₂ : 0 < N₂) (hcapacity : N₁ ≤ N₂)
    (roots₁ roots₂ : Finset Root) (hroots : roots₁.card ≤ N₂)
    (initialPosition : Root → ℝ)
    (matchRoot : Root → Root)
    (hmatchRoot : Set.MapsTo matchRoot (↑roots₁ : Set Root) ↑roots₂)
    (hinjective : Set.InjOn matchRoot (↑roots₁ : Set Root))
    (horder : ∀ r ∈ roots₁, initialPosition (matchRoot r) ≤ initialPosition r) :
    let selected₁ := fun n field => RootIndexed.selectedPopulationTotalized
      N₁ roots₁ initialPosition id id n (RootIndexed.StepField.left field)
    let V := RootIndexed.restartedRealPositionTrajectoryField
      N₂ roots₂ initialPosition id selected₁
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
    ∀ᵐ field ∂P, ∀ n : ℕ,
      let walk₁ := RootIndexed.BranchingWalk.ofStepField initialPosition
        (RootIndexed.StepField.left field)
      let walk₂ := RootIndexed.BranchingWalk.ofStepField initialPosition (V field)
      let selected₂ := RootIndexed.selectedPopulationTotalized N₂ roots₂
        initialPosition id id n (V field)
      Nonempty (Cloud.SliceDominatingMap id
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₁ (selected₁ n field))
        (Combinatorics.Branching.Selection.Coupling.populationCloud id walk₂ selected₂) ()) ∧
      selected₂.inf (fun q => ((walk₂.position id q.1 q.2 : ℝ) : WithTop ℝ)) ≤
        (selected₁ n field).inf (fun p => ((walk₁.position id p.1 p.2 : ℝ) : WithTop ℝ)) :=
  RootIndexed.selectedPopulationWithCapacityCoupling_of_le_const_ae
    μ hleftFinite (fun _ => N₁) N₂ hN₂ (fun _ => hcapacity)
    roots₁ roots₂ hroots initialPosition matchRoot hmatchRoot hinjective horder

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

end
