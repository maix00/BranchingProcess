/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.SelectedPopulation
public import BranchProc.Probability.BranchingRandomWalk.Coupling.BarrierTrajectory
public import BranchProc.MeasureTheory.MeasurableSpace.Finset.Filter
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Overflow
public import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Position
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.FiniteRootCubicScale

/-!
# Forward sublevel comparison and cubic-scale shortfall

A guarded auxiliary population is coupled to the selected population. The
terminal sublevel shortfall is bounded by auxiliary shortfall and capacity overload.
-/

@[expose] public section

open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Branching
namespace BranchProc.Combinatorics.Branching.Selection.Coupling

/-- An injective spatial domination transfers every sublevel count, without requiring
that the source and target population cardinalities coincide. -/
theorem populationCloud_filter_card_le_of_sliceDominatingMap
    {Root α Mark Position Value : Type*} [AddCommMonoid Position] [LinearOrder Value]
    (φ : Position → Value) (d : Mark → Position)
    (objectWalk partnerWalk : RootIndexed.BranchingWalk Root α Mark Position)
    (objects partners : Finset (RootIndexed.TreeNode Root α))
    (hmap : Cloud.SliceDominatingMap φ
      (populationCloud d objectWalk objects) (populationCloud d partnerWalk partners) ()) :
    ∀ x : Value,
      (objects.filter fun p => φ (objectWalk.position d p.1 p.2) ≤ x).card ≤
      (partners.filter fun q => φ (partnerWalk.position d q.1 q.2) ≤ x).card := by
  classical
  intro x
  apply Finset.card_le_card_of_injOn hmap
  · intro p hp
    obtain ⟨hp,hpx⟩ := Finset.mem_filter.mp hp
    have hp' : p ∈ (populationCloud d objectWalk objects).particles () := by
      simpa only [populationCloud_particles, Finset.mem_coe] using hp
    have hm : hmap p ∈ partners := by
      simpa only [populationCloud_particles, Finset.mem_coe] using hmap.mapsTo hp'
    have hd : φ (partnerWalk.position d (hmap p).1 (hmap p).2) ≤
        φ (objectWalk.position d p.1 p.2) := by
      simpa only [populationCloud_position] using hmap.dominates p hp'
    exact Finset.mem_filter.mpr ⟨hm, hd.trans hpx⟩
  · intro p hp q hq h
    exact hmap.injOn (by simpa only [populationCloud_particles, Finset.mem_coe] using (Finset.mem_filter.mp hp).1)
      (by simpa only [populationCloud_particles, Finset.mem_coe] using (Finset.mem_filter.mp hq).1) h

end BranchProc.Combinatorics.Branching.Selection.Coupling

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.Combinatorics.Branching.Selection.Coupling
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Classical _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false


noncomputable local instance forwardNatAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ

set_option maxHeartbeats 800000 in
theorem exists_sublevel_forward_trajectory_ae
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (capacity : ℕ → ℕ) (roots A : Finset ℕ)
    (hsubroots : A ⊆ roots)
    (b : ℕ → ℝ) :
    let initial : ℕ → ℝ := fun _ => 0
    let init := RootIndexed.initialPopulation (α:=ℕ) A
    let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial b
    let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial b
    let K := RootIndexed.CausalPopulation.selectedBy init keep hf
    let P := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∃ V : RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ,
      Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
      ∀ᵐ ω ∂P, ∀ N : ℕ, (∀ n ≤ N, (K n (RootIndexed.StepField.left ω)).card ≤ capacity n) →
        ∀ n ≤ N, ∀ x : ℝ,
          ((K n (RootIndexed.StepField.left ω)).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card ≤
          ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField initial (V ω)).position id q.1 q.2 ≤ x).card := by
  dsimp only
  let initial : ℕ → ℝ := fun _ => 0
  let init := RootIndexed.initialPopulation (α:=ℕ) A
  let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial b
  let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
    (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
      (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial b
  let K := RootIndexed.CausalPopulation.selectedBy init keep hf
  have hinit : ∀ p ∈ init, p.2.length = 0 := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
    rfl
  let hk := RootIndexed.locallyFinitePositionSublevel_adapted (α:=ℕ) initial b
  let Q0 := RootIndexed.CausalPopulation.ofPredicate init hinit keep hf hk
  have hQ0 := RootIndexed.CausalPopulation.ofPredicate_finiteSlices init hinit keep hf hk
  let left : RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ :=
    RootIndexed.StepField.left
  have hleft : ∀ n, @Measurable
      (RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ) (RootIndexed.StepField ℕ ℕ ℝ)
      (RootIndexed.stepFiltration (Root := ℕ ⊕ ℕ) (α := ℕ) (X := ℝ) n)
      (RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := ℝ) n) left :=
    fun n => RootIndexed.StepField.reindex_filtration_measurable Sum.inl n
  let Q := Q0.pullback left hleft rfl
  let hQ := hQ0.pullback left hleft rfl
  let P := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
  have hleftM : Measurable left := measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)
  have hleftLaw : P.map left = RootIndexed.stepFieldLaw (Root := ℕ) μ :=
    RootIndexed.stepFieldLaw_reindex μ Sum.inl Sum.inl_injective
  have hK (n : ℕ) (ω : RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ) :
      hQ.toFinset n ω = K n (left ω) := by
    ext p
    rw [hQ.mem_toFinset]
    rfl
  have hinitial : ∀ field, Cloud.SliceDominatingMap id
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initial (left field))
        (hQ.toFinset 0 field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity capacity roots
          initial id hQ.toFinset 0 field)) () := by
    intro field
    rw [hK]
    have hz : K 0 (left field) = init := rfl
    rw [hz]
    simpa [RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity,
      RootIndexed.selectedPopulationTotalizedWithCapacity, init] using
      (RootIndexed.initialPopulationSliceDominatingMap_of_subset
        (α := ℕ) (Mark := ℝ) id id initial A roots hsubroots (left field)
        (RootIndexed.StepField.right field))
  have hlf := hb.ae_isLeftLocallyFinite
  have hadm := @RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite ℕ ℕ _ _ forwardNatAddressOrder.toDecidableEq forwardNatAddressOrder μ _ hlf capacity roots initial
  have hc := @RootIndexed.restartedRealPositionComparisonWithCapacityThroughHorizon_ae ℕ ℕ _ _ _ forwardNatAddressOrder
    μ _ capacity roots initial hadm
    Q hQ hinitial
  dsimp only at hc
  obtain ⟨hm,hlaw,hleftlaw,hae⟩ := hc
  refine ⟨_,hm,hlaw,hleftlaw,?_⟩
  filter_upwards [hae] with ω hω
  intro N hcap n hn x
  have hc : ∀ k < n, (hQ.toFinset (k+1) ω).card ≤ capacity (k+1) := by
    intro k hk
    rw [hK]
    exact hcap _ (Nat.succ_le_of_lt (hk.trans_le hn))
  obtain ⟨⟨hmap⟩,_⟩ := hω n hc
  have h := Combinatorics.Branching.Selection.Coupling.populationCloud_filter_card_le_of_sliceDominatingMap
    id id _ _ _ _ hmap x
  rw [hK] at h
  convert h using 1 <;> congr
  all_goals apply Subsingleton.elim

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc.Combinatorics.Branching
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Classical _root_.ENNReal

/-- Transfer a terminal particle-count shortfall under a one-sided coupling,
paying separately for the capacity-overload event. -/
theorem measure_shortfall_le_of_coupled_sublevelCount
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E) (V L : Ω → E)
    (hV : Measurable V) (hL : Measurable L)
    (hVlaw : P.map V = Q) (hLlaw : P.map L = Q)
    (C : Set E) (hC : MeasurableSet C)
    (aux selected : E → ℕ) (haux : Measurable aux) (hselected : Measurable selected)
    (m : ℕ)
    (hc : ∀ᵐ ω ∂P, L ω ∉ C → aux (L ω) ≤ selected (V ω)) :
    Q {ω | selected ω < m} ≤ Q C + Q {ω | aux ω < m} := by
  have hS : MeasurableSet {ω | selected ω < m} := measurableSet_lt hselected measurable_const
  have hA : MeasurableSet {ω | aux ω < m} := measurableSet_lt haux measurable_const
  rw [← hVlaw, Measure.map_apply hV hS, hVlaw]
  calc
    P (V ⁻¹' {ω | selected ω < m}) ≤
        P ((L ⁻¹' C) ∪ (L ⁻¹' {ω | aux ω < m})) := by
      apply measure_mono_ae
      filter_upwards [hc] with ω hω hbad
      by_cases h : L ω ∈ C
      · exact Or.inl h
      · exact Or.inr ((hω h).trans_lt hbad)
    _ ≤ P (L ⁻¹' C) + P (L ⁻¹' {ω | aux ω < m}) := measure_union_le _ _
    _ = Q C + Q {ω | aux ω < m} := by
      rw [← Measure.map_apply hL hC, ← Measure.map_apply hL hA, hLlaw]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Classical _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

attribute [local instance] forwardNatAddressOrder

set_option maxHeartbeats 1000000 in
theorem measure_selectedSublevel_shortfall_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (capacity : ℕ → ℕ) (roots A : Finset ℕ) (hsubroots : A ⊆ roots)
    (b : ℕ → ℝ) (N m : ℕ) (x : ℝ) :
    let initial : ℕ → ℝ := fun _ => 0
    let init := RootIndexed.initialPopulation (α:=ℕ) A
    let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial b
    let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial b
    let K := RootIndexed.CausalPopulation.selectedBy init keep hf
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    Q {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id N ω).filter
      fun q => (RootIndexed.BranchingWalk.ofStepField initial ω).position id q.1 q.2 ≤ x).card < m} ≤
    Q {ω | ∃ n ≤ N, capacity n < (K n ω).card} +
      Q {ω | ((K N ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial ω).position id q.1 q.2 ≤ x).card < m} := by
  dsimp only
  let initial : ℕ → ℝ := fun _ => 0
  let init := RootIndexed.initialPopulation (α:=ℕ) A
  let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial b
  let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
    (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
      (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial b
  let K := RootIndexed.CausalPopulation.selectedBy init keep hf
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let P := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
  let C : Set (RootIndexed.StepField ℕ ℕ ℝ) := {ω | ∃ n ≤ N, capacity n < (K n ω).card}
  let test := fun (ω : RootIndexed.StepField ℕ ℕ ℝ) (q : RootIndexed.TreeNode ℕ ℕ) =>
    (RootIndexed.BranchingWalk.ofStepField initial ω).position id q.1 q.2 ≤ x
  let S := RootIndexed.selectedPopulationTotalizedWithCapacity (α:=ℕ) capacity roots initial id id N
  have hinit : ∀ p ∈ init, p.2.length = 0 := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
    rfl
  let hk := RootIndexed.locallyFinitePositionSublevel_adapted (α:=ℕ) initial b
  let Q0 := RootIndexed.CausalPopulation.ofPredicate init hinit keep hf hk
  have hQ0 := RootIndexed.CausalPopulation.ofPredicate_finiteSlices init hinit keep hf hk
  have heq (n : ℕ) : hQ0.toFinset n = K n := by
    funext ω
    ext q
    rw [hQ0.mem_toFinset]
    rfl
  have hKm (n : ℕ) : Measurable (K n) := by
    rw [← heq n]
    exact (hQ0.measurable_toFinset n).mono (RootIndexed.stepFiltration.le n) le_rfl
  have hC : MeasurableSet C := by
    rw [show C = ⋃ n : Fin (N+1), {ω | capacity n < (K n ω).card} by
      ext ω
      simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨n,hn,hh⟩
        exact ⟨⟨n,by omega⟩,hh⟩
      · rintro ⟨n,hn⟩
        exact ⟨n,by omega,hn⟩]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const ((measurable_of_countable Finset.card).comp (hKm n))
  have htest (q : RootIndexed.TreeNode ℕ ℕ) : Measurable (fun ω => test ω q) := by
    apply measurableSet_setOfPred.mp
    exact measurableSet_le ((RootIndexed.position_measurable initial id measurable_id q.1 q.2).mono
      (RootIndexed.stepFiltration.le q.2.length) le_rfl) measurable_const
  have hSm : Measurable S :=
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id N).mono
      (RootIndexed.stepFiltration.le N) le_rfl
  have haux : Measurable (fun ω => ((K N ω).filter (test ω)).card) :=
    (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter (hKm N) test htest)
  have hselected : Measurable (fun ω => ((S ω).filter (test ω)).card) :=
    (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter hSm test htest)
  obtain ⟨V,hV,hVlaw,hLlaw,hcompare⟩ := exists_sublevel_forward_trajectory_ae μ hb capacity roots A hsubroots b
  let L : RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ :=
    RootIndexed.StepField.left
  have hL : Measurable L := measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl r)
  refine measure_shortfall_le_of_coupled_sublevelCount P Q V L hV hL hVlaw hLlaw C hC
    _ _ haux hselected m ?_
  filter_upwards [hcompare] with ω hω hn
  apply hω N (fun n hn' => Nat.le_of_not_gt fun h => hn ⟨n,hn',h⟩) N le_rfl x


open BranchProc.Combinatorics.Branching.Selection.Coupling

set_option maxHeartbeats 2000000 in
/-- A spatially dominating embedding at the origin and pointwise larger capacity
give a rank-installed coupling of complete variable-capacity trajectories. -/
theorem exists_selected_capacity_trajectory_comparison
    {Root : Type*} [Countable Root] [DecidableEq Root]
    [MeasurableSpace (RootIndexed.TreeNode Root ℕ)] [Countable (RootIndexed.TreeNode Root ℕ)]
    [treeOrder : LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (C D : ℕ → ℕ) (A B : Finset Root) (initial : Root → ℝ)
    (f : Root → Root) (hmap : Set.MapsTo f (↑A : Set Root) B)
    (hinj : Set.InjOn f (↑A : Set Root))
    (hpos : ∀ r ∈ A, initial (f r) ≤ initial r)
    (hA : A.card ≤ C 0) (hC : ∀ n, C n ≤ D n) :
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    ∃ V : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ,
      Measurable V ∧ P.map V = Q ∧ P.map RootIndexed.StepField.left = Q ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x : ℝ,
        ((RootIndexed.selectedPopulationTotalizedWithCapacity C A initial id id n
            (RootIndexed.StepField.left ω)).filter fun q =>
          RootIndexed.position initial id (RootIndexed.StepField.left ω) q.1 q.2 ≤ x).card ≤
        ((RootIndexed.selectedPopulationTotalizedWithCapacity D B initial id id n
            (V ω)).filter fun q =>
          RootIndexed.position initial id (V ω) q.1 q.2 ≤ x).card := by
  dsimp only
  let S := RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
    (Root := Root) (α := ℕ) (Mark := ℝ) (Position := ℝ) (Value := ℝ)
    C A initial id measurable_id id measurable_id
  let hS := RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
    (Root := Root) (α := ℕ) (Mark := ℝ) (Position := ℝ) (Value := ℝ)
    C A initial id measurable_id id measurable_id
  have hS' (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      hS.toFinset n ω = RootIndexed.selectedPopulationTotalizedWithCapacity C A initial id id n
        (RootIndexed.StepField.left ω) := by
    apply Finset.coe_injective
    rw [RootIndexed.CausalPopulation.FiniteSlices.coe_toFinset]
    rfl
  have hinitial : ∀ ω, Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω))
        (hS.toFinset 0 ω))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω))
        (RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity D B
          initial id hS.toFinset 0 ω)) () := by
    intro ω
    rw [hS']
    change Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω))
        (RootIndexed.initialPopulation (α:=ℕ) A))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω))
        (RootIndexed.initialPopulation (α:=ℕ) B)) ()
    refine {toFun := fun p => (f p.1,p.2),mapsTo := ?_,injOn := ?_,dominates := ?_}
    · intro p hp
      change p ∈ RootIndexed.initialPopulation (α:=ℕ) A at hp
      obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      exact RootIndexed.mem_initialPopulation_iff.mpr ⟨f r,hmap hr,rfl⟩
    · intro p hp q hq hpq
      change p ∈ RootIndexed.initialPopulation (α:=ℕ) A at hp
      change q ∈ RootIndexed.initialPopulation (α:=ℕ) A at hq
      obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      obtain ⟨s,hs,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hq
      have hrs := hinj hr hs (congrArg Prod.fst hpq)
      rw [hrs]
    · intro p hp
      change p ∈ RootIndexed.initialPopulation (α:=ℕ) A at hp
      obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
      change RootIndexed.position initial id (RootIndexed.StepField.right ω) (f r) [] ≤
        RootIndexed.position initial id (RootIndexed.StepField.left ω) r []
      simpa [RootIndexed.position] using hpos r hr
  have hadm := @RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite Root ℕ _ _ treeOrder.toDecidableEq treeOrder
    μ _ hb.ae_isLeftLocallyFinite D B initial
  have hcomp := @RootIndexed.restartedRealPositionComparisonWithCapacityThroughHorizon_ae Root ℕ _ _ _ treeOrder μ _ D B initial
    hadm S hS hinitial
  obtain ⟨hm,hlaw,hleft,hcomp⟩ := hcomp
  refine ⟨_,hm,hlaw,hleft,?_⟩
  filter_upwards [hcomp] with ω hω
  intro n x
  have hv := hω n fun k hk => by
    rw [hS']
    exact (RootIndexed.selectedPopulationTotalizedWithCapacity_card_le C A initial id id hA (k+1) (RootIndexed.StepField.left ω)).trans (hC _)
  obtain ⟨M⟩ := hv.1
  have h := populationCloud_filter_card_le_of_sliceDominatingMap id id _ _ _ _ M x
  convert h using 1 <;> simp only [hS',id_eq] <;> congr <;> apply Subsingleton.elim

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
namespace BranchProc
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path
open scoped _root_.Topology _root_.ENNReal
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

namespace ProbabilityTheory.BranchingRandomWalk.Coupling
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open scoped _root_.Classical
attribute [local instance] forwardNatAddressOrder
theorem exists_eventually_measure_selectedSublevel_shortfall_le_at_cubic_scale
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization (⟨id,measurable_id⟩ : Potential ℝ) μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (h : C(unitInterval, ℝ)) (hh : ∀ t, 0 < h t)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < h 0 / 2) :
    ∃ upper : C(unitInterval,ℝ),
      (∀ t : unitInterval, upper t = -h 0 + ε + h t +
        Real.pi^2/2 * (∫ s in (0:ℝ)..(t:ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) *
          (∫ x, x^2 ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ)) ∧
      ∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let m := ⌊Real.exp (a*(h 0-2*ε))⌋₊
        let threshold := fun k : ℕ => a*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))
        let init := RootIndexed.initialPopulation (α:=ℕ) (Finset.range m)
        let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
        let hf := @RootIndexed.locallyFinitePositionSublevel_finite (ℕ) ℕ
          (@instDecidableEqProd (ℕ) (TreeNode ℕ) (Classical.decEq (ℕ))
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold

        let capacity := fun k : ℕ => ⌊Real.exp (a*h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
        let K := RootIndexed.CausalPopulation.selectedBy init keep hf
        let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
        ∀ (roots : Finset ℕ), Finset.range m ⊆ roots → ∀ (j : ℕ) (x : ℝ),
        Q {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots (fun _ => 0) id id n ω).filter
          fun q => (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ x).card < j} ≤
          ((2*n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(-ε/2))) +
          Q {ω | ((K n ω).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ x).card < j} := by
  obtain ⟨upper,hu,hover⟩ :=
    RootIndexed.CausalPopulation.exists_eventually_measure_finsetRootPositionSublevelCapacityOverload_le_exp_at_cubic_scale
      μ hboundary hcenter hvar hEscape h hh hε hεh
  refine ⟨upper,hu,?_⟩
  filter_upwards [hover] with n hn
  dsimp only at hn ⊢
  intro roots hr j x
  refine (measure_selectedSublevel_shortfall_le μ hboundary _ roots _ hr
    (fun k : ℕ => (n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))) n j x).trans ?_
  exact add_le_add hn le_rfl

end ProbabilityTheory.BranchingRandomWalk.Coupling
end BranchProc
