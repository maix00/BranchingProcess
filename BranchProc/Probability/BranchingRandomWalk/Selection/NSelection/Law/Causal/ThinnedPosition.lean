/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.TerminalGrowth
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Overflow
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.AddressFiltration.GenerationDecomposition
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Basic
public import BranchProc.Probability.BranchingRandomWalk.Coupling.BarrierStep

/-!
# Position and comparison for finite-slot restricted offspring processes

## Public declarations

* `thinnedSelectedPopulation_position_le`: With starting positions ≤ b and retained increments ≤ M, all selected positions at time n are ≤ b+Mn.
* `thinnedSelectedPopulation_position_eq`: On retained addresses, thinned and raw path positions agree.
* `thinnedSelectedCausalPopulation`: The finite selected thinned population as a causal population on the raw step field.
* `thinnedSelectedCausalPopulation_finiteSlices`: Each thinned causal population slice is finite.
* `thinnedSelectedCausalPopulation_toFinset`: Its finite slice equals the actual thinned selected population.
* `exists_thinnedSelectedPopulation_coupling`: The original selected law admits a coupling dominating the thinned process in the reflected position order.
* `measure_selectedPopulation_terminal_position_gt`: Under the capacity envelope, the probability of a terminal position > b+Mk is bounded by the thinned underfill estimate.
* `stageRestrictedSelectedPopulation_position_eq`: Raw and stage-restricted paths coincide on selected surviving addresses.
* `stageRestrictedSelectedCausalPopulation`: Selected process with generation-dependent offspring restrictions, as a causal population on the original field.
* `stageRestrictedSelectedCausalPopulation_finiteSlices`: Its slices are finite.
* `stageRestrictedSelectedCausalPopulation_toFinset`: The finite slice equals actual stage-restricted selection.
* `exists_stageRestrictedSelectedPopulation_coupling`: The original selected population dominates the stage-restricted process under a law-preserving coupling.

These estimates support a terminal-capacity repair to the recursive selection argument in B. Mallein,
*Branching random walk with selection at critical rate*, arXiv:1502.07390v3, Theorem 4.2,
pp. 25–26. They explicitly retain the backward capacity envelope rather than asserting terminal fill
under continuity alone.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open BranchProc
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators Classical
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open scoped Classical
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open scoped Classical

theorem thinnedSelectedPopulation_position_le
    {Root : Type*} [DecidableEq (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ)
    (M b : ℝ) (hS : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (hinit : ∀ r ∈ roots, initial r ≤ b)
    (field : RootIndexed.StepField Root ℕ ℝ) :
    ∀ n : ℕ, ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
      (fun r u => S.restrictStep (field r u)),
      RootIndexed.position initial id (fun r u => S.restrictStep (field r u)) p.1 p.2 ≤
        b + M*(n : ℝ) := by
  classical
  let β : RootIndexed.StepField Root ℕ ℝ := fun r u => S.restrictStep (field r u)
  intro n
  induction n with
  | zero =>
    intro p hp
    change p ∈ initialPopulation roots at hp
    rw [initialPopulation, Finset.mem_map] at hp
    obtain ⟨r,hr,rfl⟩ := hp
    simp only [Function.Embedding.coeFn_mk]
    simpa only [RootIndexed.position_root, Nat.cast_zero, mul_zero, add_zero] using hinit r hr
  | succ n ih =>
    intro q hq
    change q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) β at hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n _ β q).mp
        (selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id n β hq)
    have hh := ih p hp
    have hslot : i ∈ S (field p.1 p.2) := (S.restrictStep_survive_iff _ _).mp hi
    have hval := hS _ _ hslot
    rw [← S.restrictStep_value'_eq (field p.1 p.2) i hi] at hval
    change RootIndexed.position initial id β p.1 (p.2++[i]) ≤ b+M*(↑(n+1):ℝ)
    rw [RootIndexed.position_append_singleton, Step.map_id]
    change RootIndexed.position initial id β p.1 p.2 + value' (β p.1 p.2) i ≤ _
    push_cast
    linarith


theorem thinnedSelectedPopulation_position_eq
    {Root : Type*} [DecidableEq (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : RootIndexed.StepField Root ℕ ℝ) :
    ∀ n : ℕ, ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
      (fun r u => S.restrictStep (field r u)),
      RootIndexed.position initial id (fun r u => S.restrictStep (field r u)) p.1 p.2 =
        RootIndexed.position initial id field p.1 p.2 := by
  classical
  let β : RootIndexed.StepField Root ℕ ℝ := fun r u => S.restrictStep (field r u)
  intro n
  induction n with
  | zero =>
    intro p hp
    change p ∈ initialPopulation roots at hp
    rw [initialPopulation, Finset.mem_map] at hp
    obtain ⟨r,hr,rfl⟩ := hp
    change RootIndexed.position initial id β r [] = RootIndexed.position initial id field r []
    simp
  | succ n ih =>
    intro q hq
    change q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) β at hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n _ β q).mp
        (selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id n β hq)
    have hh := ih p hp
    change RootIndexed.position initial id β p.1 p.2 = _ at hh
    change RootIndexed.position initial id β p.1 (p.2++[i]) =
      RootIndexed.position initial id field p.1 (p.2++[i])
    rw [RootIndexed.position_append_singleton, RootIndexed.position_append_singleton,
      Step.map_id, Step.map_id, hh]
    congr 1
    exact S.restrictStep_value'_eq (field p.1 p.2) i hi


noncomputable def thinnedSelectedCausalPopulation
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ) :
    RootIndexed.CausalPopulation (RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) Root ℕ ℝ
      RootIndexed.stepFiltration (fun ω r u => ω (Sum.inl r) u) := by
  classical
  let thin (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) : RootIndexed.StepField Root ℕ ℝ :=
    fun r u => S.restrictStep (ω (Sum.inl r) u)
  let P (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :=
    selectedPopulationTotalizedWithCapacity capacity roots initial id id n (thin ω)
  refine { toPopulation := fun ω => { particles := fun n => ↑(P n ω)
                                      depth := ?_, successor := ?_ }
           adapted := ?_ }
  · intro n p hp
    exact selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n (thin ω) p hp
  · intro n q hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n (P n ω) (thin ω) q).mp
        (selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id n (thin ω) hq)
    exact Combinatorics.Branching.Population.mem_offspringAddressSet.mpr
      ⟨p,hp,i,S.mem_support _ ((S.restrictStep_survive_iff _ _).mp hi),rfl⟩
  · intro p n
    have hm : @Measurable _ _
        (RootIndexed.stepFiltration (Root:=Root ⊕ Root) (α:=ℕ) (X:=ℝ) n)
        (RootIndexed.stepFiltration (Root:=Root) (α:=ℕ) (X:=ℝ) n) thin := by
      let _ : MeasurableSpace (RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :=
        RootIndexed.stepFiltration (Root:=Root ⊕ Root) (α:=ℕ) (X:=ℝ) n
      apply (RootIndexed.StepField.measurable_stepFiltration_iff_past n thin).mpr
      refine measurable_pi_iff.mpr ?_
      intro q
      exact (S.restrictStep_measurable hS).comp
        (RootIndexed.step_measurable (X:=ℝ) (Sum.inl q.1.1) q.1.2 q.2)
    exact (measurable_of_countable (fun A : Finset (RootIndexed.TreeNode Root ℕ) => p ∈ A)).comp
      ((selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n).comp hm)

theorem thinnedSelectedCausalPopulation_finiteSlices
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ) :
    (thinnedSelectedCausalPopulation S hS capacity roots initial).FiniteSlices := by
  intro n ω
  exact (selectedPopulationTotalizedWithCapacity capacity roots initial id id n
    (fun r u => S.restrictStep (ω (Sum.inl r) u))).finite_toSet


theorem thinnedSelectedCausalPopulation_toFinset
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
    (thinnedSelectedCausalPopulation_finiteSlices S hS capacity roots initial).toFinset n ω =
      selectedPopulationTotalizedWithCapacity capacity roots initial id id n
        (fun r u => S.restrictStep (ω (Sum.inl r) u)) := by
  ext p
  rw [RootIndexed.CausalPopulation.FiniteSlices.mem_toFinset]
  rfl

open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open BranchProc.Combinatorics.Branching.Selection.Coupling

local instance (priority := 2000) orderedNodeDecidableEq {Root : Type*}
    [LinearOrder (RootIndexed.TreeNode Root ℕ)] :
    DecidableEq (RootIndexed.TreeNode Root ℕ) := LinearOrder.toDecidableEq

theorem exists_thinnedSelectedPopulation_coupling
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (hroots : roots.card ≤ capacity 0) :
    ∃ V : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ,
      Measurable V ∧ (RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ).map V =
        RootIndexed.stepFieldLaw (Root:=Root) μ ∧
      ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ, ∀ n,
        capacity n ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id n
          (fun r u => S.restrictStep (ω (Sum.inl r) u))).card →
        ∀ q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω),
          ∃ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
            (fun r u => S.restrictStep (ω (Sum.inl r) u)),
            RootIndexed.position initial id (V ω) q.1 q.2 ≤
              RootIndexed.position initial id (fun r u => S.restrictStep (ω (Sum.inl r) u)) p.1 p.2 := by
  classical
  let Q := thinnedSelectedCausalPopulation S hS capacity roots initial
  let hQ := thinnedSelectedCausalPopulation_finiteSlices S hS capacity roots initial
  have hs (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      hQ.toFinset n ω = selectedPopulationTotalizedWithCapacity capacity roots initial id id n
        (fun r u => S.restrictStep (ω (Sum.inl r) u)) :=
    thinnedSelectedCausalPopulation_toFinset S hS capacity roots initial n ω
  have hbase : ∀ field, Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial
        (RootIndexed.StepField.left field)) (hQ.toFinset 0 field))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial
        (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity capacity roots initial
          id hQ.toFinset 0 field)) () := by
    intro ω
    rw [hs]
    change Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω))
        (initialPopulation roots))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω))
        (initialPopulation roots)) ()
    refine ⟨id, fun p hp => hp, fun p hp q hq h => h, ?_⟩
    intro p hp
    obtain ⟨r,hr,hrp⟩ := mem_initialPopulation_iff.mp hp
    change RootIndexed.position initial id (RootIndexed.StepField.right ω) p.1 p.2 ≤
      RootIndexed.position initial id (RootIndexed.StepField.left ω) p.1 p.2
    rw [hrp]
    simp
  have hcap (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      (hQ.toFinset (n+1) ω).card ≤ capacity (n+1) := by
    rw [hs]
    exact selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id hroots _ _
  obtain ⟨hm,hlaw,_,hc⟩ := RootIndexed.restartedRealPositionComparisonWithCapacity_ae
    μ capacity roots initial
    (RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite μ hlf capacity roots initial)
    Q hQ hbase hcap
  let V := RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity capacity roots initial id hQ.toFinset
  refine ⟨V,hm,hlaw,?_⟩
  filter_upwards [hc] with ω hω
  intro n hn q hq
  obtain ⟨f⟩ := (hω n).1
  have htargetCard := selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id hroots n (V ω)
  have hdomCard : (selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)).card ≤
      (hQ.toFinset n ω).card := htargetCard.trans (by rwa [hs])
  have hsurj : Set.SurjOn f.toFun ↑(hQ.toFinset n ω)
      ↑(selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)) :=
    Finset.surjOn_of_injOn_of_card_le f.toFun
      (by exact f.mapsTo) (by exact f.injOn) hdomCard
  obtain ⟨p,hp,hpq⟩ := hsurj hq
  refine ⟨p,by rwa [← hs],?_⟩
  have hpos := f.dominates p hp
  change RootIndexed.position initial id (V ω) (f.toFun p).1 (f.toFun p).2 ≤
    RootIndexed.position initial id (RootIndexed.StepField.left ω) p.1 p.2 at hpos
  rw [hpq] at hpos
  change RootIndexed.position initial id (V ω) q.1 q.2 ≤
    RootIndexed.position initial id (fun r u => S.restrictStep (RootIndexed.StepField.left ω r u)) p.1 p.2
  rw [thinnedSelectedPopulation_position_eq S capacity roots initial (RootIndexed.StepField.left ω) n p
    (by change p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
          (fun r u => S.restrictStep (ω (Sum.inl r) u))
        rwa [← hs])]
  exact hpos


/-- The terminal fill estimate controls the worst retained particle of the
actual variable-capacity process, not just the auxiliary thinned walk. -/
theorem measure_selectedPopulation_terminal_position_gt
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (hbound : S.IsBoundedBy 2)
    (M b : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (hroots : roots.card ≤ capacity 0)
    (hpos : ∀ r ∈ roots, initial r ≤ b)
    (k L : ℕ) (hL : 0 < L) (rate : ℝ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hr : 1 ≤ rate) (hcap : ∀ j ≤ k, L ≤ capacity j)
    (hinit : L ≤ roots.card)
    (hstart : (capacity k : ℝ) ≤ rate^k * roots.card)
    (henvelope : ∀ j ≤ k, (capacity k : ℝ) ≤ rate^(k-j)*(capacity j : ℝ)) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | ∃ q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id k ω,
        b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2} ≤
      (k : ℝ≥0∞) * ENNReal.ofReal (4 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)) := by
  classical
  let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
  let P := RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ
  let T (ω : RootIndexed.StepField Root ℕ ℝ) := fun r u => S.restrictStep (ω r u)
  let bad : Set (RootIndexed.StepField Root ℕ ℝ) :=
    {ω | ∃ q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id k ω,
        b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2}
  let underfill : Set (RootIndexed.StepField Root ℕ ℝ) :=
    {ω | (selectedPopulationTotalizedWithCapacity capacity roots initial id id k (T ω)).card < capacity k}
  have hsel : Measurable (selectedPopulationTotalizedWithCapacity (α:=ℕ) capacity roots initial id id k) :=
    (selectedPopulationTotalizedWithCapacity_adapted (α:=ℕ) capacity roots initial id measurable_id id measurable_id k).mono
      (RootIndexed.stepFiltration.le k) le_rfl
  have hbad : MeasurableSet bad := by
    rw [show bad = ⋃ q : RootIndexed.TreeNode Root ℕ,
        {ω | q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id k ω} ∩
        {ω | b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2} by
      ext ω; simp [bad]]
    exact MeasurableSet.iUnion fun q =>
      ((measurable_finset_iff.mp hsel q).setOf).inter
        (measurableSet_lt measurable_const
          ((RootIndexed.position_measurable initial id measurable_id q.1 q.2).mono
            (RootIndexed.stepFiltration.le q.2.length) le_rfl))
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro u
    exact (S.restrictStep_measurable hS).comp ((measurable_pi_apply u).comp (measurable_pi_apply r))
  have hunder : MeasurableSet underfill := measurableSet_lt
    ((measurable_of_countable Finset.card).comp (hsel.comp hT)) measurable_const
  obtain ⟨V,hV,hlaw,hc⟩ := exists_thinnedSelectedPopulation_coupling μ hlf S hS capacity roots initial hroots
  let left : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ :=
    fun ω r u => ω (Sum.inl r) u
  have hleft : Measurable left := measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl r)
  have hleftlaw : P.map left = Q := RootIndexed.stepFieldLaw_reindex μ Sum.inl Sum.inl_injective
  change P.map V = Q at hlaw
  change Q bad ≤ _
  rw [← hlaw, Measure.map_apply hV hbad]
  calc
    _ ≤ P (left ⁻¹' underfill) := by
      apply measure_mono_ae
      filter_upwards [hc] with ω hω hωbad
      obtain ⟨q,hq,hqbad⟩ := hωbad
      by_contra hh
      have hfull : capacity k ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id k
          (fun r u => S.restrictStep (ω (Sum.inl r) u))).card := by
        apply Nat.le_of_not_gt
        exact hh
      obtain ⟨p,hp,hpq⟩ := hω k hfull q hq
      exact (not_lt_of_ge (hpq.trans (thinnedSelectedPopulation_position_le S M b hedge
        capacity roots initial hpos (left ω) k p hp))) hqbad
    _ = Q underfill := by rw [← hleftlaw, Measure.map_apply hleft hunder]
    _ ≤ _ := measure_thinnedPopulation_terminal_underfill μ S hS hbound capacity roots initial
      k L hL rate hrate hr hcap hinit hstart henvelope

theorem stageRestrictedSelectedPopulation_position_eq
    {Root : Type*} [DecidableEq (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (F : ℕ → Step ℕ ℝ → Step ℕ ℝ)
    (hval : ∀ j ξ i, survive (F j ξ) i → value' (F j ξ) i = value' ξ i)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : RootIndexed.StepField Root ℕ ℝ) :
    ∀ n : ℕ, ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
      (fun r u => F u.length (field r u)),
      RootIndexed.position initial id (fun r u => F u.length (field r u)) p.1 p.2 =
        RootIndexed.position initial id field p.1 p.2 := by
  classical
  let β : RootIndexed.StepField Root ℕ ℝ := fun r u => F u.length (field r u)
  intro n
  induction n with
  | zero =>
    intro p hp
    change p ∈ initialPopulation roots at hp
    rw [initialPopulation, Finset.mem_map] at hp
    obtain ⟨r,hr,rfl⟩ := hp
    change RootIndexed.position initial id β r [] = RootIndexed.position initial id field r []
    simp
  | succ n ih =>
    intro q hq
    change q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) β at hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n _ β q).mp
        (selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id n β hq)
    have hh := ih p hp
    change RootIndexed.position initial id β p.1 p.2 = _ at hh
    change RootIndexed.position initial id β p.1 (p.2++[i]) =
      RootIndexed.position initial id field p.1 (p.2++[i])
    rw [RootIndexed.position_append_singleton, RootIndexed.position_append_singleton,
      Step.map_id, Step.map_id, hh]
    congr 1
    exact hval p.2.length (field p.1 p.2) i hi


noncomputable def stageRestrictedSelectedCausalPopulation
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (F : ℕ → Step ℕ ℝ → Step ℕ ℝ) (hF : ∀ j, Measurable (F j))
    (hsurv : ∀ j ξ i, survive (F j ξ) i → survive ξ i)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ) :
    RootIndexed.CausalPopulation (RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) Root ℕ ℝ
      RootIndexed.stepFiltration (fun ω r u => ω (Sum.inl r) u) := by
  classical
  let thin (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) : RootIndexed.StepField Root ℕ ℝ :=
    fun r u => F u.length (ω (Sum.inl r) u)
  let P (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :=
    selectedPopulationTotalizedWithCapacity capacity roots initial id id n (thin ω)
  refine { toPopulation := fun ω => { particles := fun n => ↑(P n ω)
                                      depth := ?_, successor := ?_ }
           adapted := ?_ }
  · intro n p hp
    exact selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n (thin ω) p hp
  · intro n q hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n (P n ω) (thin ω) q).mp
        (selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id n (thin ω) hq)
    exact Combinatorics.Branching.Population.mem_offspringAddressSet.mpr
      ⟨p,hp,i,hsurv p.2.length (ω (Sum.inl p.1) p.2) i hi,rfl⟩
  · intro p n
    have hm : @Measurable _ _
        (RootIndexed.stepFiltration (Root:=Root ⊕ Root) (α:=ℕ) (X:=ℝ) n)
        (RootIndexed.stepFiltration (Root:=Root) (α:=ℕ) (X:=ℝ) n) thin := by
      let _ : MeasurableSpace (RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :=
        RootIndexed.stepFiltration (Root:=Root ⊕ Root) (α:=ℕ) (X:=ℝ) n
      apply (RootIndexed.StepField.measurable_stepFiltration_iff_past n thin).mpr
      refine measurable_pi_iff.mpr ?_
      intro q
      exact (hF q.1.2.length).comp
        (RootIndexed.step_measurable (X:=ℝ) (Sum.inl q.1.1) q.1.2 q.2)
    exact (measurable_of_countable (fun A : Finset (RootIndexed.TreeNode Root ℕ) => p ∈ A)).comp
      ((selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n).comp hm)

theorem stageRestrictedSelectedCausalPopulation_finiteSlices
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (F : ℕ → Step ℕ ℝ → Step ℕ ℝ) (hF : ∀ j, Measurable (F j))
    (hsurv : ∀ j ξ i, survive (F j ξ) i → survive ξ i)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ) :
    (stageRestrictedSelectedCausalPopulation F hF hsurv capacity roots initial).FiniteSlices := by
  intro n ω
  exact (selectedPopulationTotalizedWithCapacity capacity roots initial id id n
    (fun r u => F u.length (ω (Sum.inl r) u))).finite_toSet


theorem stageRestrictedSelectedCausalPopulation_toFinset
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (F : ℕ → Step ℕ ℝ → Step ℕ ℝ) (hF : ∀ j, Measurable (F j))
    (hsurv : ∀ j ξ i, survive (F j ξ) i → survive ξ i)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
    (stageRestrictedSelectedCausalPopulation_finiteSlices F hF hsurv capacity roots initial).toFinset n ω =
      selectedPopulationTotalizedWithCapacity capacity roots initial id id n
        (fun r u => F u.length (ω (Sum.inl r) u)) := by
  ext p
  rw [RootIndexed.CausalPopulation.FiniteSlices.mem_toFinset]
  rfl

open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open BranchProc.Combinatorics.Branching.Selection.Coupling


theorem exists_stageRestrictedSelectedPopulation_coupling
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (F : ℕ → Step ℕ ℝ → Step ℕ ℝ) (hF : ∀ j, Measurable (F j))
    (hsurv : ∀ j ξ i, survive (F j ξ) i → survive ξ i)
    (hval : ∀ j ξ i, survive (F j ξ) i → value' (F j ξ) i = value' ξ i)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (hroots : roots.card ≤ capacity 0) :
    ∃ V : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ,
      Measurable V ∧ (RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ).map V =
        RootIndexed.stepFieldLaw (Root:=Root) μ ∧
      ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ, ∀ n,
        capacity n ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id n
          (fun r u => F u.length (ω (Sum.inl r) u))).card →
        ∀ q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω),
          ∃ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
            (fun r u => F u.length (ω (Sum.inl r) u)),
            RootIndexed.position initial id (V ω) q.1 q.2 ≤
              RootIndexed.position initial id (fun r u => F u.length (ω (Sum.inl r) u)) p.1 p.2 := by
  classical
  let Q := stageRestrictedSelectedCausalPopulation F hF hsurv capacity roots initial
  let hQ := stageRestrictedSelectedCausalPopulation_finiteSlices F hF hsurv capacity roots initial
  have hs (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      hQ.toFinset n ω = selectedPopulationTotalizedWithCapacity capacity roots initial id id n
        (fun r u => F u.length (ω (Sum.inl r) u)) :=
    stageRestrictedSelectedCausalPopulation_toFinset F hF hsurv capacity roots initial n ω
  have hbase : ∀ field, Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial
        (RootIndexed.StepField.left field)) (hQ.toFinset 0 field))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial
        (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity capacity roots initial
          id hQ.toFinset 0 field)) () := by
    intro ω
    rw [hs]
    change Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω))
        (initialPopulation roots))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω))
        (initialPopulation roots)) ()
    refine ⟨id, fun p hp => hp, fun p hp q hq h => h, ?_⟩
    intro p hp
    obtain ⟨r,hr,hrp⟩ := mem_initialPopulation_iff.mp hp
    change RootIndexed.position initial id (RootIndexed.StepField.right ω) p.1 p.2 ≤
      RootIndexed.position initial id (RootIndexed.StepField.left ω) p.1 p.2
    rw [hrp]
    simp
  have hcap (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      (hQ.toFinset (n+1) ω).card ≤ capacity (n+1) := by
    rw [hs]
    exact selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id hroots _ _
  obtain ⟨hm,hlaw,_,hc⟩ := RootIndexed.restartedRealPositionComparisonWithCapacity_ae
    μ capacity roots initial
    (RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite μ hlf capacity roots initial)
    Q hQ hbase hcap
  let V := RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity capacity roots initial id hQ.toFinset
  refine ⟨V,hm,hlaw,?_⟩
  filter_upwards [hc] with ω hω
  intro n hn q hq
  obtain ⟨f⟩ := (hω n).1
  have htargetCard := selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id hroots n (V ω)
  have hdomCard : (selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)).card ≤
      (hQ.toFinset n ω).card := htargetCard.trans (by rwa [hs])
  have hsurj : Set.SurjOn f.toFun ↑(hQ.toFinset n ω)
      ↑(selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)) :=
    Finset.surjOn_of_injOn_of_card_le f.toFun
      (by exact f.mapsTo) (by exact f.injOn) hdomCard
  obtain ⟨p,hp,hpq⟩ := hsurj hq
  refine ⟨p,by rwa [← hs],?_⟩
  have hpos := f.dominates p hp
  change RootIndexed.position initial id (V ω) (f.toFun p).1 (f.toFun p).2 ≤
    RootIndexed.position initial id (RootIndexed.StepField.left ω) p.1 p.2 at hpos
  rw [hpq] at hpos
  change RootIndexed.position initial id (V ω) q.1 q.2 ≤
    RootIndexed.position initial id (fun r u => F u.length (RootIndexed.StepField.left ω r u)) p.1 p.2
  rw [stageRestrictedSelectedPopulation_position_eq F hval capacity roots initial (RootIndexed.StepField.left ω) n p
    (by change p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n
          (fun r u => F u.length (ω (Sum.inl r) u))
        rwa [← hs])]
  exact hpos

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
