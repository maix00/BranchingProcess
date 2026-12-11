/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.BarrierStep
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.CubicScaleLower
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Admissible.Real
public import BranchProc.Combinatorics.UlamHarris.Order

/-!
# Sublevel population comparison by rank coupling

## Public declarations

* `reverseRanked_selectedPopulation_thresholdCount_le`: if the comparison population exceeds the selection capacity throughout a horizon, sublevel counts of the selected population are bounded by the comparison counts at every time and threshold.
* `reverseRanked_trajectory_thresholdCount_le`: the installed full trajectory satisfies the same comparison.
* `reverseRanked_trajectory_ae`: the trajectory and the comparison field have the prescribed marginal laws, with the conditional sublevel comparison almost surely.
* `exists_sublevel_reverseRanked_trajectory_ae`: instantiate the comparison by a guarded sublevel process started from a superset of roots.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Classical _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem reverseRanked_selectedPopulation_thresholdCount_le
    {Ω Root : Type*} [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (initial : Root → ℝ) (capacity : ℕ → ℕ) (roots : Finset Root)
    (hroots : roots.card ≤ capacity 0)
    (O : ℕ → Ω → Finset (RootIndexed.TreeNode Root ℕ))
    (source fallback : Ω → RootIndexed.StepField Root ℕ ℝ)
    (b : ℕ → ℝ) (N : ℕ) (ω : Ω)
    (hdepth : ∀ n p, p ∈ O n ω → p.2.length = n)
    (hO : ∀ n q, q ∈ O (n+1) ω ↔
      q ∈ Combinatorics.Branching.Population.childrenAtGeneration n (O n ω) (source ω) ∧
      (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id q.1 q.2 ≤ b (n+1))
    (hcap : ∀ n ≤ N, capacity n ≤ (O n ω).card)
    (hbase : ∀ x : ℝ,
      ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id 0
        (fallback ω)).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (fallback ω)).position id q.1 q.2 ≤ x).card ≤
      ((O 0 ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id q.1 q.2 ≤ x).card) :
    let ok := fun (k : ℕ) (w : Ω) (p : RootIndexed.TreeNode Root ℕ) =>
      RootIndexed.observedPositionAtGeneration initial id id k (source w) p
    let pk := fun (k : ℕ) (_ : Ω) (β : RootIndexed.StepField Root ℕ ℝ)
        (q : RootIndexed.TreeNode Root ℕ) =>
      RootIndexed.observedPositionAtGeneration initial id id k β q
    let P := fun (n : ℕ) (_ : Ω) (β : RootIndexed.StepField Root ℕ ℝ) =>
      RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id n β
    let F := RootIndexed.rankInstalledField ok pk O P source fallback
    ∀ n ≤ N, ∀ x : ℝ,
      ((P n ω (F n ω)).filter fun q => (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id q.1 q.2 ≤ x).card ≤
        ((O n ω).filter fun q => (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id q.1 q.2 ≤ x).card := by
  classical
  let ok := fun (k : ℕ) (w : Ω) (p : RootIndexed.TreeNode Root ℕ) =>
    RootIndexed.observedPositionAtGeneration initial id id k (source w) p
  let pk := fun (k : ℕ) (_ : Ω) (β : RootIndexed.StepField Root ℕ ℝ)
      (q : RootIndexed.TreeNode Root ℕ) =>
    RootIndexed.observedPositionAtGeneration initial id id k β q
  let P := fun (n : ℕ) (_ : Ω) (β : RootIndexed.StepField Root ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id n β
  let F := RootIndexed.rankInstalledField ok pk O P source fallback
  change ∀ n ≤ N, ∀ x : ℝ,
      ((P n ω (F n ω)).filter fun q => (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id q.1 q.2 ≤ x).card ≤
        ((O n ω).filter fun q => (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id q.1 q.2 ≤ x).card
  have hc (n : ℕ) (hn : n ≤ N) : (P n ω (F n ω)).card ≤ (O n ω).card :=
    (RootIndexed.selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id
      hroots n (F n ω)).trans (hcap n hn)
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [P,F,ok,pk,RootIndexed.rankInstalledField_zero] using hbase
  | succ n ih =>
    intro hn
    have hn0 : n ≤ N := Nat.le_of_succ_le hn
    have hd : ∀ p ∈ P n ω (F n ω), p.2.length = n :=
      RootIndexed.selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n (F n ω)
    have hprev : P n ω (F (n+1) ω) = P n ω (F n ω) := by
      dsimp [P,F]
      exact RootIndexed.selectedPopulationTotalizedWithCapacity_updateGeneration_of_le
        capacity roots initial id id n n le_rfl _ _
    have hS : ↑(P (n+1) ω (F (n+1) ω)) ⊆
        Combinatorics.Branching.Population.childrenAtGeneration n (P n ω (F n ω)) (F (n+1) ω) := by
      rw [← hprev]
      exact RootIndexed.selectedPopulationTotalizedWithCapacity_succ_subset
        capacity roots initial id id n (F (n+1) ω)
    exact reverseRanked_nextGeneration_thresholdCount_le initial O P source fallback n ω
      (b (n+1)) (hc n hn0) hd (hdepth n) (ih hn0) hS (hO n)
      (hc (n+1) hn)

set_option maxHeartbeats 800000 in
theorem reverseRanked_trajectory_thresholdCount_le
    {Root : Type*} [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    [MeasurableSpace (RootIndexed.TreeNode Root ℕ)] [Countable (RootIndexed.TreeNode Root ℕ)]
    (initial : Root → ℝ) (capacity : ℕ → ℕ) (roots : Finset Root)
    (hroots : roots.card ≤ capacity 0)
    (O : ℕ → RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → Finset (RootIndexed.TreeNode Root ℕ))
    (b : ℕ → ℝ) (N : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ)
    (hdepth : ∀ n p, p ∈ O n ω → p.2.length = n)
    (hO : ∀ n q, q ∈ O (n+1) ω ↔
      q ∈ Combinatorics.Branching.Population.childrenAtGeneration n (O n ω) (RootIndexed.StepField.left ω) ∧
      (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ b (n+1))
    (hcap : ∀ n ≤ N, capacity n ≤ (O n ω).card)
    (hbase : ∀ x : ℝ,
      ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id 0
        (RootIndexed.StepField.right ω)).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω)).position id q.1 q.2 ≤ x).card ≤
      ((O 0 ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card) :
    let S := fun (k : ℕ) (β : RootIndexed.StepField Root ℕ ℝ) => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id k β
    let V := RootIndexed.adaptedTargetTrajectoryField S initial id O ω
    ∀ n ≤ N, ∀ x : ℝ,
      ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id n V).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial V).position id q.1 q.2 ≤ x).card ≤
      ((O n ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card := by
  let S := fun (k : ℕ) (β : RootIndexed.StepField Root ℕ ℝ) => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id k β
  let V := RootIndexed.adaptedTargetTrajectoryField S initial id O ω
  let F := RootIndexed.adaptedTargetField S initial id O
  change ∀ n ≤ N, ∀ x : ℝ, ((S n V).filter fun q =>
      (RootIndexed.BranchingWalk.ofStepField initial V).position id q.1 q.2 ≤ x).card ≤
    ((O n ω).filter fun q =>
      (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card
  intro n hn x
  have hstep : ∀ r u, u.length < n → V r u = F n ω r u :=
    RootIndexed.adaptedTargetTrajectoryField_eq_stage S initial id O ω n
  have hS : S n V = S n (F n ω) :=
    RootIndexed.adapted_eq_of_agree_before n (S n)
      (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n)
      V (F n ω) hstep
  rw [hS]
  have hpos (q : RootIndexed.TreeNode Root ℕ) (hq : q ∈ S n (F n ω)) :
      (RootIndexed.BranchingWalk.ofStepField initial V).position id q.1 q.2 =
        (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id q.1 q.2 := by
    have hd := RootIndexed.selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n (F n ω) q hq
    have h := RootIndexed.adapted_eq_of_agree_before n
      (RootIndexed.positionAtGeneration initial id n q.1 q.2)
      (RootIndexed.positionAtGeneration_measurable initial id measurable_id n q.1 q.2)
      V (F n ω) hstep
    change RootIndexed.observedPositionAtGeneration initial id id n V q =
      RootIndexed.observedPositionAtGeneration initial id id n (F n ω) q at h
    rw [RootIndexed.observedPositionAtGeneration_eq initial id id n V q hd,
      RootIndexed.observedPositionAtGeneration_eq initial id id n (F n ω) q hd] at h
    exact h
  have heq : (S n (F n ω)).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField initial V).position id q.1 q.2 ≤ x) =
      (S n (F n ω)).filter (fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id q.1 q.2 ≤ x) :=
    Finset.filter_congr fun q hq => by rw [hpos q hq]
  rw [heq]
  exact reverseRanked_selectedPopulation_thresholdCount_le initial capacity roots hroots O
    RootIndexed.StepField.left RootIndexed.StepField.right b N ω hdepth hO hcap hbase n hn x

set_option maxHeartbeats 800000 in
theorem reverseRanked_trajectory_ae
    {Root : Type*} [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    [MeasurableSpace (RootIndexed.TreeNode Root ℕ)] [Countable (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (initial : Root → ℝ) (capacity : ℕ → ℕ) (roots : Finset Root)
    (hroots : roots.card ≤ capacity 0)
    (Q : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) Root ℕ ℝ
      (RootIndexed.stepFiltration (Root := Root ⊕ Root) (α := ℕ) (X := ℝ))
      RootIndexed.StepField.left)
    (hQ : Q.FiniteSlices) (b : ℕ → ℝ)
    (hsub : ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ, ∀ n q,
      q ∈ hQ.toFinset (n+1) ω ↔
      q ∈ Combinatorics.Branching.Population.childrenAtGeneration n (hQ.toFinset n ω) (RootIndexed.StepField.left ω) ∧
      (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ b (n+1))
    (hbase : ∀ ω x,
      ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id 0
        (RootIndexed.StepField.right ω)).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω)).position id q.1 q.2 ≤ x).card ≤
      ((hQ.toFinset 0 ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card) :
    let S := fun (k : ℕ) (β : RootIndexed.StepField Root ℕ ℝ) =>
      RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id k β
    let V := RootIndexed.adaptedTargetTrajectoryField S initial id hQ.toFinset
    let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
    Measurable V ∧ P.map V = RootIndexed.stepFieldLaw (Root := Root) μ ∧
      P.map RootIndexed.StepField.left = RootIndexed.stepFieldLaw (Root := Root) μ ∧
      ∀ᵐ ω ∂P, ∀ N : ℕ, (∀ n ≤ N, capacity n ≤ (hQ.toFinset n ω).card) →
        ∀ n ≤ N, ∀ x : ℝ,
          ((S n (V ω)).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField initial (V ω)).position id q.1 q.2 ≤ x).card ≤
          ((hQ.toFinset n ω).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card := by
  dsimp only
  obtain ⟨hm,hlaw⟩ := RootIndexed.adaptedTargetTrajectoryField_measurable_law μ
    (fun k β => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id k β)
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id)
    initial Q hQ
  refine ⟨hm,hlaw,RootIndexed.stepFieldLaw_reindex μ Sum.inl Sum.inl_injective,?_⟩
  filter_upwards [hsub] with ω hsubω
  intro N hcap
  exact reverseRanked_trajectory_thresholdCount_le initial capacity roots hroots hQ.toFinset b N ω
    (fun n p hp => Q.depth n ω p ((hQ.mem_toFinset n ω p).mp hp)) hsubω hcap (hbase ω)

noncomputable local instance natAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ

set_option maxHeartbeats 1000000 in
theorem exists_sublevel_reverseRanked_trajectory_ae
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (capacity : ℕ → ℕ) (roots A : Finset ℕ)
    (hroots : roots.card ≤ capacity 0) (hsubroots : roots ⊆ A)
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
      ∀ᵐ ω ∂P, ∀ N : ℕ, (∀ n ≤ N, capacity n ≤ (K n (RootIndexed.StepField.left ω)).card) →
        ∀ n ≤ N, ∀ x : ℝ,
          ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField initial (V ω)).position id q.1 q.2 ≤ x).card ≤
          ((K n (RootIndexed.StepField.left ω)).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id q.1 q.2 ≤ x).card := by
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
  have hlfmap : ∀ᵐ field ∂P.map left, ∀ p : RootIndexed.TreeNode ℕ ℕ,
      (field p.1 p.2).IsLeftLocallyFinite := by
    rw [hleftLaw]
    exact RootIndexed.CausalPopulation.ae_all_rootIndexed_leftLocallyFinite μ hb
  have hlf := MeasureTheory.ae_of_ae_map hleftM.aemeasurable hlfmap
  have hsub : ∀ᵐ ω ∂P, ∀ n q, q ∈ hQ.toFinset (n+1) ω ↔
      q ∈ Combinatorics.Branching.Population.childrenAtGeneration n (hQ.toFinset n ω) (left ω) ∧
      (RootIndexed.BranchingWalk.ofStepField initial (left ω)).position id q.1 q.2 ≤ b (n+1) := by
    filter_upwards [hlf] with ω hω
    intro n q
    rw [hK,hK]
    rw [show K = RootIndexed.CausalPopulation.selectedBy init keep hf from rfl,
      RootIndexed.CausalPopulation.mem_selectedBy_succ]
    constructor
    · rintro ⟨hc,hp⟩
      have hd := Combinatorics.Branching.Population.childrenAtGeneration_depth n _ (left ω) q hc
      exact ⟨hc,by simpa only [RootIndexed.observedPositionAtGeneration_eq initial id id (n+1) (left ω) q hd,id_eq] using hp.2⟩
    · rintro ⟨hc,hp⟩
      have hd := Combinatorics.Branching.Population.childrenAtGeneration_depth n _ (left ω) q hc
      refine ⟨hc,fun p _ => hω p,?_⟩
      simpa only [RootIndexed.observedPositionAtGeneration_eq initial id id (n+1) (left ω) q hd,id_eq] using hp
  have hbase : ∀ (ω : RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ) (x : ℝ),
      ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id 0
        (RootIndexed.StepField.right ω)).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω)).position id q.1 q.2 ≤ x).card ≤
      ((hQ.toFinset 0 ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial (left ω)).position id q.1 q.2 ≤ x).card := by
    intro ω x
    rw [hK]
    change ((RootIndexed.initialPopulation (α:=ℕ) roots).filter _).card ≤
      (init.filter _).card
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp0,hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp0
    refine Finset.mem_filter.mpr ⟨RootIndexed.mem_initialPopulation_iff.mpr ⟨r,hsubroots hr,rfl⟩,?_⟩
    simpa [RootIndexed.BranchingWalk.position,initial] using hpx
  obtain ⟨hm,hlaw,hleftlaw,hae⟩ := reverseRanked_trajectory_ae μ initial capacity roots hroots Q hQ b hsub hbase
  refine ⟨_,hm,hlaw,hleftlaw,?_⟩
  filter_upwards [hae] with ω hω
  intro N hcap n hn x
  have hc : ∀ k ≤ N, capacity k ≤ (hQ.toFinset k ω).card := by
    intro k hk
    rw [hK]
    exact hcap k hk
  have h := hω N hc n hn x
  rw [hK] at h
  convert h using 1
  congr
  apply Subsingleton.elim



end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
