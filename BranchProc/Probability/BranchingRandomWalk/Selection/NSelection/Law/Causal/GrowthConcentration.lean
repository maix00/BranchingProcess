/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.BarrierTrajectory
public import BranchProc.Probability.BranchingRandomWalk.Population.Candidates.RootIndexed.RealPosition
public import Mathlib.Data.Finset.Sigma
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.GrowthConcentration

/-!
# Offspring-count concentration for actual capacity selection

## Public declarations

* `firstN_card_ge_min_of_finite_subset`: A first-N selection retains at least min(N, |A|) for any finite subset A of eligible candidates.
* `selectedPopulationTotalizedWithCapacity_card_succ_ge_min_slotCount`: The next selected cardinality is at least the minimum of its capacity and the total certified child count.
* `selectedPopulationTotalizedWithCapacity_card_succ_le_slotCount`: Finite child-slot covers bound the next selected cardinality.
* `selectedPopulationTotalizedWithCapacity_card_succ_lt_capacity_of_boundedGrowth`: A capacity jump above the bounded reproduction count forces actual underfill.
* `selectedPopulationTotalizedWithCapacity_succ_eq_children_of_boundedGrowth`: If capacity exceeds finite bounded reproduction, every eligible child is selected.
* `measure_selectedPopulation_succ_growth_failure`: For current size ≥ L, the probability of failing truncated growth at rate r < a is ≤ b/(L(a-r)^2).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open scoped Classical

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

/-- A finite collection of certified candidates bounds the size of a lawful
first-N selection, regardless of the order of the other candidates. -/
theorem firstN_card_ge_min_of_finite_subset
    {ι V : Type*} [LinearOrder ι] [LinearOrder V]
    (N : ℕ) (value : ι → V) (candidates : Set ι)
    (selected T : Finset ι) (hfirst : IsFirstNBy N value candidates selected)
    (hT : ↑T ⊆ candidates) : min N T.card ≤ selected.card := by
  rcases candidates.finite_or_infinite with hf | hi
  · rw [hfirst.card_finite hf]
    apply min_le_min_left
    exact Finset.card_le_card fun q hq => hf.mem_toFinset.mpr (hT hq)
  · rw [hfirst.card_infinite hi]
    exact min_le_left _ _

/-- Bounded child-slot subsets give a lower bound on the actual next selected
population. These slots may vary with every parent and need not include all children. -/
theorem selectedPopulationTotalizedWithCapacity_card_succ_ge_min_slotCount
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : StepField Root α ℝ) (n : ℕ)
    (slots : RootIndexed.TreeNode Root α → Finset α)
    (hdepth : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      p.2.length = n)
    (hlf : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      (field p.1 p.2).IsLeftLocallyFinite)
    (hslots : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      ∀ i ∈ slots p, survive (field p.1 p.2) i) :
    min (capacity (n+1))
      (∑ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
        (slots p).card) ≤
      (selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field).card := by
  classical
  let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n field
  let C := Combinatorics.Branching.Population.childrenAtGeneration n S field
  let T := (S.sigma slots).image fun q => RootIndexed.childAddress q.1 q.2
  have hinj : Function.Injective (fun q : Σ _ : RootIndexed.TreeNode Root α, α =>
      RootIndexed.childAddress q.1 q.2) := by
    intro p q hpq
    have hpair : (p.1,p.2) = (q.1,q.2) := RootIndexed.childAddress_joint_injective hpq
    cases p
    cases q
    simp_all
  have hTcard : T.card = ∑ p ∈ S, (slots p).card := by
    simp [T,Finset.card_image_of_injective _ hinj,Finset.card_sigma]
  have hT : ↑T ⊆ C := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpS,hpi⟩ := Finset.mem_sigma.mp hp
    exact Combinatorics.Branching.Population.childAddress_mem_childrenAtGeneration n S field
      p.1 hpS (hdepth p.1 hpS) p.2 (hslots p.1 hpS p.2 hpi)
  have hgood := childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite n S field initial hlf
  have hs := selectFirstNFromSetTotalized_spec (capacity (n+1))
    (observedPositionAtGeneration initial id id (n+1))
    (fun β => Combinatorics.Branching.Population.childrenAtGeneration n
      (selectedPopulationTotalizedWithCapacity capacity roots initial id id n β) β) field hgood
  have hv := firstN_card_ge_min_of_finite_subset (capacity (n+1)) _ C _ T hs hT
  rw [hTcard] at hv
  exact hv



/-- Finite slot covers bound the next selected population regardless of the selection capacity. -/
theorem selectedPopulationTotalizedWithCapacity_card_succ_le_slotCount
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : StepField Root α ℝ) (n B : ℕ)
    (slots : RootIndexed.TreeNode Root α → Finset α)
    (hcover : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      ∀ i, survive (field p.1 p.2) i → i ∈ slots p)
    (hB : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      (slots p).card ≤ B) :
    (selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field).card ≤
      B * (selectedPopulationTotalizedWithCapacity capacity roots initial id id n field).card := by
  classical
  let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n field
  let T := (S.sigma slots).image fun q => RootIndexed.childAddress q.1 q.2
  have hsub : selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field ⊆ T := by
    intro q hq
    have hc := selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id n field hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ := (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n S field q).mp hc
    exact Finset.mem_image.mpr ⟨⟨p,i⟩,Finset.mem_sigma.mpr ⟨hp,hcover p hp i hi⟩,rfl⟩
  calc
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (S.sigma slots).card := Finset.card_image_le
    _ = ∑ p ∈ S, (slots p).card := Finset.card_sigma _ _
    _ ≤ ∑ _p ∈ S, B := Finset.sum_le_sum fun p hp => hB p hp
    _ = B * S.card := by simp [Nat.mul_comm]

/-- A final capacity jump exceeding the total bounded reproduction forces
terminal underfill for the actual recursive selection process. -/
theorem selectedPopulationTotalizedWithCapacity_card_succ_lt_capacity_of_boundedGrowth
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : StepField Root α ℝ) (n B : ℕ)
    (slots : RootIndexed.TreeNode Root α → Finset α)
    (hroots : roots.card ≤ capacity 0)
    (hcover : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      ∀ i, survive (field p.1 p.2) i → i ∈ slots p)
    (hB : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      (slots p).card ≤ B)
    (hgap : B * capacity n < capacity (n+1)) :
    (selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field).card <
      capacity (n+1) := by
  calc
    _ ≤ B * (selectedPopulationTotalizedWithCapacity capacity roots initial id id n field).card :=
      selectedPopulationTotalizedWithCapacity_card_succ_le_slotCount
        capacity roots initial field n B slots hcover hB
    _ ≤ B * capacity n := Nat.mul_le_mul_left _ (selectedPopulationTotalizedWithCapacity_card_le
      capacity roots initial id id hroots n field)
    _ < capacity (n+1) := hgap

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open MeasureTheory
open scoped ENNReal Classical

theorem measure_selectedPopulation_succ_growth_failure
    {Root : Type*} [Countable Root] [DecidableEq (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    [MeasurableSpace Root] [MeasurableSingletonClass Root]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (n L : ℕ) (hL : 0 < L)
    (slots : Step ℕ ℝ → Finset ℕ)
    (hslots : ∀ ξ i, i ∈ slots ξ → survive ξ i)
    (g : Step ℕ ℝ → ℝ) (hg : Measurable g) (hLp : MemLp g 2 μ)
    (hgcard : ∀ ξ, g ξ = ((slots ξ).card : ℝ))
    (mean second rate : ℝ) (hrate : rate < mean) (hs : 0 ≤ second)
    (hfirst : (∫ ξ, g ξ ∂μ) = mean)
    (hsecond : (∫ ξ, (g ξ)^2 ∂μ) ≤ second)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=Root) μ),
      ∀ p : RootIndexed.TreeNode Root ℕ, (ω p.1 p.2).IsLeftLocallyFinite) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | L ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).card ∧
        ((selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) ω).card : ℝ) <
          min (capacity (n+1) : ℝ)
            (((selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).card : ℝ)*rate)} ≤
      ENNReal.ofReal (second / ((L : ℝ)*(mean-rate)^2)) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root:=Root) μ
  let f (k : ℕ) : RootIndexed.StepField Root ℕ ℝ → Finset (RootIndexed.TreeNode Root ℕ) := selectedPopulationTotalizedWithCapacity capacity roots initial id id k
  have hf (A : Finset (RootIndexed.TreeNode Root ℕ)) :
      @MeasurableSet _ (RootIndexed.stepGenerationSpace (Root:=Root) (α:=ℕ) (X:=ℝ) n)
        {ω | f n ω = A} := by
    exact (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n) (measurableSet_singleton A)
  refine (measure_mono_ae (μ:=P) ?_).trans
    (measure_adapted_sum_coordinate_observable_le_rate μ n L hL (f n) hf g hg hLp mean second rate hrate hs hfirst hsecond)
  filter_upwards [hlf] with ω hw hω
  have hd (p) (hp : p ∈ f n ω) : p.2.length = n :=
    RootIndexed.selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n ω p hp
  refine ⟨hω.1,fun p hp => (hd p hp).symm.le, ?_⟩
  have hgrowth := selectedPopulationTotalizedWithCapacity_card_succ_ge_min_slotCount
    capacity roots initial ω n (fun p => slots (ω p.1 p.2))
    (fun p hp => RootIndexed.selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n ω p hp)
    (fun p _ => hw p) (fun p _ i hi => hslots _ i hi)
  have hgrowthR : min (capacity (n+1) : ℝ) (∑ p ∈ f n ω, g (ω p.1 p.2)) ≤
      ((f (n+1) ω).card : ℝ) := by
    simp_rw [hgcard]
    dsimp [f]
    exact_mod_cast hgrowth
  have hfail : ((f (n+1) ω).card : ℝ) < min (capacity (n+1) : ℝ) (((f n ω).card : ℝ)*rate) := hω.2
  have hcontra := hgrowthR.trans_lt hfail
  by_contra! h
  exact (not_lt_of_ge (min_le_min le_rfl h.le)) hcontra

/-- If the next capacity can accommodate every eligible child under a finite
reproduction bound, no child is removed by selection. -/
theorem selectedPopulationTotalizedWithCapacity_succ_eq_children_of_boundedGrowth
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : StepField Root α ℝ) (n B : ℕ)
    (slots : RootIndexed.TreeNode Root α → Finset α)
    (hroots : roots.card ≤ capacity 0)
    (hcover : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      ∀ i, survive (field p.1 p.2) i → i ∈ slots p)
    (hB : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field,
      (slots p).card ≤ B)
    (hgap : B * capacity n ≤ capacity (n+1)) :
    (↑(selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field) :
      Set (RootIndexed.TreeNode Root α)) =
      Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity capacity roots initial id id n field) field := by
  classical
  let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n field
  let C := Combinatorics.Branching.Population.childrenAtGeneration n S field
  let T := (S.sigma slots).image fun q => RootIndexed.childAddress q.1 q.2
  have hCT : C ⊆ (↑T : Set _) := by
    intro q hq
    obtain ⟨p,hp,_,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n S field q).mp hq
    exact Finset.mem_image.mpr ⟨⟨p,i⟩,Finset.mem_sigma.mpr ⟨hp,hcover p hp i hi⟩,rfl⟩
  have hfinite : C.Finite := T.finite_toSet.subset hCT
  have hcard : hfinite.toFinset.card ≤ capacity (n+1) := by
    calc
      _ ≤ T.card := Finset.card_le_card fun q hq => hCT (hfinite.mem_toFinset.mp hq)
      _ ≤ (S.sigma slots).card := Finset.card_image_le
      _ = ∑ p ∈ S, (slots p).card := Finset.card_sigma _ _
      _ ≤ ∑ _p ∈ S, B := Finset.sum_le_sum fun p hp => hB p hp
      _ = B * S.card := by simp [Nat.mul_comm]
      _ ≤ B * capacity n := Nat.mul_le_mul_left _
        (selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id hroots n field)
      _ ≤ capacity (n+1) := hgap
  have hgood : IsLowerFiniteBy (observedPositionAtGeneration initial id id (n+1) field) C :=
    fun p _ => hfinite.subset fun q hq => hq.1
  have hfirst := selectedPopulationTotalizedWithCapacity_succ_spec
    capacity roots initial id id n field hgood
  let U := selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field
  have hsub : U ⊆ hfinite.toFinset :=
    fun q hq => hfinite.mem_toFinset.mpr (hfirst.subset hq)
  have heq : U.card = hfinite.toFinset.card := by
    rw [hfirst.card_finite hfinite, min_eq_right hcard]
  have hEq : U = hfinite.toFinset := Finset.eq_of_subset_of_card_le hsub heq.ge
  change (↑U : Set _) = C
  rw [hEq, Set.Finite.coe_toFinset]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
