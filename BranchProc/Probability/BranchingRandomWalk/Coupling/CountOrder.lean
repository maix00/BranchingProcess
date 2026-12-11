/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.ForwardBarrierTrajectory
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.ParameterizedRootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Continuation
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.FixedFamily
public import Mathlib.Order.Sum.Order
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.NestedRoots

/-! # Sublevel counts and spatial comparison for variable capacities -/

@[expose] public section

open BranchProc BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Branching.Selection.Coupling
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical ENNReal Topology
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
set_option backward.isDefEq.respectTransparency false

noncomputable def selectedCapacitySublevelCount {Root : Type*}
    [DecidableEq Root] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (C : ℕ → ℕ) (A : Finset Root) (initial : Root → ℝ) (n : ℕ) (x : ℝ)
    (ω : RootIndexed.StepField Root ℕ ℝ) : ℕ :=
  ((RootIndexed.selectedPopulationTotalizedWithCapacity C A initial id id n ω).filter
    (fun p => RootIndexed.position initial id ω p.1 p.2 ≤ x)).card

theorem measurable_selectedCapacitySublevelCount {Root : Type*}
    [DecidableEq Root] [Countable Root] [MeasurableSpace (RootIndexed.TreeNode Root ℕ)]
    [Countable (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (C : ℕ → ℕ) (A : Finset Root) (initial : Root → ℝ) (n : ℕ) (x : ℝ) :
    Measurable (selectedCapacitySublevelCount C A initial n x) := by
  have hS := (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted (α:=ℕ) C A initial id measurable_id id measurable_id n).mono
    (RootIndexed.stepFiltration.le n) le_rfl
  have htest (p : RootIndexed.TreeNode Root ℕ) : Measurable (fun ω => RootIndexed.position initial id ω p.1 p.2 ≤ x) := by
    apply measurableSet_setOfPred.mp
    exact measurableSet_le ((RootIndexed.position_measurable initial id measurable_id p.1 p.2).mono
      (RootIndexed.stepFiltration.le p.2.length) le_rfl) measurable_const
  exact (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter hS
    (fun ω p => RootIndexed.position initial id ω p.1 p.2 ≤ x) htest)

/-- The order of the two sublevel counts yields opposite upper-tail and
lower-tail probability comparisons under the two common product laws. -/
theorem measure_selectedCapacitySublevelCount_order
    {Root : Type*} [Countable Root] [DecidableEq Root]
    [MeasurableSpace (RootIndexed.TreeNode Root ℕ)] [Countable (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (C D : ℕ → ℕ) (A B : Finset Root) (initial : Root → ℝ)
    (f : Root → Root) (hmap : Set.MapsTo f (↑A : Set Root) B)
    (hinj : Set.InjOn f (↑A : Set Root))
    (hpos : ∀ r ∈ A, initial (f r) ≤ initial r)
    (hA : A.card ≤ C 0) (hC : ∀ n, C n ≤ D n) (n m : ℕ) (x : ℝ) :
    let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
    Q {ω | m ≤ selectedCapacitySublevelCount C A initial n x ω} ≤
      Q {ω | m ≤ selectedCapacitySublevelCount D B initial n x ω} ∧
    Q {ω | selectedCapacitySublevelCount D B initial n x ω < m} ≤
      Q {ω | selectedCapacitySublevelCount C A initial n x ω < m} := by
  dsimp only
  obtain ⟨V,hV,hVlaw,hLlaw,hcomp⟩ :=
    exists_selected_capacity_trajectory_comparison μ hb C D A B initial f hmap hinj hpos hA hC
  let P := RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ
  let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
  let L : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ := RootIndexed.StepField.left
  have hL : Measurable L := measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl r)
  change P.map V = Q at hVlaw
  change P.map L = Q at hLlaw
  let X := selectedCapacitySublevelCount C A initial n x
  let Y := selectedCapacitySublevelCount D B initial n x
  have hX := measurable_selectedCapacitySublevelCount C A initial n x
  have hY := measurable_selectedCapacitySublevelCount D B initial n x
  have hxy : ∀ᵐ ω ∂P, X (L ω) ≤ Y (V ω) := hcomp.mono (fun ω h => h n x)
  constructor
  · have h1 : Q {ω | m ≤ X ω} = P (L ⁻¹' {ω | m ≤ X ω}) := by
      rw [← hLlaw,Measure.map_apply hL (measurableSet_le measurable_const hX)]
    have h2 : Q {ω | m ≤ Y ω} = P (V ⁻¹' {ω | m ≤ Y ω}) := by
      rw [← hVlaw,Measure.map_apply hV (measurableSet_le measurable_const hY)]
    change Q {ω | m ≤ X ω} ≤ Q {ω | m ≤ Y ω}
    rw [h1,h2]
    apply measure_mono_ae
    filter_upwards [hxy] with ω hω hm
    exact hm.trans hω
  · have h1 : Q {ω | Y ω < m} = P (V ⁻¹' {ω | Y ω < m}) := by
      rw [← hVlaw,Measure.map_apply hV (measurableSet_lt hY measurable_const)]
    have h2 : Q {ω | X ω < m} = P (L ⁻¹' {ω | X ω < m}) := by
      rw [← hLlaw,Measure.map_apply hL (measurableSet_lt hX measurable_const)]
    change Q {ω | Y ω < m} ≤ Q {ω | X ω < m}
    rw [h1,h2]
    apply measure_mono_ae
    filter_upwards [hxy] with ω hω hm
    exact hω.trans_lt hm


/-- The sublevel-count distribution is unchanged by an injective relabeling
preserving canonical ties. -/
theorem map_selectedCapacitySublevelCount_relabel
    {Root κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq Root] [Countable Root]
    [MeasurableSpace (RootIndexed.TreeNode Root ℕ)] [Countable (RootIndexed.TreeNode Root ℕ)]
    [MeasurableSpace (RootIndexed.TreeNode κ ℕ)] [Countable (RootIndexed.TreeNode κ ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)] [LinearOrder (RootIndexed.TreeNode κ ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (f : κ → Root) (hf : Function.Injective f)
    (horder : ∀ p q : RootIndexed.TreeNode κ ℕ, p < q ↔ (f p.1,p.2) < (f q.1,q.2))
    (C : ℕ → ℕ) (initial : Root → ℝ) (H : ℕ) (x : ℝ) :
    (RootIndexed.stepFieldLaw (Root:=Root) μ).map
        (selectedCapacitySublevelCount C (Finset.univ.image f) initial H x) =
      (RootIndexed.stepFieldLaw (Root:=κ) μ).map
        (selectedCapacitySublevelCount C Finset.univ (initial ∘ f) H x) := by
  classical
  let roots (i : κ) : RootIndexed.TreeNode Root ℕ := (f i,[])
  let T := RootIndexed.subtreeStepFieldVector (X:=ℝ) roots
  have hinj : Function.Injective roots := fun _ _ he => hf (congrArg Prod.fst he)
  have hlaw : (RootIndexed.stepFieldLaw (Root:=Root) μ).map T =
      RootIndexed.stepFieldLaw (Root:=κ) μ := RootIndexed.subtreeStepFieldVector_law μ roots (fun _ => rfl) hinj
  have hm : Measurable T := RootIndexed.subtreeStepFieldVector_measurable roots
  rw [← hlaw,Measure.map_map (measurable_selectedCapacitySublevelCount C Finset.univ (initial ∘ f) H x) hm]
  congr 1
  funext ω
  have hcover : Finset.univ.image roots = RootIndexed.selectedPopulationTotalizedWithCapacity
      C (Finset.univ.image f) initial id id 0 ω := by
    ext p
    simp [RootIndexed.selectedPopulationTotalizedWithCapacity,RootIndexed.mem_initialPopulation_iff,
      Finset.mem_image,roots,eq_comm]
  have hinit : RootIndexed.subtreeInitialPosition initial id ω roots = initial ∘ f := by
    funext i
    simp [RootIndexed.subtreeInitialPosition,roots,RootIndexed.position,RootIndexed.displace]
  have hp := RootIndexed.selectedPopulationTotalizedWithCapacity_eq_image_subtrees
    C (Finset.univ.image f) initial id id ω 0 roots (fun _ => rfl) hinj (by convert hcover using 1 <;> congr <;> apply Subsingleton.elim)
    (by simpa [roots] using horder) H
  rw [hinit] at hp
  simp only [Nat.zero_add,roots,List.nil_append] at hp
  have hpop : RootIndexed.selectedPopulationTotalizedWithCapacity C (Finset.univ.image f) initial id id H ω =
      (RootIndexed.selectedPopulationTotalizedWithCapacity C Finset.univ (initial ∘ f) id id H (T ω)).image
        (fun p => (f p.1,p.2)) := by
    convert hp using 1 <;> congr <;> apply Subsingleton.elim
  unfold selectedCapacitySublevelCount
  change _ = ((RootIndexed.selectedPopulationTotalizedWithCapacity C Finset.univ (initial ∘ f) id id H (T ω)).filter _).card
  rw [hpop,Finset.filter_image]
  rw [Finset.card_image_of_injective]
  · congr 1
  · intro p q h
    exact Prod.ext (hf (congrArg (fun x : RootIndexed.TreeNode Root ℕ => x.1) h))
      (congrArg (fun x : RootIndexed.TreeNode Root ℕ => x.2) h)


/-- Spatial count comparison for two independently labelled finite initial
clouds and deterministic capacity schedules. -/
theorem measure_selectedCapacitySublevelCount_order_of_cloudEmbedding
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    [MeasurableSpace (RootIndexed.TreeNode κ₁ ℕ)] [Countable (RootIndexed.TreeNode κ₁ ℕ)]
    [MeasurableSpace (RootIndexed.TreeNode κ₂ ℕ)] [Countable (RootIndexed.TreeNode κ₂ ℕ)]
    [LinearOrder (RootIndexed.TreeNode κ₁ ℕ)] [LinearOrder (RootIndexed.TreeNode κ₂ ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (C D : ℕ → ℕ) (hsize : Fintype.card κ₁ ≤ C 0) (hC : ∀ n, C n ≤ D n)
    (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) (matchRoot : κ₁ ↪ κ₂)
    (hpos : ∀ i, x₂ (matchRoot i) ≤ x₁ i) (n m : ℕ) (x : ℝ) :
    let Q₁ := RootIndexed.stepFieldLaw (Root:=κ₁) μ
    let Q₂ := RootIndexed.stepFieldLaw (Root:=κ₂) μ
    Q₁ {ω | m ≤ selectedCapacitySublevelCount C Finset.univ x₁ n x ω} ≤
      Q₂ {ω | m ≤ selectedCapacitySublevelCount D Finset.univ x₂ n x ω} ∧
    Q₂ {ω | selectedCapacitySublevelCount D Finset.univ x₂ n x ω < m} ≤
      Q₁ {ω | selectedCapacitySublevelCount C Finset.univ x₁ n x ω < m} := by
  classical
  dsimp only
  let tag (p : RootIndexed.TreeNode (κ₁ ⊕ κ₂) ℕ) :
      (RootIndexed.TreeNode κ₁ ℕ) ⊕ₗ (RootIndexed.TreeNode κ₂ ℕ) :=
    match p.1 with
    | .inl i => toLex (Sum.inl (i,p.2))
    | .inr i => toLex (Sum.inr (i,p.2))
  have htag : Function.Injective tag := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    cases i <;> cases j <;> simp_all [tag,toLex.injective.eq_iff,Prod.mk.injEq]
  let _ : LinearOrder (RootIndexed.TreeNode (κ₁ ⊕ κ₂) ℕ) := LinearOrder.lift' tag htag
  let _ : MeasurableSpace (RootIndexed.TreeNode (κ₁ ⊕ κ₂) ℕ) := ⊤
  let initial := Sum.elim x₁ x₂
  have hl (p q : RootIndexed.TreeNode κ₁ ℕ) :
      p < q ↔ ((Sum.inl p.1 : κ₁ ⊕ κ₂),p.2) < (Sum.inl q.1,q.2) := by
    change p < q ↔ toLex (Sum.inl p : RootIndexed.TreeNode κ₁ ℕ ⊕ RootIndexed.TreeNode κ₂ ℕ) < toLex (Sum.inl q)
    exact Sum.Lex.inl_lt_inl_iff.symm
  have hr (p q : RootIndexed.TreeNode κ₂ ℕ) :
      p < q ↔ ((Sum.inr p.1 : κ₁ ⊕ κ₂),p.2) < (Sum.inr q.1,q.2) := by
    change p < q ↔ toLex (Sum.inr p : RootIndexed.TreeNode κ₁ ℕ ⊕ RootIndexed.TreeNode κ₂ ℕ) < toLex (Sum.inr q)
    exact Sum.Lex.inr_lt_inr_iff.symm
  let A : Finset (κ₁ ⊕ κ₂) := Finset.univ.image Sum.inl
  let B : Finset (κ₁ ⊕ κ₂) := Finset.univ.image Sum.inr
  let assign : κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ := Sum.elim (Sum.inr ∘ matchRoot) Sum.inr
  have hA : A.card ≤ C 0 := by simpa [A,Finset.card_image_of_injective _ Sum.inl_injective] using hsize
  have hmap : Set.MapsTo assign (↑A : Set (κ₁ ⊕ κ₂)) ↑B := by
    rintro _ hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨matchRoot i,Finset.mem_univ _,rfl⟩
  have hinj : Set.InjOn assign (↑A : Set (κ₁ ⊕ κ₂)) := by
    rintro _ hp _ hq heq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg Sum.inl (matchRoot.injective (Sum.inr_injective heq))
  have hpos' : ∀ r ∈ A, initial (assign r) ≤ initial r := by
    rintro _ hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hpos i
  have ho := measure_selectedCapacitySublevelCount_order μ hb C D A B initial assign hmap hinj hpos' hA hC n m x
  let Q := RootIndexed.stepFieldLaw (Root:=κ₁ ⊕ κ₂) μ
  let X := selectedCapacitySublevelCount C A initial n x
  let Y := selectedCapacitySublevelCount D B initial n x
  let X₁ := selectedCapacitySublevelCount C (Finset.univ : Finset κ₁) x₁ n x
  let Y₂ := selectedCapacitySublevelCount D (Finset.univ : Finset κ₂) x₂ n x
  have hmL : Q.map X = (RootIndexed.stepFieldLaw (Root:=κ₁) μ).map X₁ :=
    map_selectedCapacitySublevelCount_relabel μ Sum.inl Sum.inl_injective hl C initial n x
  have hmR : Q.map Y = (RootIndexed.stepFieldLaw (Root:=κ₂) μ).map Y₂ :=
    map_selectedCapacitySublevelCount_relabel μ Sum.inr Sum.inr_injective hr D initial n x
  have hX : Measurable X := measurable_selectedCapacitySublevelCount C A initial n x
  have hY : Measurable Y := measurable_selectedCapacitySublevelCount D B initial n x
  have hX₁ : Measurable X₁ := measurable_selectedCapacitySublevelCount C Finset.univ x₁ n x
  have hY₂ : Measurable Y₂ := measurable_selectedCapacitySublevelCount D Finset.univ x₂ n x
  have hlawL (s : Set ℕ) (hs : MeasurableSet s) : Q (X ⁻¹' s) =
      (RootIndexed.stepFieldLaw (Root:=κ₁) μ) (X₁ ⁻¹' s) := by
    rw [← Measure.map_apply hX hs,hmL,Measure.map_apply hX₁ hs]
  have hlawR (s : Set ℕ) (hs : MeasurableSet s) : Q (Y ⁻¹' s) =
      (RootIndexed.stepFieldLaw (Root:=κ₂) μ) (Y₂ ⁻¹' s) := by
    rw [← Measure.map_apply hY hs,hmR,Measure.map_apply hY₂ hs]
  constructor
  · have h := ho.1
    change Q (X ⁻¹' Set.Ici m) ≤ Q (Y ⁻¹' Set.Ici m) at h
    rw [hlawL _ measurableSet_Ici,hlawR _ measurableSet_Ici] at h
    exact h
  · have h := ho.2
    change Q (Y ⁻¹' Set.Iio m) ≤ Q (X ⁻¹' Set.Iio m) at h
    rw [hlawL _ measurableSet_Iio,hlawR _ measurableSet_Iio] at h
    exact h

theorem selectedCapacitySublevelCount_add_initial {Root : Type*}
    [DecidableEq Root] [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (C : ℕ → ℕ) (A : Finset Root) (initial : Root → ℝ) (n : ℕ) (x c : ℝ)
    (ω : RootIndexed.StepField Root ℕ ℝ) :
    selectedCapacitySublevelCount C A (fun r => initial r+c) n (x+c) ω =
      selectedCapacitySublevelCount C A initial n x ω := by
  unfold selectedCapacitySublevelCount
  have heq : RootIndexed.selectedPopulationTotalizedWithCapacity C A (fun r => initial r+c) id id n ω =
      RootIndexed.selectedPopulationTotalizedWithCapacity C A initial id id n ω := by
    convert RootIndexed.selectedPopulationTotalizedWithCapacity_add_initial C A initial id ω c n using 1 <;> congr <;> apply Subsingleton.elim
  rw [heq]
  congr 1
  ext p
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [RootIndexed.position]
  have h : initial p.1+c+RootIndexed.displace id ω p.1 p.2 =
      initial p.1+RootIndexed.displace id ω p.1 p.2+c := by ring
  rw [h,add_le_add_iff_right]

theorem measurable_selectedCapacitySublevelCount_parameterized
    {Root : Type*} [DecidableEq Root] [Countable Root]
    [MeasurableSpace (RootIndexed.TreeNode Root ℕ)] [Countable (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (C : ℕ → ℕ) (A : Finset Root) (n : ℕ)
    (threshold : (Root → ℝ) → ℝ) (ht : Measurable threshold) :
    Measurable (fun p : (Root → ℝ) × RootIndexed.StepField Root ℕ ℝ =>
      selectedCapacitySublevelCount C A p.1 n (threshold p.1) p.2) := by
  have hS := RootIndexed.measurable_selectedPopulationTotalizedWithCapacity_withInitialPosition (α:=ℕ) C A n
  have htest (q : RootIndexed.TreeNode Root ℕ) :
      Measurable (fun p : (Root → ℝ) × RootIndexed.StepField Root ℕ ℝ =>
        RootIndexed.position p.1 id p.2 q.1 q.2 ≤ threshold p.1) := by
    apply measurableSet_setOfPred.mp
    have hpos := RootIndexed.measurable_observedPositionAtGeneration_withInitialPosition q.2.length q
    have hpos' : Measurable (fun p : (Root → ℝ) × RootIndexed.StepField Root ℕ ℝ =>
        RootIndexed.position p.1 id p.2 q.1 q.2) := by
      simpa [RootIndexed.observedPositionAtGeneration,RootIndexed.positionAtGeneration] using hpos
    exact measurableSet_le hpos' (ht.comp measurable_fst)
  exact (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter hS
    (fun p q => RootIndexed.position p.1 id p.2 q.1 q.2 ≤ threshold p.1) htest)

/-- Conditional count comparison integrated over an arbitrary law of the
initial position vector; the reference starts with all particles at zero. -/
theorem measure_prod_selectedCapacitySublevelCount_ge_le
    (N : ℕ) [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (C : ℕ → ℕ) (hC : N ≤ C 0) (H m : ℕ) (z : ℝ)
    (l : (Fin N → ℝ) → ℝ) (hl : Measurable l) (hlo : ∀ x i, l x ≤ x i) :
    let Q := RootIndexed.stepFieldLaw (Root:=Fin N) μ
    (ν.prod Q) {p | m ≤ selectedCapacitySublevelCount C Finset.univ p.1 H (l p.1+z) p.2} ≤
      Q {ω | m ≤ selectedCapacitySublevelCount C Finset.univ (fun _ => 0) H z ω} := by
  dsimp only
  let Q := RootIndexed.stepFieldLaw (Root:=Fin N) μ
  let E : Set ((Fin N → ℝ) × RootIndexed.StepField (Fin N) ℕ ℝ) :=
    {p | m ≤ selectedCapacitySublevelCount C Finset.univ p.1 H (l p.1+z) p.2}
  let B : Set (RootIndexed.StepField (Fin N) ℕ ℝ) :=
    {ω | m ≤ selectedCapacitySublevelCount C Finset.univ (fun _ => 0) H z ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (measurable_selectedCapacitySublevelCount_parameterized C Finset.univ H (fun x => l x+z) (hl.add_const _))
  change ν.prod Q E ≤ Q B
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ x, Q B ∂ν := by
      apply lintegral_mono
      intro x
      have h := (measure_selectedCapacitySublevelCount_order_of_cloudEmbedding μ hb C C
        (by simpa using hC) (fun _=>le_rfl) x (fun _=>l x) (Function.Embedding.refl (Fin N))
        (hlo x) H m (l x+z)).1
      apply h.trans_eq
      congr 1
      ext ω
      change m ≤ selectedCapacitySublevelCount C Finset.univ (fun _=>l x) H (l x+z) ω ↔
        m ≤ selectedCapacitySublevelCount C Finset.univ (fun _=>0) H z ω
      rw [show l x+z=z+l x by ring]
      simpa only [zero_add] using Iff.of_eq (congrArg (fun c : ℕ => m ≤ c)
        (selectedCapacitySublevelCount_add_initial C Finset.univ (fun _ => 0) H z (l x) ω))
    _ = Q B := by simp

/-- The dual conditional lower tail uses an upper bound on the initial positions. -/
theorem measure_prod_selectedCapacitySublevelCount_lt_le
    (N : ℕ) [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (C : ℕ → ℕ) (hC : N ≤ C 0) (H m : ℕ) (z : ℝ)
    (u : (Fin N → ℝ) → ℝ) (hu : Measurable u) (hup : ∀ x i, x i ≤ u x) :
    let Q := RootIndexed.stepFieldLaw (Root:=Fin N) μ
    (ν.prod Q) {p | selectedCapacitySublevelCount C Finset.univ p.1 H (u p.1+z) p.2 < m} ≤
      Q {ω | selectedCapacitySublevelCount C Finset.univ (fun _ => 0) H z ω < m} := by
  dsimp only
  let Q := RootIndexed.stepFieldLaw (Root:=Fin N) μ
  let E : Set ((Fin N → ℝ) × RootIndexed.StepField (Fin N) ℕ ℝ) :=
    {p | selectedCapacitySublevelCount C Finset.univ p.1 H (u p.1+z) p.2 < m}
  let B : Set (RootIndexed.StepField (Fin N) ℕ ℝ) :=
    {ω | selectedCapacitySublevelCount C Finset.univ (fun _ => 0) H z ω < m}
  have hE : MeasurableSet E := measurableSet_lt
    (measurable_selectedCapacitySublevelCount_parameterized C Finset.univ H (fun x => u x+z) (hu.add_const _)) measurable_const
  change ν.prod Q E ≤ Q B
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ x, Q B ∂ν := by
      apply lintegral_mono
      intro x
      have h := (measure_selectedCapacitySublevelCount_order_of_cloudEmbedding μ hb C C
        (by simpa using hC) (fun _=>le_rfl) (fun _=>u x) x (Function.Embedding.refl (Fin N))
        (hup x) H m (u x+z)).2
      apply h.trans_eq
      congr 1
      ext ω
      change selectedCapacitySublevelCount C Finset.univ (fun _=>u x) H (u x+z) ω < m ↔
        selectedCapacitySublevelCount C Finset.univ (fun _=>0) H z ω < m
      rw [show u x+z=z+u x by ring]
      simpa only [zero_add] using Iff.of_eq (congrArg (fun c : ℕ => c<m)
        (selectedCapacitySublevelCount_add_initial C Finset.univ (fun _ => 0) H z (u x) ω))
    _ = Q B := by simp

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
