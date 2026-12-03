/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Observation.Ranked
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Transition
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Transition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace BranchProc

/-!
# Conditional position transitions of the actual selected population

## Public declarations

- `RootIndexed.selectedPopulationPositionsByRank_transition`: the same
  conditional transition identity without fixing a population cell, for any
  initial population of size at most N and every event in the generation past.

- `RootIndexed.selectedPopulationPositionsByRank_transition_on_cell`: on
  every generation-n past event and fixed population cell with at most N
  active parents, the next ordered position law is the canonical N-selection
  kernel applied to the current ordered positions. The identity is an integral
  against the restricted original field law; no division by a cell's probability
  or regular conditional-distribution assumption is used. The offspring law
  needs only a.s. finite left sublevels. Empty cells and under-capacity states
  are included, and all child slots and position multiplicities are retained.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Branching.Population _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open scoped _root_.ENNReal

set_option maxHeartbeats 800000 in
/-- The actual full-candidate process has the canonical position transition
on each population cell, even after restriction to any event in its past. -/
theorem selectedPopulationPositionsByRank_transition_on_cell
    {Root α : Type*} [Countable Root] [Countable α]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (n : ℕ)
    (parents : Finset (RootIndexed.TreeNode Root α))
    [LinearOrder (parents × α)] [LinearOrder (Fin N × α)]
    (hdepth : ∀ p ∈ parents, p.2.length = n) (hcard : parents.card ≤ N)
    (A : Set (StepField Root α ℝ))
    (hA : MeasurableSet[stepFiltration (Root := Root) (α := α) (X := ℝ) n] A)
    (B : Set (Fin N → Option ℝ)) (hB : MeasurableSet B) :
    (((stepFieldLaw (Root := Root) μ).restrict
        (A ∩ {field | selectedPopulationTotalized N roots initial id id n field = parents})).map
        (fun field => fun i : Fin N =>
          selectedPopulationPositionsByRank N roots initial (n + 1) field i.val)) B =
      ∫⁻ field, transitionKernel N μ
        (fun i => selectedPopulationPositionsByRank N roots initial n field i.val) B
        ∂(stepFieldLaw (Root := Root) μ).restrict
          (A ∩ {field | selectedPopulationTotalized N roots initial id id n field = parents}) := by
  let _ : MeasurableSpace (RootIndexed.TreeNode Root α) := ⊤
  let P := stepFieldLaw (Root := Root) μ
  let F := stepFiltration (Root := Root) (α := α) (X := ℝ)
  let E : Set (StepField Root α ℝ) :=
    A ∩ {field | selectedPopulationTotalized N roots initial id id n field = parents}
  let positions : StepField Root α ℝ → RootIndexed.TreeNode Root α → ℝ :=
    observedPositionAtGeneration initial id id n
  let batch : StepField Root α ℝ → parents → Step α ℝ := fun field p => field p.1.1 p.1.2
  let nextPositions : ((RootIndexed.TreeNode Root α → ℝ) × (parents → Step α ℝ)) →
      Fin N → Option ℝ := fun xb i =>
    selectedOffspringPositions N (fun (p : parents) z => some (xb.1 p + z)) xb.2 i.val
  let state : (RootIndexed.TreeNode Root α → ℝ) → Fin N → Option ℝ :=
    fun x i => valueAtRankBy? x parents i.val
  have hEpast : MeasurableSet[F n] E :=
    hA.inter ((selectedPopulationTotalized_adapted (α := α)
      N roots initial id measurable_id id measurable_id n) (measurableSet_singleton parents))
  have hE : MeasurableSet E := (F.le n) _ hEpast
  have hpast : Measurable[F n] positions := by
    let _ : MeasurableSpace (StepField Root α ℝ) := F n
    exact Measurable.of_eval fun p =>
      positionAtGeneration_measurable initial id measurable_id n p.1 p.2
  have hpositions : Measurable positions := hpast.mono (F.le n) le_rfl
  have hbatch : Measurable batch := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  have hnext : Measurable nextPositions := by
    have hm : Measurable (fun xb : (RootIndexed.TreeNode Root α → ℝ) × (parents → Step α ℝ) =>
        selectedOffspringPositions N (fun (p : parents) z => some (xb.1 p + z)) xb.2) := by
      apply measurable_selectedOffspringPositions_with_update
      · intro p
        exact measurable_option_some.comp
          (((measurable_pi_apply p.1).comp (measurable_fst.comp measurable_fst)).add measurable_snd)
      · exact measurable_snd
    exact Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hm
  have hstate : Measurable state := by
    apply Measurable.of_eval
    intro i
    have hv (p : RootIndexed.TreeNode Root α) :
        Measurable (fun x : RootIndexed.TreeNode Root α → ℝ => x p) := measurable_pi_apply p
    have hc : Measurable (fun _ : RootIndexed.TreeNode Root α → ℝ => parents) := measurable_const
    exact measurable_valueAtRankBy? (fun (x : RootIndexed.TreeNode Root α → ℝ) p => x p)
      (fun _ => parents) (fun s => hc (measurableSet_singleton s)) (Set.to_countable _)
      (measurable_valueKey_lt _ hv) hv i.val
  have hμ : μ {ξ | ξ.IsLeftLocallyFinite} = 1 := by
    simpa using (ae_mem_iff_measure_eq
      (Step.measurableSet_isLeftLocallyFinite (ι := α)).nullMeasurableSet).mp hfinite
  have hfield := stepFieldLaw_ae_all_of_measure_one (Root := Root)
    (Step.measurableSet_isLeftLocallyFinite (ι := α)) μ hμ
  have heq : ∀ᵐ field ∂P.restrict E,
      (fun i : Fin N => selectedPopulationPositionsByRank N roots initial (n + 1) field i.val) =
        nextPositions (positions field, batch field) := by
    filter_upwards [ae_restrict_of_ae hfield, ae_restrict_mem hE] with field hf he
    have hpop := he.2
    have hsucc := selectedPopulationPositionsByRank_succ_on_cell N roots initial n parents field hpop
      (fun p _ => hf p.1 p.2)
    have hu : (fun (p : parents) z => some (position initial id field p.1.1 p.1.2 + z)) =
        (fun (p : parents) z => some (positions field p + z)) := by
      funext p z
      simp only [positions, observedPositionAtGeneration, positionAtGeneration,
        hdepth p.1 p.2, ↓reduceIte, id_eq]
    rw [hu] at hsucc
    exact congrArg (fun v : ℕ → Option ℝ => fun i : Fin N => v i.val) hsucc
  have hjoint := selectedPopulationTotalized_batchLaw_on_cell μ N roots initial id measurable_id
    n parents hdepth positions hpast A hA
  have hmap := congrArg (fun η => η.map nextPositions) hjoint
  rw [Measure.map_map hnext (hpositions.prodMk hbatch)] at hmap
  have hnextLaw : (P.restrict E).map
      (fun field => fun i : Fin N => selectedPopulationPositionsByRank N roots initial (n + 1) field i.val) =
        (((P.restrict E).map positions).prod (Measure.pi fun _ : parents => μ)).map nextPositions :=
    (Measure.map_congr heq).trans hmap
  change ((P.restrict E).map
    (fun field => fun i : Fin N => selectedPopulationPositionsByRank N roots initial (n + 1) field i.val)) B = _
  rw [hnextLaw, Measure.map_apply hnext hB, Measure.prod_apply (hnext hB)]
  have hk x : (Measure.pi fun _ : parents => μ) (Prod.mk x ⁻¹' nextPositions ⁻¹' B) =
      transitionKernel N μ (state x) B := by
    have hm : Measurable (fun b => nextPositions (x, b)) := hnext.comp measurable_prodMk_left
    change (Measure.pi fun _ : parents => μ) ((fun b => nextPositions (x, b)) ⁻¹' B) = _
    rw [← Measure.map_apply hm hB]
    exact (congrArg (fun η : Measure (Fin N → Option ℝ) => η B)
      (transitionKernel_eq_activeBatch N parents hcard μ hfinite x)).symm
  simp_rw [hk]
  have hkernelMeas : Measurable (fun x : RootIndexed.TreeNode Root α → ℝ =>
      transitionKernel N μ (state x) B) :=
    ((transitionKernel N μ).measurable_coe hB).comp hstate
  rw [lintegral_map hkernelMeas hpositions]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hE] with field he
  have hst : state (positions field) =
      fun i : Fin N => selectedPopulationPositionsByRank N roots initial n field i.val := by
    funext i
    change valueAtRankBy? (positions field) parents i.val =
      valueAtRankBy? (positions field) (selectedPopulationTotalized N roots initial id id n field) i.val
    rw [he.2]
  exact congrArg (fun x : Fin N → Option ℝ => transitionKernel N μ x B) hst

set_option maxHeartbeats 800000 in
/-- Every past-event restriction of the actual position process obeys the
canonical transition kernel. Only the initial cardinality and a.s. left-finite
offspring are needed; extinction, ties and infinite candidate families are allowed. -/
theorem selectedPopulationPositionsByRank_transition
    {Root α : Type*} [Countable Root] [Countable α]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (N : ℕ) [LinearOrder (Fin N × α)]
    (roots : Finset Root) (hroots : roots.card ≤ N) (initial : Root → ℝ) (n : ℕ)
    (A : Set (StepField Root α ℝ))
    (hA : MeasurableSet[stepFiltration (Root := Root) (α := α) (X := ℝ) n] A)
    (B : Set (Fin N → Option ℝ)) (hB : MeasurableSet B) :
    (((stepFieldLaw (Root := Root) μ).restrict A).map
        (fun field => fun i : Fin N =>
          selectedPopulationPositionsByRank N roots initial (n + 1) field i.val)) B =
      ∫⁻ field, transitionKernel N μ
        (fun i => selectedPopulationPositionsByRank N roots initial n field i.val) B
        ∂(stepFieldLaw (Root := Root) μ).restrict A := by
  let _ : MeasurableSpace (RootIndexed.TreeNode Root α) := ⊤
  let P := stepFieldLaw (Root := Root) μ
  let F := stepFiltration (Root := Root) (α := α) (X := ℝ)
  let C (s : Finset (RootIndexed.TreeNode Root α)) : Set (StepField Root α ℝ) :=
    {field | selectedPopulationTotalized N roots initial id id n field = s}
  have hAfull : MeasurableSet A := (F.le n) _ hA
  have hC s : MeasurableSet (C s) :=
    ((selectedPopulationTotalized_adapted (α := α) N roots initial id measurable_id id measurable_id n).mono
      (F.le n) le_rfl) (measurableSet_singleton s)
  have hcover : (⋃ s : Finset (RootIndexed.TreeNode Root α), A ∩ C s) = A := by
    ext field
    simp [C]
  have hdisj : Pairwise (fun s t : Finset (RootIndexed.TreeNode Root α) =>
      Disjoint (A ∩ C s) (A ∩ C t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro field hs ht
    exact hst (hs.2.symm.trans ht.2)
  have hsplit : P.restrict A =
      Measure.sum (fun s : Finset (RootIndexed.TreeNode Root α) => P.restrict (A ∩ C s)) := by
    rw [← Measure.restrict_iUnion hdisj (fun s => hAfull.inter (hC s)), hcover]
  have hnext : Measurable (fun field => fun i : Fin N =>
      selectedPopulationPositionsByRank (α := α) N roots initial (n + 1) field i.val) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp
      (selectedPopulationPositionsByRank_measurable N roots initial (n + 1))
  change ((P.restrict A).map (fun field => fun i : Fin N =>
    selectedPopulationPositionsByRank N roots initial (n + 1) field i.val)) B = _
  rw [hsplit, Measure.map_sum hnext.aemeasurable, Measure.sum_apply _ hB, lintegral_sum_measure]
  apply tsum_congr
  intro parents
  by_cases hex : ∃ field, selectedPopulationTotalized N roots initial id id n field = parents
  · obtain ⟨field, hparents⟩ := hex
    have hdepth p (hp : p ∈ parents) : p.2.length = n :=
      selectedPopulationTotalized_depth N roots initial id id n field p (by rwa [hparents])
    have hcard : parents.card ≤ N := by
      rw [← hparents]
      exact selectedPopulationTotalized_card_le N roots initial id id hroots n field
    let child : parents × α → RootIndexed.TreeNode Root α :=
      fun q => Combinatorics.UlamHarris.RootIndexed.childAddress q.1.1 q.2
    have hinj : Function.Injective child := by
      intro q r hqr
      have heq : (q.1.1, q.2) = (r.1.1, r.2) :=
        Combinatorics.UlamHarris.RootIndexed.childAddress_joint_injective hqr
      exact Prod.ext
        (Subtype.ext (congrArg (fun z : RootIndexed.TreeNode Root α × α => z.1) heq))
        (congrArg (fun z : RootIndexed.TreeNode Root α × α => z.2) heq)
    let _ : LinearOrder (parents × α) := LinearOrder.lift' child hinj
    exact selectedPopulationPositionsByRank_transition_on_cell μ hfinite N roots initial n parents
      hdepth hcard A hA B hB
  · have hempty : C parents = ∅ := by
      ext field
      simp only [C, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hex ⟨field, h⟩
    simp [hempty]

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
