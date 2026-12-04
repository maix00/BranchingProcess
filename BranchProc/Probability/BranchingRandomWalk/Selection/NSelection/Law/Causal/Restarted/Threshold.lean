/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Overflow
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Coupling
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Lemmas.Coupling
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Lemmas.FirstNSpec

/-!
# Strict whole-population comparison through first overflow

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPosition_thresholdComparison_throughOverflow_ae`:
  on the existing coupled product field, at every positive generation up to
  first overflow, N auxiliary particles strictly below a imply that every
  particle of the actual installed N-selection trajectory is strictly below a,
  and that slice has exactly N particles.
  The same trajectory field already has the original full path law in
  `restartedRealPositionComparison_throughOverflow_ae`.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Corollary 4.2 and Lemma 4.8 p.18, reflected to left
selection. A capacity-sized subset is matched by the existing simultaneous
successor injection; cardinality exhausts the selected slice. This retains
strict inequalities at ties. No new process, law or moment is introduced.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open Combinatorics.UlamHarris Combinatorics.Branching
open Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
set_option backward.isDefEq.respectTransparency false

theorem RootIndexed.restartedRealPosition_thresholdComparison_throughOverflow_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (admissible : ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ k,
      IsLowerFiniteBy
        (RootIndexed.observedPositionAtGeneration initialPosition id id (k + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (RootIndexed.selectedPopulationTotalized N roots initialPosition id id k field) field))
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices)
    (initialInjection : ∀ field, Cloud.SliceDominatingMap id
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.left field))
        (hselectedBRWPopulationFiniteSlices.toFinset 0 field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField initialPosition
          (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionNSelectedBRWPopulation N roots
          initialPosition id (hselectedBRWPopulationFiniteSlices.toFinset) 0 field)) ())
 :
    let population := hselectedBRWPopulationFiniteSlices.toFinset
    let τ := finsetPopulationOverflowTime population N
    let V := RootIndexed.restartedRealPositionTrajectoryField N roots initialPosition id population
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ,
      ∀ k : ℕ, ((k+1 : ℕ) : WithTop ℕ) ≤ τ field → ∀ a : ℝ,
        N ≤ ((population (k+1) field).filter fun p =>
          RootIndexed.position initialPosition id (RootIndexed.StepField.left field) p.1 p.2 < a).card →
        (RootIndexed.selectedPopulationTotalized N roots initialPosition id id (k+1) (V field)).card=N ∧
        ∀ q ∈ RootIndexed.selectedPopulationTotalized N roots initialPosition id id (k+1) (V field),
          RootIndexed.position initialPosition id (V field) q.1 q.2 < a := by
  dsimp only
  let population := hselectedBRWPopulationFiniteSlices.toFinset
  let τ := finsetPopulationOverflowTime population N
  have hall := ae_all_iff.mpr (fun n => RootIndexed.restartedRealPositionCoupledInjection_ae
    μ N roots initialPosition admissible selectedBRWPopulation
    hselectedBRWPopulationFiniteSlices initialInjection n)
  have hspec := installedFirstN_spec_ae μ N roots initialPosition admissible
    selectedBRWPopulation hselectedBRWPopulationFiniteSlices
  filter_upwards [hall,hspec] with field hmatch hspec
  intro k hk a ha
  have hbefore : ∀ j < k, (population (j+1) field).card ≤ N := by
    intro j hj
    apply card_le_of_lt_finsetPopulationOverflowTime population N (j+1) field
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ hj)) hk
  obtain ⟨parents⟩ := hmatch k hbefore
  obtain ⟨Q,hQ,hcard⟩ := Finset.exists_subset_card_eq ha
  have hsub : Q ⊆ population (k+1) field := fun p hp => (Finset.mem_filter.mp (hQ hp)).1
  let f := RootIndexed.restartedRealPositionCoupledSuccessorInjection
    N roots initialPosition id selectedBRWPopulation hselectedBRWPopulationFiniteSlices
    k field Q hsub (by omega) (by
      rw [RootIndexed.restartedRealPositionNSelectedBRWPopulation_stage_stable
        N roots initialPosition id population k field]
      exact hspec k) parents
  let S := RootIndexed.restartedRealPositionNSelectedBRWField N roots initialPosition id population (k+1) field
  let T := RootIndexed.restartedRealPositionNSelectedBRWPopulation N roots initialPosition id population (k+1) field
  let V := RootIndexed.restartedRealPositionTrajectoryField N roots initialPosition id population field
  have hTcard : T.card ≤ N := (hspec k).card_le
  have himage : Q.image f = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
      exact f.mapsTo hr
    · rw [Finset.card_image_iff.mpr f.injOn,hcard]
      exact hTcard
  have hagree := RootIndexed.restartedRealPositionTrajectoryField_eq_stage
    N roots initialPosition id population field (k+1)
  have hpop : RootIndexed.selectedPopulationTotalized N roots initialPosition id id (k+1) V = T :=
    RootIndexed.adapted_eq_of_agree_before (k+1) _
      (RootIndexed.selectedPopulationTotalized_adapted N roots initialPosition id measurable_id id
        measurable_id (k+1)) V S hagree
  refine ⟨?_,?_⟩
  · rw [hpop,← himage,Finset.card_image_iff.mpr f.injOn,hcard]
  intro q hq
  have hqT : q ∈ T := hpop ▸ hq
  have hposition : RootIndexed.position initialPosition id V q.1 q.2 =
      RootIndexed.position initialPosition id S q.1 q.2 := by
    have hdepth : q.2.length=k+1 :=
      RootIndexed.selectedPopulationTotalized_depth N roots initialPosition id id (k+1) S q hqT
    have he := RootIndexed.adapted_eq_of_agree_before (k+1) _
      (RootIndexed.positionAtGeneration_measurable initialPosition id measurable_id (k+1) q.1 q.2)
      V S hagree
    simpa [RootIndexed.positionAtGeneration,hdepth] using he
  obtain ⟨p,hp,hpq⟩ := Finset.mem_image.mp (himage.symm ▸ hqT)
  have hlt := (Finset.mem_filter.mp (hQ hp)).2
  have hle : RootIndexed.position initialPosition id S (f p).1 (f p).2 ≤
      RootIndexed.position initialPosition id (RootIndexed.StepField.left field) p.1 p.2 :=
    f.dominates p hp
  rw [hpq] at hle
  exact (hposition.le.trans hle).trans_lt hlt

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
