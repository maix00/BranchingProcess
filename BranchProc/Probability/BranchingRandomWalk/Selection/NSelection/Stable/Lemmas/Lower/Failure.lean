/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.StoppedBatch
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Kingman.Limit
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Crossing

/-!
# Transfer of the actual all-time failure estimate to a stopped cycle

## Internal proof declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure`:
* `failure` is the true failure event {tau>H}, not {T=H}.
* `measurableSet_failure` and `failure_iff` identify it measurably with
  c*j<=maximum(j) at every j<=H, including the terminal generation.
* `measure_failure_eq_noCrossing` identifies its generation-row probability
  with the already estimated original root-indexed selected event. It uses
  the exact ranked-row law, the original full run identity, and lawful rows.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19, reflected to left selection. Normalization
and nonempty offspring provide lawful rows; no moment is used in this transfer.
-/
section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.ProbabilityTheory _root_.MeasureTheory

set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}
def failure (hN : 0 < N) (H : ℕ) (c : ℝ) : Set (GenerationEnvironment N) :=
  {rows | ¬ Selection.NSelection.Restart.Stopped.crossingTime hN c rows ≤ H}

lemma measurableSet_failure (hN : 0 < N) (H : ℕ) (c : ℝ) :
    MeasurableSet (failure hN H c) := by
  have h := (sequencePrefixFiltration (E := GenerationBatch N)).le H _
    ((Selection.NSelection.Restart.Stopped.crossingTime_isStoppingTime hN c) H)
  simpa only [failure,Set.compl_ofPred,← WithTop.coe_natCast,Nat.cast_id] using h.compl

lemma failure_iff (hN : 0 < N) (H : ℕ) (c : ℝ) (rows : GenerationEnvironment N) :
    rows ∈ failure hN H c ↔ ∀ j≤H, c*j ≤ Selection.NSelection.Restart.Stopped.maximum hN j rows := by
  change (¬ firstDeclaredSuccess
    (fun j => {rows | Selection.NSelection.Restart.Stopped.maximum hN j rows < c*j}) rows ≤ H) ↔ _
  rw [firstDeclaredSuccess_le_iff]
  push Not
  simp only [Set.mem_ofPred_eq,not_lt]

variable [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]
local instance : DecidableEq (RootIndexed.TreeNode (Fin N) ℕ) := LinearOrder.toDecidableEq

private lemma maximum_row_eq (hN : 0 < N)
    (field : FiniteRootStepField N ℕ ℝ)
    (hg : ∀ t, IsGoodInfiniteOffspringBatch
      (selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field)) (j : ℕ) :
    Selection.NSelection.Restart.Stopped.maximum hN j
      (fun t => selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩)
        (selectedPopulationRankPosition N j (fun _ => 0) field) := by
  unfold Selection.NSelection.Restart.Stopped.maximum
  rw [Selection.NSelection.Restart.Stopped.run_eq_infiniteOffspringRun _ hg]
  have hi : selectedPopulationRankPosition N 0 (fun _ => 0) field = (fun _ => 0) := by
    funext i
    unfold selectedPopulationRankPosition RootIndexed.observedPositionAtGeneration
      RootIndexed.positionAtGeneration
    split
    · rename_i hlength
      have hnil := List.length_eq_zero_iff.mp hlength
      simp [hnil,RootIndexed.position,RootIndexed.displace,displaceWith]
    · rfl
  rw [selectedPopulationRankPosition_eq_infiniteOffspringRun N (fun _ => 0) field hg,hi]

private lemma failure_pullback_iff (hN : 0 < N) (H : ℕ) (c : ℝ)
    (field : FiniteRootStepField N ℕ ℝ)
    (hg : ∀ t, IsGoodInfiniteOffspringBatch
      (selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field)) :
    (fun t => selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field) ∈
        failure hN H c ↔ field ∈ BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.noCrossing N H c := by
  rw [failure_iff]
  have hpoint (j : ℕ) : c*j ≤ Selection.NSelection.Restart.Stopped.maximum hN j
      (fun t => selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field) ↔
      ∃ q ∈ RootIndexed.selectedPopulationTotalized N Finset.univ (fun _ => 0) id id j field,
        c*j ≤ RootIndexed.position (fun _ => 0) id field q.1 q.2 := by
    rw [maximum_row_eq hN field hg j]
    have hc := selectedPopulationTotalized_card_eq_of_rankedBatches_good
      N (fun _ => 0) field hg j
    have himage : Finset.univ.image (selectedPopulationRankRoots N (fun _ => 0) j field) =
        RootIndexed.selectedPopulationTotalized N Finset.univ (fun _ => 0) id id j field := by
      convert! selectedPopulationRankRoots_image_eq_of_card N j (fun _ => 0) field hc using 1 <;> congr 2 <;> exact Subsingleton.elim _ _
    have hp (i : Fin N) : selectedPopulationRankPosition N j (fun _ => 0) field i =
        RootIndexed.position (fun _ => 0) id field
          (selectedPopulationRankRoots N (fun _ => 0) j field i).1
          (selectedPopulationRankRoots N (fun _ => 0) j field i).2 := by
      have hd := selectedPopulationRankRoot_depth N j (fun _ => 0) field i
      simp only [selectedPopulationRankRoots] at *
      simp only [selectedPopulationRankPosition,RootIndexed.observedPositionAtGeneration,
        RootIndexed.positionAtGeneration,selectedPopulationRankRoots,hd,ite_eq_left,id_eq]
    constructor
    · intro h
      obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0,hN⟩ : Fin N)⟩)
        (selectedPopulationRankPosition N j (fun _ => 0) field)
      rw [heq,hp] at h
      refine ⟨_,?_,h⟩
      convert! (selectedPopulationRankRoot_mem_and_rank_of_card N j (fun _ => 0) field i hc).1 using 1
      congr 2
      exact Subsingleton.elim _ _
    · rintro ⟨q,hq,hpos⟩
      rw [← himage] at hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      rw [← hp] at hpos
      exact hpos.trans (Finset.le_sup' _ hi)
  simp only [BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.noCrossing,Set.mem_ofPred_eq]
  exact forall_congr' fun j => forall_congr' fun _ => hpoint j

/-- The canonical row process has exactly the original failure probability;
no independent replacement selected process is postulated. -/
lemma measure_failure_eq_noCrossing (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ) (hn : μ nonemptySupport=1)
    (H : ℕ) (c : ℝ) :
    generationEnvironmentLaw μ N (failure hN H c) =
      finiteRootStepFieldLaw μ N (BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.noCrossing N H c) := by
  let P := finiteRootStepFieldLaw μ N
  let rows := fun field t => selectedRootBatch
    (selectedPopulationRankRoots N (fun _ => 0)) t field
  have hl := selectedPopulationRankBatch_hasLaw_generationEnvironment N (fun _ => 0) μ
  have hmap : P.map rows = generationEnvironmentLaw μ N := hl.map_eq
  have hg : ∀ᵐ field ∂P, ∀ t, IsGoodInfiniteOffspringBatch (rows field t) :=
    ae_of_ae_map hl.aemeasurable (hmap.symm ▸ generationEnvironmentLaw_ae_allGood μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hn N)
  rw [← hmap,Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_failure hN H c)]
  apply measure_congr
  filter_upwards [hg] with field hf
  exact failure_pullback_iff hN H c field hf

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure
