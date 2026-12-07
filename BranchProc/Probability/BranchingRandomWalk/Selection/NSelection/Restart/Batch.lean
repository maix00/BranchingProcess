/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Trajectory.RunBridge

/-!
# Reset boundaries of the actual countable-offspring selection run

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart`:
* `cycleState` records cumulative time and reset position. Each segment uses
  the existing actual countable-offspring selection run, then resets all N
  positions to that segment's maximum. The initial common reset position is arbitrary;
  `run_le_cycleState` allows every initial cloud dominated by that position.
* `cycleState_zero`, `cycleState_time_succ`, `cycleState_position_succ`
  identify the initial state and the two cycle recursions.
* `run_le_cycleState` proves coordinatewise domination of the original run
  at every cycle boundary, using the same generation/rank offspring batches.
* `selectedPopulationRankPosition_le_cycleState` transfers the same bound
  to the actual root-indexed selected trajectory using its proved batch identity.
* `cycleState_increment` identifies the reset displacement with the maximum
  of the zero-initial run on the corresponding shifted batches.
* `abs_cycleState_increment_le` bounds that displacement by the sum of the
  existing leftmost-child envelopes, assuming ordered nonempty batches.
* `cycleState_increment_lt_of_crossing` gives the strict line bound on a
  successful cycle, including success exactly at the terminal generation.

For the cumulative clock and reset position `(Tₖ,Rₖ)`,
`R₀ = initialPosition` and `initial i ≤ R₀` imply
`infiniteOffspringRun offspring hgood initial Tₖ i ≤ Rₖ`. No adaptation
is required for this deterministic comparison.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, §4.4 pp.18–19. This is the deterministic same-row reset
construction, reflected to left selection. Durations may depend on the whole
fixed environment here; no stopping-time or independence claim is made.
The probabilistic construction must prove these properties for its marks.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed

variable {N : ℕ} (hN : 0 < N)
variable (offspring : ℕ → Fin N → Step ℕ ℝ)
variable (hgood : ∀ t, IsGoodInfiniteOffspringBatch (offspring t))

/-- Cumulative time and the common reset position after each cycle. -/
noncomputable def cycleState (initialPosition : ℝ) (duration : ℕ → ℕ) : ℕ → ℕ × ℝ
  | 0 => (0,initialPosition)
  | k+1 =>
    let previous := cycleState initialPosition duration k
    let endpoint := infiniteOffspringRun (fun t => offspring (previous.1+t))
      (fun t => hgood (previous.1+t)) (fun _ => previous.2) (duration previous.1)
    (previous.1 + duration previous.1,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩) endpoint)

variable (initialPosition : ℝ)

@[simp] theorem cycleState_zero (duration : ℕ → ℕ) :
    cycleState hN offspring hgood initialPosition duration 0 = (0,initialPosition) := rfl

theorem cycleState_time_succ (duration : ℕ → ℕ) (k : ℕ) :
    (cycleState hN offspring hgood initialPosition duration (k+1)).1 =
      (cycleState hN offspring hgood initialPosition duration k).1 +
        duration (cycleState hN offspring hgood initialPosition duration k).1 := rfl

theorem cycleState_position_succ (duration : ℕ → ℕ) (k : ℕ) :
    (cycleState hN offspring hgood initialPosition duration (k+1)).2 =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩)
        (infiniteOffspringRun
          (fun t => offspring ((cycleState hN offspring hgood initialPosition duration k).1+t))
          (fun t => hgood ((cycleState hN offspring hgood initialPosition duration k).1+t))
          (fun _ => (cycleState hN offspring hgood initialPosition duration k).2)
          (duration (cycleState hN offspring hgood initialPosition duration k).1)) := rfl

/-- The original selected population lies to the left of every reset boundary.
Only the existing run split and initial-state monotonicity are used. -/
theorem run_le_cycleState (initial : Fin N → ℝ)
    (hinit : ∀ i, initial i ≤ initialPosition) (duration : ℕ → ℕ) (k : ℕ) (i : Fin N) :
    infiniteOffspringRun offspring hgood initial
      (cycleState hN offspring hgood initialPosition duration k).1 i ≤
      (cycleState hN offspring hgood initialPosition duration k).2 := by
  induction k generalizing i with
  | zero => simpa using hinit i
  | succ k ih =>
    rw [cycleState_time_succ, infiniteOffspringRun_split, cycleState_position_succ]
    exact le_trans
      (infiniteOffspringRun_mono_initial _ _ _ _ (fun j => ih j) _ i)
      (Finset.le_sup' _ (Finset.mem_univ i))

/-- Translation covariance removes the previous reset position from a cycle. -/
theorem cycleState_increment (duration : ℕ → ℕ) (k : ℕ) :
    (cycleState hN offspring hgood initialPosition duration (k+1)).2 -
        (cycleState hN offspring hgood initialPosition duration k).2 =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩)
        (infiniteOffspringRun
          (fun t => offspring ((cycleState hN offspring hgood initialPosition duration k).1+t))
          (fun t => hgood ((cycleState hN offspring hgood initialPosition duration k).1+t))
          (fun _ => 0) (duration (cycleState hN offspring hgood initialPosition duration k).1)) := by
  let state := cycleState hN offspring hgood initialPosition duration k
  let values := infiniteOffspringRun (fun t => offspring (state.1+t))
    (fun t => hgood (state.1+t)) (fun _ => 0) (duration state.1)
  have hshift := infiniteOffspringRun_shift (fun t => offspring (state.1+t))
    (fun t => hgood (state.1+t)) (fun _ => 0) state.2 (duration state.1)
  simp only [zero_add] at hshift
  rw [cycleState_position_succ]
  change Finset.univ.sup' _ _ - state.2 = Finset.univ.sup' _ values
  rw [hshift]
  apply le_antisymm
  · apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le
    intro i hi
    have h := Finset.le_sup' values hi
    change values i + state.2 ≤ _
    linarith
  · apply le_sub_iff_add_le.mpr
    obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩) values
    rw [heq]
    exact Finset.le_sup' (fun j => values j + state.2) hi

/-- The source's cycle displacement budget follows from the existing actual
run norm estimate; it does not use a stronger square-root-in-time bound. -/
theorem abs_cycleState_increment_le
    (hordered : ∀ t i, (offspring t i).IsOrderedBy realPotential)
    (hfirst : ∀ t i, survive (offspring t i) 0)
    (duration : ℕ → ℕ) (k : ℕ) :
    |(cycleState hN offspring hgood initialPosition duration (k+1)).2 -
        (cycleState hN offspring hgood initialPosition duration k).2| ≤
      ∑ t ∈ Finset.range (duration (cycleState hN offspring hgood initialPosition duration k).1),
        infiniteOffspringBatchSlotZeroNorm hN
          (offspring ((cycleState hN offspring hgood initialPosition duration k).1+t)) := by
  rw [cycleState_increment]
  let state := cycleState hN offspring hgood initialPosition duration k
  let values := infiniteOffspringRun (fun t => offspring (state.1+t))
    (fun t => hgood (state.1+t)) (fun _ => 0) (duration state.1)
  obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩) values
  change |Finset.univ.sup' _ values| ≤ _
  rw [heq]
  have hnorm := infiniteOffspringRun_stateNorm_le hN
    (fun t => offspring (state.1+t)) (fun t => hgood (state.1+t))
    (fun t => hordered (state.1+t)) (fun t => hfirst (state.1+t))
    (fun _ => 0) (duration state.1)
  have hz : infiniteSelectionStateNorm hN (fun _ : Fin N => 0) = 0 := by
    simp [infiniteSelectionStateNorm]
  rw [hz,zero_add] at hnorm
  exact (abs_position_le_infiniteSelectionStateNorm hN values i).trans hnorm

/-- Strict crossing controls the actual reset displacement, not just a
selected test particle. -/
theorem cycleState_increment_lt_of_crossing (duration : ℕ → ℕ) (k : ℕ) (c : ℝ)
    (hcross : ∀ i, infiniteOffspringRun
      (fun t => offspring ((cycleState hN offspring hgood initialPosition duration k).1+t))
      (fun t => hgood ((cycleState hN offspring hgood initialPosition duration k).1+t))
      (fun _ => 0) (duration (cycleState hN offspring hgood initialPosition duration k).1) i <
        c * duration (cycleState hN offspring hgood initialPosition duration k).1) :
    (cycleState hN offspring hgood initialPosition duration (k+1)).2 -
        (cycleState hN offspring hgood initialPosition duration k).2 <
      c * duration (cycleState hN offspring hgood initialPosition duration k).1 := by
  rw [cycleState_increment]
  let values := infiniteOffspringRun
    (fun t => offspring ((cycleState hN offspring hgood initialPosition duration k).1+t))
    (fun t => hgood ((cycleState hN offspring hgood initialPosition duration k).1+t))
    (fun _ => 0) (duration (cycleState hN offspring hgood initialPosition duration k).1)
  obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩) values
  change Finset.univ.sup' _ values < _
  rw [heq]
  exact hcross i

/-- The comparison concerns the actual original selected tree, observed in
spatial rank, rather than a replacement process with a postulated law. -/
theorem selectedPopulationRankPosition_le_cycleState (hzero : 0 ≤ initialPosition)
    [LinearOrder (BranchProc.Combinatorics.UlamHarris.RootIndexed.TreeNode (Fin N) ℕ)]
    (field : BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.StepField (Fin N) ℕ ℝ)
    (hrows : ∀ t, IsGoodInfiniteOffspringBatch
      (selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field))
    (duration : ℕ → ℕ) (k : ℕ) (i : Fin N) :
    selectedPopulationRankPosition N
      (cycleState hN
        (fun t => selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field)
        hrows initialPosition duration k).1 (fun _ => 0) field i ≤
      (cycleState hN
        (fun t => selectedRootBatch (selectedPopulationRankRoots N (fun _ => 0)) t field)
        hrows initialPosition duration k).2 := by
  have hinit : selectedPopulationRankPosition N 0 (fun _ => 0) field = (fun _ => 0) := by
    funext j
    unfold selectedPopulationRankPosition
      BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.observedPositionAtGeneration
      BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.positionAtGeneration
    split
    · rename_i hlength
      have hnil := List.length_eq_zero_iff.mp hlength
      simp [hnil, BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.position,
        BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.displace, displaceWith]
    · rfl
  rw [selectedPopulationRankPosition_eq_infiniteOffspringRun N (fun _ => 0) field hrows,
    hinit]
  exact run_le_cycleState hN _ hrows initialPosition (fun _ => 0) (fun _ => hzero) duration k i

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
