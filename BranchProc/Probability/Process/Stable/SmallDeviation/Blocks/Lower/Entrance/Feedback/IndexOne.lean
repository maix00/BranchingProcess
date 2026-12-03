/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Corridor.Segment
public import BranchProc.Probability.Process.Stable.Levy
import BranchProc.Probability.Distributions.Stable.Support.IndexOne
import BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.Feedback.IndexOne

namespace BranchProc

/-!
# Positive entrance at stable index one

## Public declarations

- IsStableLevyProcess.measure_fullEntrance_pos_indexOne: for a strictly
  \(1\)-stable process and \(b,c\in(-1,1)\), \(\varepsilon>0\), the event
  \[
    \left\{\exists\rho>0,\ \forall t\in[0,1],\
      c-1+\rho\le X_t-X_0\le c+1-\rho,\
      X_1-X_0\in(c-b-\varepsilon,c-b+\varepsilon)\right\}
  \]
  has positive probability.
- IsStableLevyProcess.measure_sourceEntrance_pos_indexOne: the same
  conclusion holds with the endpoint window
  \(c-b-\varepsilon<X_1-X_0\le c-b+\varepsilon\).

Nondegenerate strict 1-stability supplies mass on either side of every
target slope. Finite feedback blocks then produce the complete path and
endpoint event needed in the shifted-corridor comparison.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

theorem IsStableLevyProcess.measure_fullEntrance_pos_indexOne
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsStableLevyProcess 1 μ X P)
    (b c ε : ℝ) (hb : -1 < b ∧ b < 1)
    (hc : -1 < c ∧ c < 1) (hε : 0 < ε) :
    0 < P (fullSegmentCorridorReturnEvent X 0 1
      (c - 1) (c + 1) (c - b - ε) (c - b + ε)) := by
  let m : ℝ := min (1 + b) (min (1 - b)
    (min (1 + c) (min (1 - c) ε)))
  have hm : 0 < m := by
    dsimp [m]
    apply lt_min (by linarith)
    apply lt_min (by linarith)
    apply lt_min (by linarith)
    exact lt_min (by linarith) hε
  have hm_blo : m ≤ 1 + b := min_le_left _ _
  have hm_bhi : m ≤ 1 - b :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm_clo : m ≤ 1 + c :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hm_chi : m ≤ 1 - c :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hm_eps : m ≤ ε := by
    dsimp [m]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  let η : ℝ := m / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have htube : 0 < P {ω | ∀ t : unitInterval,
      |X (unitInterval.toNNReal t) ω - (c - b) * (t : ℝ)| < η} :=
    h.linearTube_probability_pos_indexOne (c - b) η hη
      (h.increments.strictlyStable.measure_Ioi_pos_indexOne (c - b))
      (h.increments.strictlyStable.measure_Iio_pos_indexOne (c - b))
  let tube : Set Ω := {ω | ∀ t : unitInterval,
    |X (unitInterval.toNNReal t) ω - (c - b) * (t : ℝ)| < η}
  have hgeometry :
      {ω | ∀ t : unitInterval,
        |segmentIncrement X 0 1 ω t - (c - b) * (t : ℝ)| < η} ⊆
        fullSegmentCorridorReturnEvent X 0 1
          (c - 1) (c + 1) (c - b - ε) (c - b + ε) :=
    linearTube_subset_fullSegmentCorridorReturnEvent X 0 1
      (c - 1) (c + 1) (c - b - ε) (c - b + ε) (c - b) η hη
      (by constructor <;> dsimp [η] <;>
        linarith [hm_chi, hm_clo])
      (by constructor <;> dsimp [η] <;>
        linarith [hm_bhi, hm_blo])
      (by constructor <;> dsimp [η] <;>
        linarith [hm_eps])
  have hae : tube =ᵐ[P]
      tube ∩ fullSegmentCorridorReturnEvent X 0 1
        (c - 1) (c + 1) (c - b - ε) (c - b + ε) := by
    filter_upwards [h.increments.ae_start_eq_zero] with ω hzero
    constructor
    · intro hω
      refine ⟨hω, ?_⟩
      apply hgeometry
      intro t
      have hzero' : X 0 ω = 0 := by simpa using hzero
      change |X (0 + 1 * unitInterval.toNNReal t) ω - X 0 ω -
        (c - b) * (t : ℝ)| < η
      simp only [zero_add, one_mul]
      rw [hzero']
      simpa only [sub_zero] using hω t
    · exact And.left
  change 0 < P tube at htube
  rw [measure_congr hae] at htube
  exact htube.trans_le (measure_mono Set.inter_subset_right)

/-- The source endpoint convention has an open lower bound and a closed
upper bound. The positive open-window event is contained in it. -/
theorem IsStableLevyProcess.measure_sourceEntrance_pos_indexOne
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsStableLevyProcess 1 μ X P)
    (b c ε : ℝ) (hb : -1 < b ∧ b < 1)
    (hc : -1 < c ∧ c < 1) (hε : 0 < ε) :
    0 < P (fullSegmentCorridorEvent X 0 1 (c - 1) (c + 1) ∩
      {ω | c - b - ε < segmentIncrement X 0 1 ω ⊤ ∧
        segmentIncrement X 0 1 ω ⊤ ≤ c - b + ε}) := by
  have hp := h.measure_fullEntrance_pos_indexOne b c ε hb hc hε
  apply hp.trans_le
  apply measure_mono
  rintro ω ⟨hcorridor, hend⟩
  exact ⟨hcorridor, hend.1, hend.2.le⟩

end ProbabilityTheory

end
