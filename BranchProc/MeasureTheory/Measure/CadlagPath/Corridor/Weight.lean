/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Weight

namespace BranchProc

public section

/-!
# Measure bounds for Skorokhod corridor weights

The cutoff weights are path-space objects. Their elementary domination by the
corresponding open corridor event is stated for arbitrary measures on the
Skorokhod path space.

## Public declarations

- The integral of the corridor/endpoint cutoff weight is at most the measure
  of the strict corridor event on which the weight is positive.
  For every path-space measure \(\mu\),
  \[
  \int \operatorname{ofReal}\!\left(w_{a,b,c,d}(f)\right)\,d\mu(f)
  \le \mu\!\left(\operatorname{rangeInOpenIntervalEndsIn}(a,b,c,d)\right),
  \]
  where \(w_{a,b,c,d}\) is `BranchProc.Skorokhod.corridorEndsInWeight`.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace MeasureTheory
open _root_.MeasureTheory

/-- The corridor/endpoint cutoff is bounded by the probability of the strict
Skorokhod event on which it is positive. -/
theorem lintegral_corridorEndsInWeight_le_measure
    (μ : Measure (CadlagPath unitInterval ℝ))
    (lower upper endpointLower endpointUpper : ℝ) :
    ∫⁻ path, ENNReal.ofReal
        (Skorokhod.corridorEndsInWeight lower upper endpointLower endpointUpper path) ∂μ ≤
      μ (Skorokhod.rangeInOpenIntervalEndsIn
        lower upper endpointLower endpointUpper) := by
  let pathConstant : (CadlagPath unitInterval ℝ) → ℝ≥0∞ :=
    fun _ => 1
  let event := Skorokhod.rangeInOpenIntervalEndsIn
    lower upper endpointLower endpointUpper
  calc
    ∫⁻ path, ENNReal.ofReal
        (Skorokhod.corridorEndsInWeight lower upper endpointLower endpointUpper path) ∂μ ≤
        ∫⁻ path, (Set.indicator event pathConstant path) ∂μ := by
      apply lintegral_mono
      intro path
      by_cases hevent : path ∈ event
      · rw [Set.indicator_of_mem hevent]
        change ENNReal.ofReal
          (Skorokhod.corridorEndsInWeight lower upper endpointLower endpointUpper path) ≤ 1
        exact ENNReal.ofReal_le_one.mpr
          (Skorokhod.corridorEndsInWeight_le_one
            lower upper endpointLower endpointUpper path)
      · have hnotpos : ¬ 0 <
            Skorokhod.corridorEndsInWeight lower upper endpointLower endpointUpper path := by
          intro hpos
          apply hevent
          rw [Skorokhod.mem_rangeInOpenIntervalEndsIn_iff]
          exact (Skorokhod.corridorEndsInWeight_pos_iff
            lower upper endpointLower endpointUpper path).mp hpos
        have hzero :
            Skorokhod.corridorEndsInWeight lower upper endpointLower endpointUpper path = 0 :=
          le_antisymm (le_of_not_gt hnotpos)
            (Skorokhod.corridorEndsInWeight_nonneg
              lower upper endpointLower endpointUpper path)
        rw [Set.indicator_of_notMem hevent]
        change ENNReal.ofReal
          (Skorokhod.corridorEndsInWeight lower upper endpointLower endpointUpper path) ≤ 0
        simp [hzero]
    _ ≤ μ event := by
      dsimp [pathConstant]
      exact lintegral_indicator_one_le event

end MeasureTheory
