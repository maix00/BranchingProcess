/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Brownian.PathLaw.ContinuousPathLaw
public import BranchProc.Probability.Process.Path.Scaling.UnitInterval
import BranchProc.Probability.Process.Brownian.Reflection.FirstPassage.Principle
import BranchProc.Topology.ContinuousMap.Range

namespace BranchProc

/-!
# Brownian paths leave the nonnegative half-line immediately

## Public declarations

For Brownian motion started at zero,
$\mathbb P(\forall t\in[0,1],\ B_t\ge0)=0$.

- `BranchProc.ProbabilityTheory.IsBrownianReal.measure_nonnegativeUnitPath_eq_zero`:
  a Brownian path started at zero belongs to this set with probability zero.

The probability statement follows from the reflection-principle calculation
in S. J. Dilworth and Duncan Wright, *A direct proof of the reflection
principle for Brownian motion*, Theorem 2.1, arXiv:1810.01783. It is the
Brownian input for the almost-sure finiteness of the first descending ladder
time under Donsker convergence.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- A Brownian path started at zero has a negative value before time one
almost surely. -/
theorem IsBrownianReal.measure_nonnegativeUnitPath_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hcontinuous : ∀ ω, Continuous (B · ω))
    (hmeasurable : ∀ t, Measurable (B t)) :
    P.map (continuousunitIntervalPath B hcontinuous)
      {f : C(unitInterval, ℝ) | ∀ t, 0 ≤ f t} = 0 := by
  have hclosed : IsClosed {f : C(unitInterval, ℝ) | ∀ t, 0 ≤ f t} :=
    ContinuousMap.isClosed_setOf_forall_mem isClosed_Ici
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hmeasurable
  have hminMap : ∀ᵐ f ∂P.map pathB, runningMinimum f 1 < 0 := by
    have hset : MeasurableSet
        {f : C(ℝ≥0, ℝ) | runningMinimum f 1 < 0} :=
      (measurable_runningMinimum 1) measurableSet_Iio
    exact (mem_ae_iff_prob_eq_one hset).mpr
      (BranchProc.ProbabilityTheory.IsBrownianReal.measure_runningMinimum_lt_zero (hB := hB) hmeasurable (by norm_num))
  have hmin : ∀ᵐ ω ∂P, runningMinimum (pathB ω) 1 < 0 :=
    ae_of_ae_map (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hmeasurable).aemeasurable
      hminMap
  have hpath := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hmeasurable
  have hnot : ∀ᵐ ω ∂P,
      ¬ ∀ t : unitInterval, 0 ≤ B (unitInterval.toNNReal t) ω := by
    filter_upwards [hmin, hpath] with ω hminω hpathω hnonneg
    obtain ⟨u, hu, hvalue⟩ := exists_runningMinimum_eq (pathB ω) 1
    obtain ⟨t, ht⟩ :=
      unitInterval.exists_mul_eq 1 u (by norm_num) hu.2
    have htime : unitInterval.toNNReal t = u := by simpa using ht
    have hneg : B (unitInterval.toNNReal t) ω < 0 := by
      rw [htime, ← hpathω u, hvalue]
      exact hminω
    exact (not_le.mpr hneg) (hnonneg t)
  rw [Measure.map_apply
    (measurable_continuousunitIntervalPath B hcontinuous hmeasurable)
    hclosed.measurableSet]
  simpa only [Set.preimage, Set.mem_ofPred_eq,
    continuousunitIntervalPath_apply, not_not] using (ae_iff).mp hnot

end ProbabilityTheory

end
