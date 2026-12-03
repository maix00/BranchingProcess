/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.AboveStart.FirstWindow.Shift.FiniteHorizon
public import BranchProc.Probability.Process.Brownian.AboveStart.FirstWindow.Shift.Basic

namespace BranchProc

/-!
# Finite-horizon Brownian first-window law

## Public declarations

The public theorem in this file is:

- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_firstWindowShiftFiniteHorizon`:
  for every finite $s$, the map
  $\Phi_s:C([0,s],\mathbb R)\to C([0,1],\mathbb R)$ is continuous
  $P^s$-almost everywhere, where $P^s=P\circ\Pi_s^{-1}$ is the
  Brownian path law projected to $[0,s]$.

This is the path-space and measure-theoretic formulation of
Erwin Bolthausen, *On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Lemma 2.5, Ann. Probab. 4(3)
(1976), 480--485, DOI 10.1214/aop/1176996098.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

/-- Bolthausen's finite-horizon map is almost surely continuous under
the projected Brownian law $P^s$. -/
theorem IsBrownianReal.ae_continuousAt_firstWindowShiftFiniteHorizon
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u)) (s : ℝ≥0) :
    ∀ᵐ f ∂finiteHorizonPathLaw
      (P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable)) s,
      ContinuousAt (firstWindowShiftFiniteHorizon s) f := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  have hmeas : MeasurableSet
      {f : C(Set.Icc (0 : ℝ≥0) s, ℝ) |
        ContinuousAt (firstWindowShiftFiniteHorizon s) f} :=
    measurableSet_of_continuousAt _
  rw [finiteHorizonPathLaw, Measure.map_map]
  · apply (ae_map_iff
      (((continuous_restrictPathTo s).measurable.comp
        (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable)).aemeasurable)
      hmeas).2
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_shiftAtFirstNonnegativeWindowStartUpTo (hB := hB)
      hBmeasurable s] with ω hω
    exact continuousAt_firstWindowShiftFiniteHorizon_of_full
      (pathB ω) s hω
  · exact (continuous_restrictPathTo s).measurable
  · exact BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable

end ProbabilityTheory

end
