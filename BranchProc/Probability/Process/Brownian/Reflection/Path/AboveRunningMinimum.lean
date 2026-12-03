/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Brownian.PathLaw.ContinuousPathLaw
public import BranchProc.Probability.Process.Path.AboveStart.FirstWindow.Time.RunningMinimum
import BranchProc.Probability.Process.Brownian.Reflection.FirstPassage.Principle
import BranchProc.Probability.Process.Brownian.TimeReversal.FiniteHorizon

namespace BranchProc

/-!
# Strict positivity above the running minimum

## Public declarations

- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_aboveRunningMinimum_pos`:
  for every fixed $t>0$, $W(t)-\min_{0\le u\le t}W(u)>0$ almost surely.

This is the fixed-time Brownian path property used in the proof of
Bolthausen's Lemma 2.3, equation (2.3), in *On a Functional Central Limit
Theorem for Random Walks Conditioned to Stay Positive*, Ann. Probab. 4(3)
(1976), 480--485, DOI 10.1214/aop/1176996098. The proof uses finite-horizon
time reversal and the reflection principle.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- At a fixed positive time a Brownian path is strictly above its
running minimum almost surely. -/
theorem IsBrownianReal.ae_aboveRunningMinimum_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, 0 < aboveRunningMinimum
      (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) t := by
  let R := reverseBrownianBefore B t
  have hR : IsBrownianReal R P := BranchProc.ProbabilityTheory.IsBrownianReal.reverseBrownianBefore_isBrownianReal (hB := hB) t
  have hRmeas (u : ℝ≥0) : Measurable (R u) :=
    measurable_reverseBrownianBefore hBmeasurable t u
  let N : ℝ≥0 → Ω → ℝ := fun u ω => -R u ω
  have hN : IsBrownianReal N P := hR.neg
  have hNmeas (u : ℝ≥0) : Measurable (N u) := (hRmeas u).neg
  let pathN := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hN) hNmeas
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  letI : IsProbabilityMeasure P :=
    (hB.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  have hset : MeasurableSet {f : C(ℝ≥0, ℝ) | runningMinimum f t < 0} :=
    measurableSet_runningMinimum_lt_zero t
  have hprob : (P.map pathN) {f : C(ℝ≥0, ℝ) | runningMinimum f t < 0} = 1 :=
    BranchProc.ProbabilityTheory.IsBrownianReal.measure_runningMinimum_lt_zero (hB := hN) hNmeas ht
  have hpathNeg : ∀ᵐ ω ∂P, runningMinimum (pathN ω) t < 0 := by
    have hμ : ∀ᵐ f ∂(P.map pathN), runningMinimum f t < 0 :=
      (mem_ae_iff_prob_eq_one hset).2 hprob
    exact (ae_map_iff (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hN) hNmeas).aemeasurable
      hset).1 hμ
  filter_upwards [hpathNeg, BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hN) hNmeas,
    BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hBmeasurable] with ω hmin hpathN hpathB
  obtain ⟨u, hu, hvalue⟩ := exists_runningMinimum_eq (pathN ω) t
  have hRpos : 0 < R u ω := by
    have hneg : pathN ω u < 0 := by rw [hvalue]; exact hmin
    rw [hpathN u] at hneg
    dsimp [N] at hneg
    linarith
  have hBu : runningMinimum (pathB ω) t ≤ B (t - u) ω := by
    have hle : t - u ≤ t := tsub_le_self
    rw [← hpathB (t - u)]
    exact runningMinimum_le (pathB ω) hle
  have hRformula : R u ω = B t ω - B (t - u) ω := by
    simp [R, reverseBrownianBefore, hu.2]
  change 0 < pathB ω t - runningMinimum (pathB ω) t
  rw [hpathB t]
  linarith

end ProbabilityTheory

end
