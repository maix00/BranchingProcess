/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Path.Horizontal
public import BranchProc.Probability.Distributions.Moments.Real
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.Diffusive.EndpointLower
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.Diffusive.TubeLower

namespace BranchProc

/-!
# Horizontal-tube lower bounds for killed return kernels

## Public declarations

The public declarations in this module are:

- `ofReal_exp_neg_pi_sq_div_two_le_liminf_centeredReturnKernel`:
  for centered unit-variance increments and $1<w_{\rm in}\le w_{\rm out}$,
  the return-kernel mass from $0$ into
  $[-w_{\rm in}\sqrt n/2,w_{\rm in}\sqrt n/2]$, while killed outside
  $[-w_{\rm out}\sqrt n/2,w_{\rm out}\sqrt n/2]$, has $\liminf$ at least
  $e^{-\pi^2/2}$.
- `eventually_uniform_centeredReturnKernel_of_lt_exp_neg_pi_sq_div_two`:
  for any $c<e^{-\pi^2/2}$ and widths satisfying the stated containment
  inequalities, all starting points in the centered initial interval have
  return-kernel mass at least $c$ for every sufficiently large diffusive
  horizon.

The Brownian corridor estimate is transferred to the killed random-walk
return kernel. These estimates apply to every centered unit-variance
increment law and are independent of a particular small-deviation scale.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Topology

namespace ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
open _root_.ProbabilityTheory


/-- The sharp Brownian unit-corridor constant bounds the `liminf` mass of a
diffusive killed block started at zero, provided its return interval is
strictly wider than the unit corridor and is contained in the outer interval.
-/
theorem ofReal_exp_neg_pi_sq_div_two_le_liminf_centeredReturnKernel
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsCenteredUnitSecondMoment ν)
    {innerWidth outerWidth : ℝ} (hinner : 1 < innerWidth)
    (hwidth : innerWidth ≤ outerWidth) :
    ENNReal.ofReal (Real.exp (-(Real.pi ^ 2) / 2)) ≤
      atTop.liminf (fun n : ℕ =>
        returnKernel ν
          (Set.Icc (-(outerWidth * Real.sqrt n / 2))
            (outerWidth * Real.sqrt n / 2)) measurableSet_Icc
          (Set.Icc (-(innerWidth * Real.sqrt n / 2))
            (innerWidth * Real.sqrt n / 2)) measurableSet_Icc
          n ⟨0, by
            have hsqrt := Real.sqrt_nonneg (n : ℝ)
            have hinnerNonneg : 0 ≤ innerWidth := le_trans (by norm_num) hinner.le
            constructor <;> nlinarith [mul_nonneg hinnerNonneg hsqrt]⟩
          Set.univ) := by
  have houter : 1 < outerWidth := hinner.trans_le hwidth
  refine (ofReal_exp_neg_pi_sq_div_two_le_liminf_centeredStrictTubeEndsIn
    ν hν houter
      (by linarith : -(innerWidth / 2) < -(1 / 2 : ℝ))
      (by linarith : (1 / 2 : ℝ) < innerWidth / 2)).trans ?_
  apply Filter.liminf_le_liminf _
    (Filter.isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun _ => bot_le))
    (Filter.isCoboundedUnder_ge_of_le atTop (fun (n : ℕ) =>
      IsSubMarkovKernel.measure_univ_le_one (κ :=
        returnKernel ν
          (Set.Icc (-(outerWidth * Real.sqrt n / 2))
            (outerWidth * Real.sqrt n / 2)) measurableSet_Icc
          (Set.Icc (-(innerWidth * Real.sqrt n / 2))
            (innerWidth * Real.sqrt n / 2)) measurableSet_Icc n)
        ⟨0, by
          have hsqrt := Real.sqrt_nonneg (n : ℝ)
          have hinnerNonneg : 0 ≤ innerWidth := le_trans (by norm_num) hinner.le
          constructor <;> nlinarith [mul_nonneg hinnerNonneg hsqrt]⟩))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hinnerNonneg : 0 ≤ innerWidth := le_trans (by norm_num) hinner.le
  simpa only using
    strictTubeNormalizedEndsInProbability_le_returnKernel_centeredIcc
      ν hn (Real.sqrt_pos.2 (by exact_mod_cast hn)) le_rfl hinnerNonneg

/-- Every constant strictly below the principal Brownian corridor mass is an
eventual one-block lower bound, uniformly over a centered interval of
starting points. A single centered increment-tube event supplies the bound
for every start in the interval, provided the return interval contains the
translated increment tube. -/
theorem eventually_uniform_centeredReturnKernel_of_lt_exp_neg_pi_sq_div_two
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsCenteredUnitSecondMoment ν)
    {pathWidth initialWidth outerWidth returnWidth : ℝ}
    (hpathWidth : 1 < pathWidth)
    (houter : initialWidth + pathWidth ≤ outerWidth)
    (hreturn : initialWidth + pathWidth ≤ returnWidth)
    {lowerBound : ENNReal}
    (hlowerBound : lowerBound <
      ENNReal.ofReal (Real.exp (-(Real.pi ^ 2) / 2))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ x : Set.Icc (-(initialWidth / 2)) (initialWidth / 2),
        lowerBound ≤ returnKernel ν
          (Set.Icc (-(outerWidth * Real.sqrt n / 2))
            (outerWidth * Real.sqrt n / 2)) measurableSet_Icc
          (Set.Icc (-(returnWidth * Real.sqrt n / 2))
            (returnWidth * Real.sqrt n / 2)) measurableSet_Icc
          n ⟨Real.sqrt n * x, by
            have hsqrt := Real.sqrt_nonneg (n : ℝ)
            have _hreturnWidth : initialWidth ≤ returnWidth := by linarith
            constructor <;> nlinarith [x.property.1, x.property.2]⟩
          Set.univ := by
  have hliminf := ofReal_exp_neg_pi_sq_div_two_le_liminf_centeredStrictTube
    ν hν hpathWidth
  have hstrict : lowerBound < atTop.liminf (fun n : ℕ =>
      iidSequenceLaw ν
        {increment | InOpenHorizontalTube (1 / 2)
          (pathWidth * Real.sqrt n) n increment}) :=
    hlowerBound.trans_le hliminf
  have hbounded : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ =>
      iidSequenceLaw ν
        {increment | InOpenHorizontalTube (1 / 2)
          (pathWidth * Real.sqrt n) n increment}) :=
    Filter.isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_lt_of_lt_liminf hstrict hbounded,
      eventually_gt_atTop 0] with n hnLower hn
  intro x
  refine hnLower.le.trans ?_
  exact strictTubeProbability_le_returnKernel_centeredIcc_from_normalized
    ν hn (Real.sqrt_pos.2 (by exact_mod_cast hn)) (by linarith)
      x.property houter hreturn

end ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
