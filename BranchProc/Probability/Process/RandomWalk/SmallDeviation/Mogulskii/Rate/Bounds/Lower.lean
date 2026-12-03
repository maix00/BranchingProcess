/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Order.LiminfLimsup
public import BranchProc.Probability.Kernel.Survival.Basic
public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Basic
public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Corridor.Horizontal.Core
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Scale.Basic
public import BranchProc.Analysis.Asymptotics.Scale.Block.Diffusive
public import BranchProc.Probability.Sequence.IID.Basic
import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Uniform
import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Survival.Blocking

namespace BranchProc

/-!
# Mogulskii lower rate from uniform return blocks

This file converts a positive uniform return-block estimate into a normalized
real logarithmic `liminf` bound.  The probabilistic construction and the
integer block asymptotics remain separate inputs.

This rate-transfer step supplies the lower-bound side of A. A. Mogul'skii,
Theorem 3, Section 4, p. 764, “Small deviations in the sample function
space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, “Small Deviations in a Space of Trajectories,” *Theory
of Probability and Its Applications* 19(4) (1975), 726--736, DOI
10.1137/1119081.

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.mul_log_toReal_le_liminf_normalizedLog_remainingMass_of_return`:
  if each complete return block has probability at least $p>0$, then from a
  starting point in the return interval,
  $((mC)^{-1})\log p\leq\liminf_n(a_n^2/n)\log M_n(x)$, where $M_n(x)$ is
  the killed-walk remaining mass from $x$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.mul_log_toReal_le_liminf_normalizedLog_horizontalTubeProbability_of_return`:
  the corresponding estimate for the horizontal-tube event, when the return
  interval contains zero and the uniform block bound holds.
-/

open _root_.Filter _root_.MeasureTheory _root_.Set _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii
open _root_.ProbabilityTheory


/-- A positive uniform return-block bound gives the expected normalized
logarithmic lower rate for the ambient killed walk, from every fixed
normalized initial point in the return interval. -/
theorem mul_log_toReal_le_liminf_normalizedLog_remainingMass_of_return
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {scale : ℕ → ℝ} (hscale : IsMogulskiiScale scale)
    {constant : ℝ} (hconstant : 0 < constant)
    {blocks : ℕ} (hblocks : 0 < blocks)
    {outerLower outerUpper returnLower returnUpper initial : ℝ}
    (hinitial : initial ∈ Set.Icc returnLower returnUpper)
    (lowerBound : ENNReal) (hlowerBound : 0 < lowerBound)
    (hlowerBoundOne : lowerBound ≤ 1)
    (hblock : ∀ᶠ n in atTop,
      ∃ hscalePos : 0 < scale n, ∀ x : Set.Icc returnLower returnUpper,
        lowerBound ≤ returnKernel ν
          (Set.Icc (scale n * outerLower) (scale n * outerUpper)) measurableSet_Icc
          (Set.Icc (scale n * returnLower) (scale n * returnUpper)) measurableSet_Icc
          (blocks * Asymptotics.diffusiveBlockLength constant scale n)
          ⟨scale n * x, by
            constructor <;> nlinarith [x.property.1, x.property.2,
              hscalePos]⟩ univ) :
    (1 / ((blocks : ℝ) * constant)) * Real.log lowerBound.toReal ≤
      atTop.liminf (fun n =>
        scale n ^ 2 / (n : ℝ) *
          Real.log (Kernel.remainingMass
            (killedIncrementKernel ν
              (Set.Icc (scale n * outerLower) (scale n * outerUpper))
              measurableSet_Icc) n
            (scale n * initial)).toReal) := by
  let length : ℕ → ℕ := fun n =>
    blocks * Asymptotics.diffusiveBlockLength constant scale n
  let exponent : ℕ → ℕ := fun n => n / length n + 1
  let coefficient : ℕ → ℝ := fun n =>
    (exponent n : ℝ) * scale n ^ 2 / (n : ℝ)
  let probability : ℕ → ENNReal := fun n => Kernel.remainingMass
    (killedIncrementKernel ν
      (Set.Icc (scale n * outerLower) (scale n * outerUpper)) measurableSet_Icc)
    n (scale n * initial)
  have hlength : ∀ᶠ n in atTop, 0 < length n := by
    filter_upwards [_root_.BranchProc.Asymptotics.IsSmallDeviationScale.eventually_diffusiveBlockLength_pos hscale hconstant]
      with n hn
    exact Nat.mul_pos hblocks hn
  have hprobability : ∀ᶠ n in atTop,
      lowerBound ^ exponent n ≤ probability n := by
    have h :=
      _root_.BranchProc.ProbabilityTheory.RandomWalk.eventually_pow_succ_div_le_remainingMass_killedIncrementKernel_Icc
        ν outerLower outerUpper returnLower returnUpper scale length id
        lowerBound hlength hblock
    filter_upwards [h, Asymptotics.IsSmallDeviationScale.eventually_pos hscale]
      with n hn hscalePos
    simpa only [probability, exponent, id_eq] using hn
      (⟨scale n * initial, by
        constructor <;> nlinarith [hinitial.1, hinitial.2,
          hscalePos]⟩ :
        Set.Icc (scale n * returnLower) (scale n * returnUpper))
  have hlowerBoundTop : lowerBound ≠ ⊤ :=
    ne_of_lt (hlowerBoundOne.trans_lt ENNReal.one_lt_top)
  have hlowerBoundReal : 0 < lowerBound.toReal :=
    ENNReal.toReal_pos hlowerBound.ne' hlowerBoundTop
  have hlog : ∀ᶠ n in atTop,
      coefficient n * Real.log lowerBound.toReal ≤
        scale n ^ 2 / (n : ℝ) * Real.log (probability n).toReal := by
    filter_upwards [hprobability, eventually_gt_atTop 0]
      with n hn hnPos
    have hprobabilityOne : probability n ≤ 1 := by
      exact Kernel.remainingMass_le_one
        (killedIncrementKernel ν
          (Set.Icc (scale n * outerLower) (scale n * outerUpper))
          measurableSet_Icc) n _
    have hprobabilityTop : probability n ≠ ⊤ :=
      ne_of_lt (hprobabilityOne.trans_lt ENNReal.one_lt_top)
    have hpowTop : lowerBound ^ exponent n ≠ ⊤ := by
      exact ENNReal.pow_ne_top hlowerBoundTop
    have hreal : (lowerBound ^ exponent n).toReal ≤
        (probability n).toReal :=
      (ENNReal.toReal_le_toReal hpowTop hprobabilityTop).2 hn
    have hlogReal := Real.log_le_log
      (by simpa [ENNReal.toReal_pow] using
        pow_pos hlowerBoundReal (exponent n)) hreal
    rw [ENNReal.toReal_pow, Real.log_pow] at hlogReal
    have hratioNonneg : 0 ≤ scale n ^ 2 / (n : ℝ) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hlogReal hratioNonneg
    calc
      coefficient n * Real.log lowerBound.toReal =
          scale n ^ 2 / (n : ℝ) *
            ((exponent n : ℝ) * Real.log lowerBound.toReal) := by
        dsimp [coefficient]
        ring
      _ ≤ _ := hmul
  have hcoefficient : Tendsto coefficient atTop
      (nhds (1 / ((blocks : ℝ) * constant))) := by
    simpa [coefficient, exponent, length] using
      _root_.BranchProc.Asymptotics.IsSmallDeviationScale.tendsto_succ_completeReturnBlockCount_mul_sq_div hscale
        hconstant hblocks
  have hleft : Tendsto
      (fun n => coefficient n * Real.log lowerBound.toReal) atTop
      (nhds ((1 / ((blocks : ℝ) * constant)) *
        Real.log lowerBound.toReal)) :=
    hcoefficient.mul_const _
  have hrightUpper : ∀ᶠ n in atTop,
      scale n ^ 2 / (n : ℝ) * Real.log (probability n).toReal ≤ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hprobabilityOne : probability n ≤ 1 := by
      exact Kernel.remainingMass_le_one
        (killedIncrementKernel ν
          (Set.Icc (scale n * outerLower) (scale n * outerUpper))
          measurableSet_Icc) n _
    have htoRealOne : (probability n).toReal ≤ 1 := by
      exact (ENNReal.toReal_le_toReal
        (ne_of_lt (hprobabilityOne.trans_lt ENNReal.one_lt_top))
        ENNReal.one_ne_top).2 hprobabilityOne
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos ENNReal.toReal_nonneg htoRealOne)
  calc
    (1 / ((blocks : ℝ) * constant)) * Real.log lowerBound.toReal =
        atTop.liminf
          (fun n => coefficient n * Real.log lowerBound.toReal) :=
      hleft.liminf_eq.symm
    _ ≤ atTop.liminf (fun n =>
        scale n ^ 2 / (n : ℝ) * Real.log (probability n).toReal) :=
      Filter.liminf_le_liminf hlog hleft.isBoundedUnder_ge
        (Filter.isCoboundedUnder_ge_of_eventually_le atTop hrightUpper)
    _ = _ := rfl

/-- The preceding return-block argument stated as the horizontal-tube event.
The starting point is zero, so the normalized return interval must contain
zero.  This covers the interior horizontal-tube lower bound; boundary tubes
require a separate entrance estimate. -/
theorem mul_log_toReal_le_liminf_normalizedLog_horizontalTubeProbability_of_return
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {scale : ℕ → ℝ} (hscale : IsMogulskiiScale scale)
    {constant : ℝ} (hconstant : 0 < constant)
    {blocks : ℕ} (hblocks : 0 < blocks)
    {a returnLower returnUpper : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hreturnZero : (0 : ℝ) ∈ Set.Icc returnLower returnUpper)
    (lowerBound : ENNReal) (hlowerBound : 0 < lowerBound)
    (hlowerBoundOne : lowerBound ≤ 1)
    (hblock : ∀ᶠ n in atTop,
      ∃ hscalePos : 0 < scale n, ∀ x : Set.Icc returnLower returnUpper,
        lowerBound ≤ returnKernel ν
          (Set.Icc (scale n * (-a)) (scale n * (1 - a))) measurableSet_Icc
          (Set.Icc (scale n * returnLower) (scale n * returnUpper)) measurableSet_Icc
          (blocks * Asymptotics.diffusiveBlockLength constant scale n)
          ⟨scale n * x, by
            constructor <;> nlinarith [x.property.1, x.property.2,
              hscalePos, ha0, ha1]⟩ univ) :
    (1 / ((blocks : ℝ) * constant)) * Real.log lowerBound.toReal ≤
      atTop.liminf (fun n =>
        scale n ^ 2 / (n : ℝ) *
          Real.log (horizontalTubeProbability
            (iidSequenceLaw ν) a (scale n) n).toReal) := by
  have hkernel :=
    mul_log_toReal_le_liminf_normalizedLog_remainingMass_of_return
      ν hscale hconstant hblocks hreturnZero lowerBound
      hlowerBound hlowerBoundOne hblock
  convert hkernel using 1
  apply congrArg (fun f => atTop.liminf f)
  funext n
  congr 1
  simp only [mul_zero]
  have hmass : Kernel.remainingMass
      (killedIncrementKernel ν
        (Set.Icc (scale n * (-a)) (scale n * (1 - a))) measurableSet_Icc)
      n 0 = horizontalTubeProbability
        (iidSequenceLaw ν) a (scale n) n := by
    exact
      remainingMass_killedIncrementKernel_scaled_Icc_eq_horizontalTubeProbability
        ν a (scale n) n
  rw [hmass]

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii
