/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Path.Partition
import BranchProc.Probability.Distributions.Moments.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.Maximal
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Scale.Basic
import BranchProc.Analysis.Asymptotics.Scale.Block.Diffusive
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Blocks.Lemmas.FinitePartition

namespace BranchProc

/-!
# Finite-partition lower bounds for corridor return kernels

## Internal proof declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Blocks.gaussianProduct_le_liminf_returnKernel_add`:
  with centered unit second moment, the error can be taken as
  $m(c/r^2+e)$ for block constant $c$, endpoint margin $r$, and $e>0$.

The estimate with an explicit within-block control is private to this proof.
The finite-dimensional Gaussian endpoint estimate is combined with the
quantitative within-block error while retaining a final endpoint constraint.
The resulting event is identified with one transition of the outer-killed,
inner-return block kernel. This is the return-block step in Theorem 3,
Section 4 of A. A. Mogul'skii, “Small deviations in the sample function
space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755–765;
English translation, “Small Deviations in a Space of Trajectories,” *Theory
of Probability and Its Applications* 19(4) (1975), 726–736, DOI
10.1137/1119081.

In particular, with $q_n=\operatorname{diffusiveBlockLength}(C,s,n)$, the
module proves
\[
\prod_{j<m}\mathbb P\!\left(Z\in
  \left(\frac{y_j-r}{\sqrt C},\frac{y_j+r}{\sqrt C}\right)\right)
\leq \liminf_{n\to\infty}
  K_{[s_n a,s_n b]}^{m q_n}(s_n x,[s_n c,s_n d])
 +\operatorname{ofReal}\!\left(m\left(\frac{C}{\rho^2}+e\right)\right),
\]
under the theorem's endpoint-margin hypotheses; $\rho$ is the endpoint
margin, $r$ is the block radius, $e>0$ is the maximal-bound error, and
$K_{[s_n a,s_n b]}$ is the killed transition kernel restricted to return
endpoints in $[s_n c,s_n d]$. Here $Z\sim N(0,1)$.
-/

open _root_.Filter _root_.MeasureTheory _root_.Set

section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Blocks
open _root_.ProbabilityTheory



/-- With a fixed block constant and explicit tightness control, a Gaussian
block product bounds the `liminf` mass of staying in an outer interval and
returning to an inner interval at the end of the block. -/
private lemma gaussianProduct_le_liminf_returnKernel_add_of_eventually_control
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsCenteredUnitSecondMoment ν)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hscaleNonneg : ∀ n, 0 ≤ scale n)
    {constant : ℝ} (hconstant : 0 < constant)
    {blocks : ℕ} (hblocks : 0 < blocks)
    {outerLower outerUpper returnLower returnUpper initial : ℝ}
    (hinitialOuter : initial ∈ Set.Icc outerLower outerUpper)
    (hinitialReturn : initial ∈ Set.Icc returnLower returnUpper)
    {endpointMargin blockRadius error : ℝ}
    (hblockRadius : 0 < blockRadius)
    (target : ℕ → ℝ)
    (hstartMargin : ∀ k < blocks,
      outerLower - initial + endpointMargin +
            (blocks : ℝ) * blockRadius <
          ∑ j ∈ Finset.range k, target j ∧
        ∑ j ∈ Finset.range k, target j <
          outerUpper - initial - endpointMargin -
            (blocks : ℝ) * blockRadius)
    (hfinalMargin :
      returnLower - initial + (blocks : ℝ) * blockRadius <
          ∑ j ∈ Finset.range blocks, target j ∧
        ∑ j ∈ Finset.range blocks, target j <
          returnUpper - initial - (blocks : ℝ) * blockRadius)
    (hcontrol : ∀ᶠ n in atTop, ∀ lower upper : ℕ → ℝ,
      ∀ final : Set (ℕ → ℝ),
      (iidSequenceLaw ν)
          ({increment | ∀ j < blocks,
            AdditivePath.displacement
                (j * Asymptotics.diffusiveBlockLength constant scale n) increment /
                scale n ∈
              Set.Ioo (lower j + endpointMargin)
                (upper j - endpointMargin)} ∩ final) ≤
        (iidSequenceLaw ν)
            ({increment | ∀ j < blocks,
              ∀ k ≤ Asymptotics.diffusiveBlockLength constant scale n,
                AdditivePath.displacement
                    (j * Asymptotics.diffusiveBlockLength constant scale n + k)
                      increment ∈
                  Set.Icc (scale n * lower j)
                    (scale n * upper j)} ∩ final) +
          ENNReal.ofReal
            (blocks * (constant / endpointMargin ^ 2 + error))) :
    (∏ j : Fin blocks,
        gaussianReal 0 1
          (Set.Ioo
            ((target j - blockRadius) / Real.sqrt constant)
            ((target j + blockRadius) / Real.sqrt constant))) ≤
      atTop.liminf (fun n =>
        returnKernel ν
            (Set.Icc (scale n * outerLower) (scale n * outerUpper))
            measurableSet_Icc
            (Set.Icc (scale n * returnLower) (scale n * returnUpper))
            measurableSet_Icc
            (blocks * Asymptotics.diffusiveBlockLength constant scale n)
            ⟨scale n * initial, by
              constructor <;> nlinarith [hinitialReturn.1, hinitialReturn.2,
                hscaleNonneg n]⟩ Set.univ +
          ENNReal.ofReal
            (blocks * (constant / endpointMargin ^ 2 + error))) := by
  let endpointLower : ℕ → ℝ := fun k =>
    if k < blocks then outerLower - initial + endpointMargin
    else returnLower - initial
  let endpointUpper : ℕ → ℝ := fun k =>
    if k < blocks then outerUpper - initial - endpointMargin
    else returnUpper - initial
  have hmargin : ∀ k ≤ blocks,
      endpointLower k + (blocks : ℝ) * blockRadius <
          ∑ j ∈ Finset.range k, target j ∧
        ∑ j ∈ Finset.range k, target j <
          endpointUpper k - (blocks : ℝ) * blockRadius := by
    intro k hk
    by_cases hlt : k < blocks
    · simpa [endpointLower, endpointUpper, hlt] using hstartMargin k hlt
    · have heq : k = blocks := by omega
      simpa [endpointLower, endpointUpper, heq] using hfinalMargin
  have hlengthAtTop :=
    Asymptotics.tendsto_diffusiveBlockLength_atTop_of_tendsto_atTop
      hscale hconstant
  have hendpoint :=
    prod_gaussian_Ioo_le_liminf_measure_partitionEndpoints
    ν hν.1 hν.2 hscale hconstant hblockRadius target
      endpointLower endpointUpper hmargin
  refine hendpoint.trans (Filter.liminf_le_liminf ?_)
  filter_upwards [hcontrol, hscale.eventually (eventually_gt_atTop 0),
      hlengthAtTop.eventually (eventually_gt_atTop 0)]
    with n hn hscalePos hlength
  let length := Asymptotics.diffusiveBlockLength constant scale n
  let final : Set (ℕ → ℝ) := {increment |
    AdditivePath.displacement (blocks * length) increment / scale n ∈
      Set.Ioo (returnLower - initial) (returnUpper - initial)}
  have htoStartFinal :
      {increment : ℕ → ℝ | ∀ k ≤ blocks,
          AdditivePath.displacement (k * length) increment / scale n ∈
            Set.Ioo (endpointLower k) (endpointUpper k)} ⊆
        ({increment | ∀ j < blocks,
          AdditivePath.displacement (j * length) increment / scale n ∈
            Set.Ioo
              (outerLower - initial + endpointMargin)
              (outerUpper - initial - endpointMargin)} ∩ final) := by
    intro increment hendpoints
    constructor
    · intro j hj
      simpa [endpointLower, endpointUpper, hj] using hendpoints j hj.le
    · have hlast := hendpoints blocks le_rfl
      simpa [final, endpointLower, endpointUpper] using hlast
  have hc := hn (fun _ => outerLower - initial)
    (fun _ => outerUpper - initial) final
  have htoReturn :
      ({increment : ℕ → ℝ | ∀ j < blocks, ∀ k ≤ length,
          AdditivePath.displacement (j * length + k) increment ∈
            Set.Icc (scale n * (outerLower - initial))
              (scale n * (outerUpper - initial))} ∩ final) ⊆
        {increment | (∀ j < blocks, ∀ k ≤ length,
          scale n * initial + AdditivePath.displacement (j * length + k) increment ∈
            Set.Icc (scale n * outerLower) (scale n * outerUpper)) ∧
          scale n * initial + AdditivePath.displacement (blocks * length) increment ∈
            Set.Icc (scale n * returnLower) (scale n * returnUpper)} := by
    rintro increment ⟨hcorridor, hfinal⟩
    constructor
    · intro j hj k hk
      have hp := hcorridor j hj k hk
      constructor
      · calc
          scale n * outerLower = scale n * initial +
              scale n * (outerLower - initial) := by ring
          _ ≤ scale n * initial +
              AdditivePath.displacement (j * length + k) increment :=
            by linarith [hp.1]
      · calc
          scale n * initial + AdditivePath.displacement (j * length + k) increment ≤
              scale n * initial + scale n * (outerUpper - initial) :=
            by linarith [hp.2]
          _ = scale n * outerUpper := by ring
    · have hfinal' := hfinal
      change AdditivePath.displacement (blocks * length) increment / scale n ∈
        Set.Ioo (returnLower - initial) (returnUpper - initial) at hfinal'
      constructor
      · have := (lt_div_iff₀ hscalePos).mp hfinal'.1
        nlinarith
      · have := (div_lt_iff₀ hscalePos).mp hfinal'.2
        nlinarith
  have hinitialOuterScaled : scale n * initial ∈
      Set.Icc (scale n * outerLower) (scale n * outerUpper) := by
    constructor <;> nlinarith [hinitialOuter.1, hinitialOuter.2]
  have hreturn := returnKernel_Icc_apply_univ_mul_eq_blockCorridors_endsIn
    ν hinitialOuterScaled
      (show scale n * initial ∈
        Set.Icc (scale n * returnLower) (scale n * returnUpper) by
          constructor <;> nlinarith [hinitialReturn.1, hinitialReturn.2])
      hblocks hlength
  calc
    _ ≤ (iidSequenceLaw ν)
        ({increment | ∀ j < blocks,
          AdditivePath.displacement (j * length) increment / scale n ∈
            Set.Ioo
              (outerLower - initial + endpointMargin)
              (outerUpper - initial - endpointMargin)} ∩ final) :=
      measure_mono htoStartFinal
    _ ≤ _ := by
      have hmono := measure_mono
        (μ := iidSequenceLaw ν) htoReturn
      have hadd :
          (iidSequenceLaw ν)
              ({increment : ℕ → ℝ | ∀ j < blocks, ∀ k ≤ length,
                AdditivePath.displacement (j * length + k) increment ∈
                  Set.Icc (scale n * (outerLower - initial))
                    (scale n * (outerUpper - initial))} ∩ final) +
              ENNReal.ofReal
                (blocks * (constant / endpointMargin ^ 2 + error)) ≤
            (iidSequenceLaw ν)
              {increment | (∀ j < blocks, ∀ k ≤ length,
                scale n * initial + AdditivePath.displacement (j * length + k) increment ∈
                  Set.Icc (scale n * outerLower) (scale n * outerUpper)) ∧
                scale n * initial + AdditivePath.displacement (blocks * length) increment ∈
                  Set.Icc (scale n * returnLower) (scale n * returnUpper)} +
              ENNReal.ofReal
                (blocks * (constant / endpointMargin ^ 2 + error)) := by
        exact add_le_add hmono le_rfl
      have hc' := hc.trans hadd
      rw [← hreturn] at hc'
      exact hc'

/-- Quantitative return-kernel lower bound obtained from the centered
unit-second-moment maximal inequality. -/
lemma gaussianProduct_le_liminf_returnKernel_add
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsCenteredUnitSecondMoment ν)
    {scale : ℕ → ℝ} (hscale : IsMogulskiiScale scale)
    (hscaleNonneg : ∀ n, 0 ≤ scale n)
    {constant : ℝ} (hconstant : 0 < constant)
    {blocks : ℕ} (hblocks : 0 < blocks)
    {outerLower outerUpper returnLower returnUpper initial : ℝ}
    (hinitialOuter : initial ∈ Set.Icc outerLower outerUpper)
    (hinitialReturn : initial ∈ Set.Icc returnLower returnUpper)
    {endpointMargin blockRadius error : ℝ}
    (hendpointMargin : 0 < endpointMargin)
    (hblockRadius : 0 < blockRadius) (herror : 0 < error)
    (target : ℕ → ℝ)
    (hstartMargin : ∀ k < blocks,
      outerLower - initial + endpointMargin +
            (blocks : ℝ) * blockRadius <
          ∑ j ∈ Finset.range k, target j ∧
        ∑ j ∈ Finset.range k, target j <
          outerUpper - initial - endpointMargin -
            (blocks : ℝ) * blockRadius)
    (hfinalMargin :
      returnLower - initial + (blocks : ℝ) * blockRadius <
          ∑ j ∈ Finset.range blocks, target j ∧
        ∑ j ∈ Finset.range blocks, target j <
          returnUpper - initial - (blocks : ℝ) * blockRadius) :
    (∏ j : Fin blocks,
        gaussianReal 0 1
          (Set.Ioo
            ((target j - blockRadius) / Real.sqrt constant)
            ((target j + blockRadius) / Real.sqrt constant))) ≤
      atTop.liminf (fun n =>
        returnKernel ν
            (Set.Icc (scale n * outerLower) (scale n * outerUpper))
            measurableSet_Icc
            (Set.Icc (scale n * returnLower) (scale n * returnUpper))
            measurableSet_Icc
            (blocks * Asymptotics.diffusiveBlockLength constant scale n)
            ⟨scale n * initial, by
              constructor <;> nlinarith [hinitialReturn.1, hinitialReturn.2,
                hscaleNonneg n]⟩ Set.univ +
          ENNReal.ofReal
            (blocks * (constant / endpointMargin ^ 2 + error))) := by
  apply gaussianProduct_le_liminf_returnKernel_add_of_eventually_control
    ν hν hscale.tendsto_atTop hscaleNonneg hconstant hblocks hinitialOuter hinitialReturn
      hblockRadius target hstartMargin hfinalMargin
  have hlengthRatio :=
    Asymptotics.IsSmallDeviationScale.tendsto_succ_diffusiveBlockLength_div_sq hscale hconstant
  exact ProbabilityTheory.RandomWalk.eventually_measure_normalizedEndpoints_inter_le_corridors_inter_add_of_lengthRatio
    ν hν (Asymptotics.IsSmallDeviationScale.eventually_pos hscale) hendpointMargin herror
    hlengthRatio blocks

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Blocks
