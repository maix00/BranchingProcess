/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.LiminfLimsup
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.UpperEnergy
public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.StepCorridor
public import BranchProc.Probability.Process.RandomWalk.Path.Corridor.Horizontal.Core
public import BranchProc.Probability.Process.RandomWalk.Path.Representation.Cadlag
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Core
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.Basic
public import BranchProc.Probability.Process.Stable.Levy
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.Sequence.IID.Basic
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Lemmas.Partition.Positivity
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Lemmas.RangeProbability
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Rate.Upper

namespace BranchProc

/-!
# Stable range-rate bounds on floor-rounded corridor cells

Write $S_j=\sum_{k=1}^j X_k$ for the partial sums with i.i.d. increments of
law $\nu$, $s_n=\mathrm{scale}(n)$, and
$\rho_n=\operatorname{stableSmallDeviationRate}(\alpha,\nu,\mathrm{scale},n)$.
Put $Y_n^\xi=\operatorname{normalizedStepCadlagPathIcc}(\mathrm{scale},n,\xi)$.
For a step corridor with event $A_n=\{\xi:Y_n^\xi\in\operatorname{corridorSet}(U,L)\}$,
the selected-cell conclusion is
\[
 \limsup_{n\to\infty}\rho_n\log\mathbb P_\nu(A_n)
 \le \sum_{i\in s}\Delta t_i
 \left[\frac{C}{((h_i+\eta_i)/2)^\alpha}+2\delta_i\right]
 +\delta_0,
\]
where $\Delta t_i$ is the common-partition cell duration, $h_i$ is the width
between the selected lower and upper traces, $\eta_i$ its geometric margin, $\delta_i$ its cell slack, and
$\delta_0>0$ is the aggregate slack. The first theorem gives the corresponding
one-cell range-probability bound; the third applies the selected-cell result
to continuous admissible step corridors.

For the one-cell result, if $m_{n,i}$ is the floor-rounded cell horizon and
$R_{n,i}(w)=\mathbb P_\nu(\max_{0\le j,k\le m_{n,i}}|S_j-S_k|<ws_n)$, then
\[
 \limsup_{n\to\infty}\rho_n\log R_{n,i}(w)
 \le \Delta t_i\left[\frac{C}{((w+\eta)/2)^\alpha}+2\varepsilon\right],
\]
  when the enlarged-width rate is negative, the cell probabilities are
  eventually positive, and their normalized logarithms are lower-cobounded.

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.limsup_commonPartitionCellRangeProbability_le_of_escapeRate`:
  the normalized log-probability of one floor-rounded partition-cell range
  has limsup at most its time length times the stable escape rate for that
  cell's width.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.limsup_scaledLog_normalizedStepCorridor_le_selectedCellRates`:
  if each selected cell has a negative enlarged-width rate, then the limsup
  for the full corridor is at most the sum of the selected cell rates plus
  the prescribed aggregate slack.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.limsup_scaledLog_normalizedStepCorridor_le_selectedCellRates_of_stepCorridor`:
  the preceding finite-cell estimate applies to a continuous admissible step
  corridor using its common partition and endpoint traces.

This adapter applies the stable one-block range estimate to the actual
half-open cells used by the discrete finite-partition argument. The source
uses a floor at both endpoints; the missing terminal position contributes no
macroscopic time after normalization.

These are the finite-cell upper estimates in the proof of Theorem 1,
equation (15), of A. A. Mogul'skii, “Small deviations in the sample function
space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, “Small Deviations in a Space of Trajectories,” *Theory
of Probability and Its Applications* 19(4) (1975), 726--736, DOI
10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.Path.Block.Partition.StepCorridor

open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- The stable range-probability upper rate for one actual common-partition
cell. The discrete range horizon is the cell's floor-rounded length minus its
unrestricted terminal position, and its limiting duration is the real cell
length. -/
theorem limsup_commonPartitionCellRangeProbability_le_of_escapeRate
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α C : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα : 0 < α) (hα₂ : α ≤ 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
    {width margin ε : ℝ} (hwidth : 0 < width)
    (hmargin : 0 < margin) (hε : 0 < ε)
    (hnegative : C / (((width + margin) / 2) ^ α) + 2 * ε < 0)
    (hpositive : ∀ᶠ n : ℕ in atTop,
      0 < partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
        (width * scale n) (commonPartitionCellStepLength n upper lower i - 1))
    (hlowerCobounded : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n => stableSmallDeviationRate α ν scale n * Real.log
        (partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
          (width * scale n) (commonPartitionCellStepLength n upper lower i - 1)).toReal)) :
    atTop.limsup (fun n => stableSmallDeviationRate α ν scale n * Real.log
      (partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
        (width * scale n) (commonPartitionCellStepLength n upper lower i - 1)).toReal) ≤
      ((StepBoundary.commonPartitionGrid upper lower (i.val + 1) : unitInterval) -
        StepBoundary.commonPartitionGrid upper lower i.val) *
        (C / (((width + margin) / 2) ^ α) + 2 * ε) := by
  have htime := tendsto_commonPartitionCellRangeHorizon_div_nat upper lower i
  simpa using
    limsup_stableSmallDeviationRate_mul_log_partialSumRangeOscillationLTProbability_le_of_escapeRate_on_segment
      hscale hα hα₂ hslow hEscape hDOA htightBase hwidth
      (τ := (StepBoundary.commonPartitionGrid upper lower (i.val + 1) : ℝ) -
        StepBoundary.commonPartitionGrid upper lower i.val)
      (by
        have hgrid := StepBoundary.commonPartitionGrid_strictSucc
          upper lower i.val i.isLt
        exact sub_pos.mpr (by exact_mod_cast hgrid))
      (by simpa using htime) hmargin hε hnegative hpositive hlowerCobounded

/-- The discrete M₂ corridor upper rate follows by applying the one-cell
stable range estimate to every finite-width half-open cell and multiplying
the independent block bounds. Positivity and lower coboundedness are explicit
inputs because they are supplied by the separate return/lower argument and
are needed for real logarithms and the limsup. -/
theorem limsup_scaledLog_normalizedStepCorridor_le_selectedCellRates
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α C : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα : 0 < α) (hα₂ : α ≤ 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    (upper lower : StepBoundary)
    (s : Finset (Fin ((StepBoundary.commonKnots upper lower).card - 1)))
    (lo hi : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (hlower : ∀ i ∈ s,
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) =
        (lo i : EReal))
    (hupper : ∀ i ∈ s,
      upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) =
        (hi i : EReal))
    (margin cellSlack : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    {aggregateSlack : ℝ}
    (hmargin : ∀ i ∈ s, 0 < margin i)
    (hcellSlack : ∀ i ∈ s, 0 < cellSlack i)
    (haggregateSlack : 0 < aggregateSlack)
    (hwidth : ∀ i ∈ s, 0 < hi i - lo i)
    (hnegative : ∀ i ∈ s,
      C / (((hi i - lo i + margin i) / 2) ^ α) + 2 * cellSlack i < 0)
    (hcorridorPositive : ∀ᶠ n : ℕ in atTop,
      0 < iidSequenceLaw ν {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet upper lower})
    (hcorridorCobounded : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n => stableSmallDeviationRate α ν scale n * Real.log
        (iidSequenceLaw ν {increment : ℕ → ℝ |
          RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
            Skorokhod.PathClass.StepCorridor.corridorSet upper lower}).toReal)) :
    atTop.limsup (fun n => stableSmallDeviationRate α ν scale n * Real.log
      (iidSequenceLaw ν {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet upper lower}).toReal) ≤
      (∑ i ∈ s,
        ((StepBoundary.commonPartitionGrid upper lower (i.val + 1) : unitInterval) -
          StepBoundary.commonPartitionGrid upper lower i.val) *
          (C / (((hi i - lo i + margin i) / 2) ^ α) + 2 * cellSlack i)) +
        aggregateSlack := by
  let corridorProbability : ℕ → ENNReal := fun n =>
    iidSequenceLaw ν {increment : ℕ → ℝ |
      RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
        Skorokhod.PathClass.StepCorridor.corridorSet upper lower}
  let cellProbability : Fin ((StepBoundary.commonKnots upper lower).card - 1) →
      ℕ → ENNReal := fun i n =>
    partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
      ((hi i - lo i) * scale n)
      (commonPartitionCellStepLength n upper lower i - 1)
  let corridorRate : ℕ → ℝ := fun n =>
    stableSmallDeviationRate α ν scale n *
      Real.log (corridorProbability n).toReal
  let cellRate : Fin ((StepBoundary.commonKnots upper lower).card - 1) →
      ℕ → ℝ := fun i n =>
    stableSmallDeviationRate α ν scale n *
      Real.log (cellProbability i n).toReal
  let cellRateLimit : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ :=
    fun i =>
      (((StepBoundary.commonPartitionGrid upper lower (i.val + 1) : unitInterval) : ℝ) -
        StepBoundary.commonPartitionGrid upper lower i.val) *
        (C / (((hi i - lo i + margin i) / 2) ^ α) + 2 * cellSlack i)
  have hcellInputs : ∀ i ∈ s,
      (∀ᶠ n : ℕ in atTop, 0 < cellProbability i n) ∧
        Filter.IsCoboundedUnder (· ≤ ·) atTop (cellRate i) := by
    intro i hi
    have hhorizon : ∀ᶠ n : ℕ in atTop,
        commonPartitionCellStepLength n upper lower i - 1 ≤ n :=
      Filter.Eventually.of_forall fun n =>
        (Nat.sub_le _ _).trans (commonPartitionCellStepLength_le n upper lower i)
    simpa [cellProbability, cellRate] using
      ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_partialSumRangeOscillationLTProbability_pos_and_rateLog_cobounded
        hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase
        (hwidth i hi) hhorizon
  have hscalePos : ∀ᶠ n : ℕ in atTop, 0 < scale n :=
    hscale.eventually_scale_pos
  have hlengthPos : ∀ᶠ n : ℕ in atTop,
      ∀ i ∈ s, 0 < commonPartitionCellStepLength n upper lower i :=
    (Finset.eventually_all s).2 fun i hi =>
      eventually_commonPartitionCellStepLength_pos upper lower i
  have hproduct : ∀ᶠ n : ℕ in atTop,
      corridorProbability n ≤ ∏ i ∈ s, cellProbability i n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hscalePos, hlengthPos]
      with n hn hs hlen
    simpa [corridorProbability, cellProbability, mul_comm] using
      ProbabilityTheory.RandomWalk.Path.Block.Partition.StepCorridor.iidSequenceLaw_normalizedStepCorridor_le_selectedCellRangeProduct
        ν hn hs upper lower s lo hi hlower hupper hlen
  have hcorridorLeOne (n : ℕ) : corridorProbability n ≤ 1 := by
    calc
      corridorProbability n ≤ iidSequenceLaw ν Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hcellLeOne (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
      (n : ℕ) : cellProbability i n ≤ 1 := by
    calc
      cellProbability i n ≤ iidSequenceLaw ν Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hrateNonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ stableSmallDeviationRate α ν scale n := by
    have hscaleTop := hscale.scale_tendsto_atTop
    have hslowPos : ∀ᶠ n : ℕ in atTop,
        0 < stableSlowVariation α ν (scale n) :=
      hscaleTop.eventually hslow.eventually_pos
    filter_upwards [eventually_gt_atTop (0 : ℕ), hscale.eventually_scale_pos,
      hslowPos] with n hn hs hL
    rw [stableSmallDeviationRate]
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hcellPositiveAll : ∀ᶠ n : ℕ in atTop,
      ∀ i ∈ s, 0 < cellProbability i n :=
    (Finset.eventually_all s).2 fun i hi => by
      simpa [cellProbability] using (hcellInputs i hi).1
  have hlogProduct : ∀ᶠ n : ℕ in atTop,
      Real.log (corridorProbability n).toReal ≤
        ∑ i ∈ s, Real.log (cellProbability i n).toReal := by
    filter_upwards [hproduct, hcorridorPositive, hcellPositiveAll]
      with n hprod hp hcells
    have hpTop : corridorProbability n ≠ ⊤ := by
      exact ne_of_lt (hcorridorLeOne n |>.trans_lt ENNReal.one_lt_top)
    have hprodTop : (∏ i ∈ s, cellProbability i n) ≠ ⊤ :=
      ENNReal.prod_ne_top (by
        intro i hi
        exact ne_of_lt (hcellLeOne i n |>.trans_lt ENNReal.one_lt_top))
    have hrealBound : (corridorProbability n).toReal ≤
        (∏ i ∈ s, cellProbability i n).toReal :=
      (ENNReal.toReal_le_toReal hpTop hprodTop).2 hprod
    have hpRealPos : 0 < (corridorProbability n).toReal :=
      ENNReal.toReal_pos (ne_of_gt hp) hpTop
    have hcellRealPos (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
        (hi : i ∈ s) : 0 < (cellProbability i n).toReal := by
      exact ENNReal.toReal_pos (ne_of_gt (hcells i hi))
        (ne_of_lt (hcellLeOne i n |>.trans_lt ENNReal.one_lt_top))
    have hlog := Real.log_le_log hpRealPos hrealBound
    rw [ENNReal.toReal_prod,
      Real.log_prod (fun i hi => ne_of_gt (hcellRealPos i hi))] at hlog
    exact hlog
  have hrateLeCellRates : ∀ᶠ n : ℕ in atTop,
      corridorRate n ≤ ∑ i ∈ s, cellRate i n := by
    filter_upwards [hlogProduct, hrateNonneg] with n hlog hrate
    have hmul := mul_le_mul_of_nonneg_left hlog hrate
    simpa [corridorRate, cellRate, cellProbability, Finset.mul_sum] using hmul
  have hcellRateBounded (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
      (hi : i ∈ s) : Filter.IsBoundedUnder (· ≤ ·) atTop (cellRate i) := by
    apply Filter.isBoundedUnder_of_eventually_le (a := 0)
    filter_upwards [(hcellInputs i hi).1, hrateNonneg] with n hpos hrate
    have hqTop : cellProbability i n ≠ ⊤ :=
      ne_of_lt (hcellLeOne i n |>.trans_lt ENNReal.one_lt_top)
    have hqRealPos : 0 < (cellProbability i n).toReal :=
      ENNReal.toReal_pos (ne_of_gt hpos) hqTop
    have hqRealLe : (cellProbability i n).toReal ≤ 1 := by
      exact (ENNReal.toReal_le_toReal hqTop ENNReal.one_ne_top).2 (hcellLeOne i n)
    have hlog : Real.log (cellProbability i n).toReal ≤ 0 :=
      Real.log_nonpos (le_of_lt hqRealPos) hqRealLe
    dsimp [cellRate]
    exact mul_nonpos_of_nonneg_of_nonpos hrate hlog
  have hcellRateLimit (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
      (hi : i ∈ s) : atTop.limsup (cellRate i) ≤ cellRateLimit i := by
    simpa [cellRate, cellProbability, cellRateLimit] using
      limsup_commonPartitionCellRangeProbability_le_of_escapeRate
        hscale hα hα₂ hslow hEscape hDOA htightBase upper lower i
        (hwidth i hi) (hmargin i hi) (hcellSlack i hi)
        (hnegative i hi) (by simpa [cellProbability] using (hcellInputs i hi).1)
        (by simpa [cellRate, cellProbability] using (hcellInputs i hi).2)
  let δ : ℝ := aggregateSlack / ((s.card : ℝ) + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hcellNear : ∀ᶠ n : ℕ in atTop,
      ∀ i ∈ s, cellRate i n < cellRateLimit i + δ :=
    (Finset.eventually_all s).2 fun i hi =>
      Filter.eventually_lt_add_pos_of_limsup_le
        (hcellRateBounded i hi) (hcellRateLimit i hi) hδ
  have hcardδ : (s.card : ℝ) * δ ≤ aggregateSlack := by
    dsimp [δ]
    have hden : 0 < (s.card : ℝ) + 1 := by positivity
    have hratio : (s.card : ℝ) / ((s.card : ℝ) + 1) ≤ 1 := by
      apply (div_le_one hden).2
      have hcard : 0 ≤ (s.card : ℝ) := by exact_mod_cast Nat.zero_le s.card
      linarith
    calc
      (s.card : ℝ) * (aggregateSlack / ((s.card : ℝ) + 1)) =
          aggregateSlack * ((s.card : ℝ) / ((s.card : ℝ) + 1)) := by ring
      _ ≤ aggregateSlack * 1 :=
        mul_le_mul_of_nonneg_left hratio haggregateSlack.le
      _ = aggregateSlack := by ring
  have heventual : ∀ᶠ n : ℕ in atTop,
      corridorRate n ≤ (∑ i ∈ s, cellRateLimit i) + aggregateSlack := by
    filter_upwards [hcellNear, hrateLeCellRates] with n hnear hrate
    have hsum : (∑ i ∈ s, cellRate i n) ≤
        (∑ i ∈ s, cellRateLimit i) + (s.card : ℝ) * δ := by
      calc
        (∑ i ∈ s, cellRate i n) ≤ ∑ i ∈ s, (cellRateLimit i + δ) :=
          Finset.sum_le_sum fun i hi => (hnear i hi).le
        _ = (∑ i ∈ s, cellRateLimit i) + (s.card : ℝ) * δ := by
          rw [Finset.sum_add_distrib]
          simp [nsmul_eq_mul]
    exact hrate.trans (by linarith [hsum, hcardδ])
  exact Filter.limsup_le_of_le hcorridorCobounded heventual

/-- The selected-cell upper estimate is available directly for an `M₂`
corridor. Its continuous admissible path supplies start admissibility and
trace separation; the endpoint-core product lower bound supplies the
positivity and logarithmic lower coboundedness required by the real-log
adapter. -/
theorem limsup_scaledLog_normalizedStepCorridor_le_selectedCellRates_of_stepCorridor
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α C : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα : 0 < α) (hα₂ : α ≤ 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    (c : Skorokhod.PathClass.StepCorridor.ContinuousAdmissibleStepCorridor)
    (s : Finset (Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1)))
    (lo hi : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1) → ℝ)
    (hlower : ∀ i ∈ s,
      c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) =
        (lo i : EReal))
    (hupper : ∀ i ∈ s,
      c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) =
        (hi i : EReal))
    (margin cellSlack : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1) → ℝ)
    {aggregateSlack : ℝ}
    (hmargin : ∀ i ∈ s, 0 < margin i)
    (hcellSlack : ∀ i ∈ s, 0 < cellSlack i)
    (haggregateSlack : 0 < aggregateSlack)
    (hwidth : ∀ i ∈ s, 0 < hi i - lo i)
    (hnegative : ∀ i ∈ s,
      C / (((hi i - lo i + margin i) / 2) ^ α) + 2 * cellSlack i < 0) :
    atTop.limsup (fun n => stableSmallDeviationRate α ν scale n * Real.log
      (iidSequenceLaw ν {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet
            c.upper c.lower}).toReal) ≤
      (∑ i ∈ s,
        ((StepBoundary.commonPartitionGrid c.upper c.lower (i.val + 1) : unitInterval) -
          StepBoundary.commonPartitionGrid c.upper c.lower i.val) *
          (C / (((hi i - lo i + margin i) / 2) ^ α) + 2 * cellSlack i)) +
        aggregateSlack := by
  obtain ⟨hstart, hsep⟩ :=
    Skorokhod.PathClass.StepCorridor.hasContinuousAdmissiblePath_implies_startAndTraceSeparated
      c.hasContinuousAdmissiblePath
  have hcorridor :=
    ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_iidSequenceLaw_normalizedStepCorridor_pos
      hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase c.upper c.lower
      hstart hsep
  exact limsup_scaledLog_normalizedStepCorridor_le_selectedCellRates
    hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase c.upper c.lower
    s lo hi hlower hupper margin cellSlack hmargin hcellSlack
    haggregateSlack hwidth hnegative
    hcorridor.1 hcorridor.2

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
