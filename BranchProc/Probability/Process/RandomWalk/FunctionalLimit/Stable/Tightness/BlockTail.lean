/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Tail
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Law.StoppingTime
public import BranchProc.Probability.Process.RandomWalk.Path.Truncation.Normalized

namespace BranchProc

/-!
# Local block tails under a stable norming

The regular-variation limits for the discarded tail and truncated second
moment turn the normalized hard-truncation estimate into an eventual
small-block bound. The truncation-bias margin is an explicit hypothesis and
is not inferred from stable attraction here.
## Public declarations

Write $S_m=\sum_{i=0}^{m-1}X_i$ for the IID increments, and
\[
 A_{s,\ell}(h)=\left\{\max_{1\le j\le\ell}|S_{s+j}-S_s|\ge h\right\},
 \qquad
 B_{\alpha,r,\theta}(\delta)
 =\delta\left(\frac{2-\alpha}{\alpha}r^{-\alpha}+1+
       \frac{4(r^{2-\alpha}+1)}{\theta^2}\right).
\]
Here $a_n=\texttt{normalization}(n)$ and
$\mathbb P_\nu(A)=(\texttt{iidSequenceLaw}\;\nu)(A)$. For a stopping time
$\tau$, let $A_{\tau,\ell}(h)=\bigcup_{s\in\mathbb N}
\{\tau=s\}\cap A_{s,\ell}(h)$, so an infinite value of $\tau$ contributes no
event. The public bounds below hold eventually in $n$, under the stable
norming and two-sided regular-variation hypotheses stated in the declarations.

- `eventually_measure_blockPrefixExceedance_le_of_stableNorming` proves
  \[
   \mathbb P_\nu\!\left(A_{0,\ell_n}(\theta a_n)\right)
   \le \operatorname{ENNReal.ofReal}\!\left(
     \delta\left(c_T+\frac{4c_M}{\theta^2}\right)\right)
  \]
  from $\frac{\ell_n}{n}\le\delta$, truncation-bias at most
  $\frac{\theta}{2}$, and margins
  $\frac{2-\alpha}{\alpha}r^{-\alpha}<c_T$ and $r^{2-\alpha}<c_M$.
- `eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins`
  specializes this to the same probability bound with
  $c_T=\frac{2-\alpha}{\alpha}r^{-\alpha}+1$ and
  $c_M=r^{2-\alpha}+1$, hence the right side is
  $\operatorname{ENNReal.ofReal}(B_{\alpha,r,\theta}(\delta))$.
- `eventually_measure_blockPrefixExceedanceAfter_le_of_stableNorming` gives
  \[
   \mathbb P_\nu\!\left(A_{\tau_n,\ell_n}(\theta a_n)\right)
   \le\operatorname{ENNReal.ofReal}(B_{\alpha,r,\theta}(\delta))
  \]
  after a discrete stopping time $\tau_n$.
- `eventually_measure_adjacentBlockPrefixExceedance_le_of_stableNorming`
  proves
  \[
   \mathbb P_\nu\!\left(A_{0,\ell_n}(\theta a_n)
     \cap A_{\ell_n,\ell_n}(\theta a_n)\right)
   \le\operatorname{ENNReal.ofReal}(B_{\alpha,r,\theta}(\delta))^2.
  \]
- `eventually_measure_adjacentVariableBlockPrefixExceedance_le_of_stableNorming`
  proves the same squared bound for
  $A_{s_n,p_n}(\theta a_n)\cap A_{s_n+p_n,q_n}(\theta a_n)$ when both
  lengths satisfy $\frac{p_n}{n},\frac{q_n}{n}\le\delta$ and their respective
  bias bounds.
- `eventually_measure_iUnion_adjacentBlockPrefixExceedance_le_of_stableNorming`
  proves
  \[
   \mathbb P_\nu\!\left(\bigcup_{j=0}^{m-1}
      A_{j\ell_n,\ell_n}(\theta a_n)\cap
      A_{(j+1)\ell_n,\ell_n}(\theta a_n)\right)
   \le m\,\operatorname{ENNReal.ofReal}(B_{\alpha,r,\theta}(\delta))^2.
  \]
- `eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_lt_one`,
  `eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_one`,
  and `eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_gt_one`
  give the one-block bound above in the three centering regimes. At index one,
  its right side is
  $\operatorname{ENNReal.ofReal}\!\left(\delta\left(r^{-1}+1+
  \frac{4(r+1)}{\theta^2}\right)\right)$.

-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory

/-- Under a stable norming with regularly varying two-sided tail, a block
whose length is at most a `δ` fraction of the sample size has an eventual
excursion bound of order `δ`. The centering condition is stated explicitly
at the truncation scale; a source-specific adapter must prove it from the
random-walk centering convention. -/
theorem eventually_measure_blockPrefixExceedance_le_of_stableNorming
    {α radiusMultiplier thresholdMultiplier δ tailBound momentBound : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hδ : 0 ≤ δ) (length : ℕ → ℕ)
    (htailBound : ((2 - α) / α) * radiusMultiplier ^ (-α) < tailBound)
    (hmomentBound : radiusMultiplier ^ (2 - α) < momentBound)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ)
    (hbias : ∀ᶠ n in atTop,
      (length n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
        (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n)) ≤
        ENNReal.ofReal (δ * (tailBound + 4 * momentBound / thresholdMultiplier ^ 2)) := by
  have htailBoundPos : 0 < tailBound := by
    have hpos : 0 < ((2 - α) / α) * radiusMultiplier ^ (-α) := by
      positivity
    exact lt_trans hpos htailBound
  have hmomentBoundPos : 0 < momentBound := by
    have hpos : 0 < radiusMultiplier ^ (2 - α) := by
      positivity
    exact lt_trans hpos hmomentBound
  have htailLimit := hnorm.tendsto_nat_mul_twoSidedTail_mul_of_regularlyVarying
    hα₀ hα₂ htail hradius
  have htailBoundEventual : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ν.real
        {x : ℝ | radiusMultiplier * normalization n < |x|} ≤ tailBound := by
    filter_upwards [htailLimit.eventually
      (Iio_mem_nhds htailBound)] with n hn
    exact le_of_lt (by simpa using hn)
  have hmomentLimit :=
    hnorm.tendsto_nat_mul_truncatedSecondMoment_mul_div_sq
      hα₀ hα₂ htail hradius
  have hmomentBoundEventual : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * truncatedSecondMoment ν
          (radiusMultiplier * normalization n) / normalization n ^ 2 ≤ momentBound := by
    filter_upwards [hmomentLimit.eventually
      (Iio_mem_nhds hmomentBound)] with n hn
    exact le_of_lt (by simpa using hn)
  have hscalePos : ∀ᶠ n : ℕ in atTop, 0 < normalization n :=
    hnorm.2.1.eventually (eventually_gt_atTop 0)
  filter_upwards [hlength, hlengthRatio, hbias, htailBoundEventual,
      hmomentBoundEventual, hscalePos, eventually_gt_atTop (0 : ℕ)]
    with n hlengthn hratioN hbiasN htailN hmomentN hscaleN hn
  exact measure_blockPrefixExceedance_le_of_normalizedTruncationBounds
    ν n (length n) hn hscaleN hlengthn hthreshold hδ
    (le_of_lt htailBoundPos) (le_of_lt hmomentBoundPos)
      hratioN htailN hmomentN hbiasN

/-! The following convenience theorem chooses unit additive margins for the
two regularly varying limits. Applications that need an arbitrary error
budget should use the explicit-margin theorem above. -/

/-- Stable local block estimate with unit slack above each asymptotic limit. -/
theorem eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hδ : 0 ≤ δ) (length : ℕ → ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ)
    (hbias : ∀ᶠ n in atTop,
      (length n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n)) ≤
        ENNReal.ofReal
          (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
            4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2)) := by
  convert (eventually_measure_blockPrefixExceedance_le_of_stableNorming
    (tailBound := ((2 - α) / α) * radiusMultiplier ^ (-α) + 1)
    (momentBound := radiusMultiplier ^ (2 - α) + 1)
    hnorm hα₀ hα₂ htail hradius hthreshold hδ length
    (by linarith) (by linarith) hlength hlengthRatio hbias) using 1

/-- A stable-domain one-block estimate remains valid when the block starts at
an arbitrary discrete stopping time, possibly depending on the sample size.
The stopping-time extension follows by conditioning on the finite values of
the time and using independence of the following increments. -/
theorem eventually_measure_blockPrefixExceedanceAfter_le_of_stableNorming
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hδ : 0 ≤ δ) (length : ℕ → ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ)
    (hbias : ∀ᶠ n in atTop,
      (length n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2)
    (τ : ℕ → (ℕ → ℝ) → WithTop ℕ)
    (hτ : ∀ n, IsStoppingTime (sequencePrefixFiltration (E := ℝ)) (τ n)) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
          (blockPrefixExceedanceAfter (τ n) (length n)
            (thresholdMultiplier * normalization n)) ≤
        ENNReal.ofReal
          (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
            4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2)) := by
  filter_upwards [eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ hα₂ htail hradius hthreshold hδ length hlength hlengthRatio hbias]
      with n hn
  exact (measure_blockPrefixExceedanceAfter_le ν (τ n) (hτ n)
      (length n) (thresholdMultiplier * normalization n)).trans hn

/-- Under the same stable norming and centering hypotheses as the one-block
estimate, two adjacent block excursions have the square of its probability
bound. Independence is applied to the actual disjoint increment blocks. -/
theorem eventually_measure_adjacentBlockPrefixExceedance_le_of_stableNorming
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hδ : 0 ≤ δ) (length : ℕ → ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ)
    (hbias : ∀ᶠ n in atTop,
      (length n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
        (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n) ∩
          blockPrefixExceedance (length n) (length n)
            (thresholdMultiplier * normalization n)) ≤
        (ENNReal.ofReal
          (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
            4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2))) ^ 2 := by
  let oneBlockBound : ENNReal := ENNReal.ofReal
    (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
      4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2))
  have honeBlock := eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ hα₂ htail hradius hthreshold hδ length hlength hlengthRatio hbias
  filter_upwards [honeBlock] with n honeBlockN
  have honeBlockN' : (iidSequenceLaw ν)
      (blockPrefixExceedance 0 (length n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    simpa [oneBlockBound] using honeBlockN
  simpa [oneBlockBound, Nat.zero_add] using
    (ProbabilityTheory.RandomWalk.measure_inter_adjacentBlockPrefixExceedance_le_sq_of_bound
      ν 0 (length n) (thresholdMultiplier * normalization n) oneBlockBound honeBlockN')

/-- Adjacent stable-walk excursion events with different block lengths have
the product of their local probability bounds. The first block may start at
any deterministic position in the IID increment sequence. -/
theorem eventually_measure_adjacentVariableBlockPrefixExceedance_le_of_stableNorming
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hδ : 0 ≤ δ) (start leftLength rightLength : ℕ → ℕ)
    (hleftLength : ∀ᶠ n in atTop, 0 < leftLength n)
    (hrightLength : ∀ᶠ n in atTop, 0 < rightLength n)
    (hleftRatio : ∀ᶠ n in atTop, (leftLength n : ℝ) / n ≤ δ)
    (hrightRatio : ∀ᶠ n in atTop, (rightLength n : ℝ) / n ≤ δ)
    (hleftBias : ∀ᶠ n in atTop,
      (leftLength n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2)
    (hrightBias : ∀ᶠ n in atTop,
      (rightLength n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
        (blockPrefixExceedance (start n) (leftLength n)
            (thresholdMultiplier * normalization n) ∩
          blockPrefixExceedance (start n + leftLength n) (rightLength n)
            (thresholdMultiplier * normalization n)) ≤
        (ENNReal.ofReal
          (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
            4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2))) ^ 2 := by
  let oneBlockBound : ENNReal := ENNReal.ofReal
    (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
      4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2))
  have hleft := eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ hα₂ htail hradius hthreshold hδ leftLength
      hleftLength hleftRatio hleftBias
  have hright := eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ hα₂ htail hradius hthreshold hδ rightLength
      hrightLength hrightRatio hrightBias
  filter_upwards [hleft, hright] with n hleftN hrightN
  have hleftZero : (iidSequenceLaw ν)
      (blockPrefixExceedance 0 (leftLength n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    simpa [oneBlockBound] using hleftN
  have hrightZero : (iidSequenceLaw ν)
      (blockPrefixExceedance 0 (rightLength n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    simpa [oneBlockBound] using hrightN
  have hleftStart : (iidSequenceLaw ν)
      (blockPrefixExceedance (start n) (leftLength n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    calc
      _ = (iidSequenceLaw ν)
          (blockPrefixExceedance (start n + 0) (leftLength n)
            (thresholdMultiplier * normalization n)) := by simp
      _ = (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (leftLength n)
            (thresholdMultiplier * normalization n)) :=
          ProbabilityTheory.RandomWalk.measure_blockPrefixExceedance_translate_eq
            ν (start n) 0 (leftLength n)
              (thresholdMultiplier * normalization n)
      _ ≤ oneBlockBound := hleftZero
  have hrightStart : (iidSequenceLaw ν)
      (blockPrefixExceedance (start n + leftLength n) (rightLength n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    calc
      _ = (iidSequenceLaw ν)
          (blockPrefixExceedance
            (start n + leftLength n + 0) (rightLength n)
            (thresholdMultiplier * normalization n)) := by simp
      _ = (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (rightLength n)
            (thresholdMultiplier * normalization n)) :=
          ProbabilityTheory.RandomWalk.measure_blockPrefixExceedance_translate_eq
            ν (start n + leftLength n) 0 (rightLength n)
              (thresholdMultiplier * normalization n)
      _ ≤ oneBlockBound := hrightZero
  simpa [oneBlockBound, pow_two] using
    (ProbabilityTheory.RandomWalk.measure_inter_adjacentBlockPrefixExceedance_le_mul_of_bounds_of_lengths
      ν (start n) (leftLength n) (rightLength n)
        (thresholdMultiplier * normalization n) (thresholdMultiplier * normalization n)
        oneBlockBound oneBlockBound hleftStart hrightStart)

/-- The local stable block estimate controls the union of all adjacent bad
pairs in any fixed finite block grid by the number of pairs times the square
of the one-block bound. The block starts are translated along the same IID
increment sequence. -/
theorem eventually_measure_iUnion_adjacentBlockPrefixExceedance_le_of_stableNorming
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hδ : 0 ≤ δ) (length : ℕ → ℕ) (count : ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ)
    (hbias : ∀ᶠ n in atTop,
      (length n : ℝ) *
        |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
          normalization n ≤ thresholdMultiplier / 2) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
        (⋃ j : Fin count,
          blockPrefixExceedance (j.val * length n) (length n)
              (thresholdMultiplier * normalization n) ∩
            blockPrefixExceedance (j.val * length n + length n) (length n)
              (thresholdMultiplier * normalization n)) ≤
        (count : ENNReal) *
          (ENNReal.ofReal
            (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
              4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2))) ^ 2 := by
  let oneBlockBound : ENNReal := ENNReal.ofReal
    (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
      4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2))
  have honeBlock := eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ hα₂ htail hradius hthreshold hδ length hlength hlengthRatio hbias
  filter_upwards [honeBlock] with n honeBlockN
  have honeBlockN' : (iidSequenceLaw ν)
      (blockPrefixExceedance 0 (length n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    simpa [oneBlockBound] using honeBlockN
  have hcommonBound (j : Fin count) : (iidSequenceLaw ν)
      (blockPrefixExceedance (j.val * length n) (length n)
        (thresholdMultiplier * normalization n)) ≤ oneBlockBound := by
    calc
      _ = (iidSequenceLaw ν)
          (blockPrefixExceedance (j.val * length n + 0) (length n)
            (thresholdMultiplier * normalization n)) := by simp
      _ = (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n)) :=
          ProbabilityTheory.RandomWalk.measure_blockPrefixExceedance_translate_eq
            ν (j.val * length n) 0 (length n)
              (thresholdMultiplier * normalization n)
      _ ≤ oneBlockBound := honeBlockN'
  simpa [oneBlockBound] using
    (ProbabilityTheory.RandomWalk.measure_iUnion_adjacentBlockPrefixExceedance_le_of_commonBound
      ν (fun j => j.val * length n) (length n)
      (thresholdMultiplier * normalization n) oneBlockBound hcommonBound)

/-- For `0 < α < 1`, the uncentered stable-domain convention supplies the
truncation-bias margin automatically once the block fraction is sufficiently
small. The resulting local block estimate has no extra centering premise. -/
theorem eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_lt_one
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (δpos : 0 < δ)
    (hsmall : δ * truncationBiasConstant α radiusMultiplier <
      thresholdMultiplier / 2)
    (length : ℕ → ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n)) ≤
        ENNReal.ofReal
          (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
            4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2)) := by
  have hbias := eventually_truncatedIncrementBias_le_of_stableNorming_of_index_lt_one
    hnorm hα₀ hα₁ htail hradius δpos hsmall hlengthRatio
  exact eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ (by linarith [hα₁] : α < 2) htail hradius hthreshold
    δpos.le length hlength hlengthRatio hbias

/-- At stable index one, Mogulskii's source sine-centering condition gives
the truncation-bias margin needed by the local block estimate. -/
theorem eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_one
    {radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming 1 ν normalization)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-1))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (hcenter : IsMogulskiiIndexOneCentered ν normalization)
    (δpos : 0 < δ)
    (hsmall : δ * indexOneTruncationBiasConstant radiusMultiplier <
      thresholdMultiplier / 2)
    (length : ℕ → ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n)) ≤
        ENNReal.ofReal
          (δ * (radiusMultiplier⁻¹ + 1 +
            4 * (radiusMultiplier + 1) / thresholdMultiplier ^ 2)) := by
  have hbias := eventually_truncatedIncrementBias_le_of_stableNorming_of_index_one
    hnorm htail hradius hcenter δpos hsmall hlengthRatio
  convert (eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm (by norm_num) (by norm_num) htail hradius hthreshold δpos.le
    length hlength hlengthRatio hbias) using 1
  norm_num [Real.rpow_neg (le_of_lt hradius), Real.rpow_one]

/-- For `1 < α < 2`, a centered law with finite first absolute moment
supplies the truncation-bias margin from the discarded-tail Karamata
asymptotic. The local block estimate then follows without a separate bias
premise. -/
theorem eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_gt_one
    {α radiusMultiplier thresholdMultiplier δ : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₁ : 1 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hradius : 0 < radiusMultiplier) (hthreshold : 0 < thresholdMultiplier)
    (δpos : 0 < δ)
    (hsmall : δ * discardedTailBiasConstant α radiusMultiplier <
      thresholdMultiplier / 2)
    (hint : Integrable (fun x : ℝ => x) ν)
    (hcentered : (∫ x : ℝ, x ∂ν) = 0)
    (length : ℕ → ℕ)
    (hlength : ∀ᶠ n in atTop, 0 < length n)
    (hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ) :
    ∀ᶠ n in atTop,
      (iidSequenceLaw ν)
          (blockPrefixExceedance 0 (length n)
            (thresholdMultiplier * normalization n)) ≤
        ENNReal.ofReal
          (δ * (((2 - α) / α) * radiusMultiplier ^ (-α) + 1 +
            4 * (radiusMultiplier ^ (2 - α) + 1) / thresholdMultiplier ^ 2)) := by
  have hbias := eventually_truncatedIncrementBias_le_of_stableNorming_of_index_gt_one
    hnorm hα₀ hα₁ hα₂ htail hradius hint hcentered δpos hsmall hlengthRatio
  exact eventually_measure_blockPrefixExceedance_le_of_stableNorming_unitMargins
    hnorm hα₀ hα₂ htail hradius hthreshold δpos.le length hlength hlengthRatio hbias

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

end
