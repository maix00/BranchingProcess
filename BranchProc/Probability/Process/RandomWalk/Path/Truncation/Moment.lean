/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Truncation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L2Space
public import BranchProc.Probability.Independence.Moment.Fourth
public import BranchProc.Probability.Process.RandomWalk.Path.Moment.Fourth

namespace BranchProc

/-!
# Moments of truncated increments

Hard truncation turns a finite second moment into a finite fourth moment.  The
centering operation is kept in the probability layer because it depends on
the increment law.

## Public declarations

* `integrable_truncatedIncrement_pow`,
  `integrable_truncatedIncrement`, and
  `integrable_truncatedIncrement_pow_four` establish integrability of every
  finite power of the hard-truncated increment under a finite measure.
* `integral_truncatedIncrement_pow_four_le` gives
  `∫ (truncatedIncrement radius x)⁴ dν ≤ radius² ∫ x² dν` for nonnegative
  radius and an integrable second moment.
* `abs_truncatedIncrementMean_sub_le` bounds the difference of two truncated
  means by the larger radius times the tail above the smaller radius.
* `truncatedIncrementMean ν radius` is the mean of the truncated increment;
  `centeredTruncatedIncrement ν radius x` subtracts this mean.
  `measurable_centeredTruncatedIncrement`,
  `integrable_centeredTruncatedIncrement`, and
  `integral_centeredTruncatedIncrement` give measurability, integrability, and
  mean zero of the centered variable.
* `abs_truncatedIncrementMean_le_abs_radius` and
  `abs_truncatedIncrementMean_le_integral_min_abs` give
  `|truncatedIncrementMean ν radius| ≤ |radius|` and, for `radius ≥ 0`,
  `|truncatedIncrementMean ν radius| ≤ ∫ min |x| radius dν`.
* `integrable_centeredTruncatedIncrement_pow`,
  `integrable_centeredTruncatedIncrement_pow_four`, and
  `memLp_centeredTruncatedIncrement_four` give finite centered moments up to
  fourth order.
* `truncatedIncrementMean_eq_neg_integral_tail` identifies the centered-law
  bias with `-∫ 1_{radius < |x|} x dν`;
  `abs_truncatedIncrementMean_le_integral_tail` and
  `radius_mul_abs_truncatedIncrementMean_le_integral_tail_sq` bound its
  magnitude by `∫ 1_{radius < |x|} |x| dν` and its radius-weighted magnitude
  by `∫ 1_{radius < |x|} x² dν`, respectively.
* `centeredTruncatedIncrement_pow_four_le` and
  `centeredTruncatedIncrement_pow_four_le_mean` give pointwise fourth-moment
  bounds by `8 (radius² * x² + radius⁴)` and
  `8 (radius² * (truncatedIncrement radius x)² +
  truncatedIncrementMean⁴)`;
  `integral_centeredTruncatedIncrement_sq_le_truncated` and
  `integral_centeredTruncatedIncrement_sq_le` give
  `∫ (centeredTruncatedIncrement ν radius x)² dν ≤
  ∫ (truncatedIncrement radius x)² dν` and
  `∫ (centeredTruncatedIncrement ν radius x)² dν ≤ ∫ x² dν`.
* `integral_centeredTruncatedIncrement_pow_four_le` bounds the centered
  fourth moment by
  `8 (radius² * ∫ (truncatedIncrement radius x)² dν +
  truncatedIncrementMean⁴)`;
  `integral_partialSum_pow_four_centeredTruncated_le` gives the corresponding
  bound
  `∫ S_n⁴ d(iid law) ≤ 8n(radius² * ∫ truncated² dν + bias⁴) +
  3n²(∫ truncated² dν)²` for the centered truncated partial sum `S_n`.

Writing \(T_R(x)=x\mathbf1_{\{|x|\le R\}}\) and
\(\mu_R=\int T_R\,d\nu\), the centered variable
\(\widehat T_R=T_R-\mu_R\) has mean zero, and for \(R\ge0\),
\(\int \widehat T_R^4\,d\nu\le
8\bigl(R^2\int T_R^2\,d\nu+\mu_R^4\bigr)\).
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- Every finite power of a hard-truncated increment is integrable under a
finite measure, without a moment assumption on the original increment. -/
theorem integrable_truncatedIncrement_pow (ν : Measure ℝ) [IsFiniteMeasure ν]
    (radius : ℝ) (power : ℕ) :
    Integrable (fun x => truncatedIncrement radius x ^ power) ν := by
  refine Integrable.of_bound
    ((measurable_truncatedIncrement radius).pow_const power).aestronglyMeasurable
    (|radius| ^ power) (ae_of_all ν fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncatedIncrement_le_abs_radius radius x) power

/-- A hard-truncated increment is integrable under a finite measure. -/
theorem integrable_truncatedIncrement (ν : Measure ℝ) [IsFiniteMeasure ν]
    (radius : ℝ) :
    Integrable (truncatedIncrement radius) ν := by
  simpa only [pow_one] using integrable_truncatedIncrement_pow ν radius 1

/-- A finite measure integrates every finite power of a hard-truncated
increment. -/
theorem integrable_truncatedIncrement_pow_four (ν : Measure ℝ)
    [IsFiniteMeasure ν] (radius : ℝ) :
    Integrable (fun x => truncatedIncrement radius x ^ 4) ν :=
    integrable_truncatedIncrement_pow ν radius 4

/-- Integrated fourth-moment estimate for hard truncation under the usual
second-moment assumption on the untruncated law. -/
theorem integral_truncatedIncrement_pow_four_le {ν : Measure ℝ}
    (hsq : Integrable (fun x : ℝ => x ^ 2) ν)
    {radius : ℝ} (hradius : 0 ≤ radius) :
    (∫ x, truncatedIncrement radius x ^ 4 ∂ν) ≤
      radius ^ 2 * ∫ x, x ^ 2 ∂ν := by
  rw [← integral_const_mul]
  have htrunc : Integrable (fun x : ℝ => truncatedIncrement radius x ^ 4) ν :=
    (hsq.const_mul (radius ^ 2)).mono
      ((measurable_truncatedIncrement radius).pow_const 4).aestronglyMeasurable
      (ae_of_all ν fun x => by
        have hleft : 0 ≤ truncatedIncrement radius x ^ 4 := by positivity
        have hright : 0 ≤ radius ^ 2 * x ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        simpa only [Real.norm_eq_abs, abs_of_nonneg hleft,
          abs_of_nonneg hright] using truncatedIncrement_pow_four_le hradius (x := x))
  exact integral_mono
    htrunc
    (hsq.const_mul (radius ^ 2))
    (fun x => truncatedIncrement_pow_four_le hradius)

 /-- Mean of the hard-truncated one-step increment. -/
noncomputable def truncatedIncrementMean (ν : Measure ℝ) (radius : ℝ) : ℝ :=
  ∫ x, truncatedIncrement radius x ∂ν

/-- Changing truncation radii with a nonnegative larger cutoff changes the mean only through
increments beyond the smaller radius. No moment of the original law is needed. -/
theorem abs_truncatedIncrementMean_sub_le
    (ν : Measure ℝ) [IsFiniteMeasure ν] {r s : ℝ} (hmax : 0 ≤ max r s) :
    |truncatedIncrementMean ν r - truncatedIncrementMean ν s| ≤
      max r s * ν.real {x | min r s < |x|} := by
  let tail : Set ℝ := {x | min r s < |x|}
  have htail : MeasurableSet tail := measurableSet_lt measurable_const continuous_abs.measurable
  have hpoint (x : ℝ) : |truncatedIncrement r x - truncatedIncrement s x| ≤
      tail.indicator (fun _ => max r s) x := by
    by_cases hx : x ∈ tail
    · rw [Set.indicator_of_mem hx]
      by_cases hxr : |x| ≤ r <;> by_cases hxs : |x| ≤ s
      · simp [truncatedIncrement_of_abs_le hxr, truncatedIncrement_of_abs_le hxs, hmax]
      · simp only [truncatedIncrement_of_abs_le hxr,
          truncatedIncrement_of_lt_abs (lt_of_not_ge hxs), sub_zero]
        exact hxr.trans (le_max_left _ _)
      · simp only [truncatedIncrement_of_abs_le hxs,
          truncatedIncrement_of_lt_abs (lt_of_not_ge hxr), zero_sub, abs_neg]
        exact hxs.trans (le_max_right _ _)
      · simp [truncatedIncrement_of_lt_abs (lt_of_not_ge hxr),
          truncatedIncrement_of_lt_abs (lt_of_not_ge hxs), hmax]
    · have hsmall : |x| ≤ min r s := le_of_not_gt hx
      simp [Set.indicator_of_notMem hx,
        truncatedIncrement_of_abs_le (hsmall.trans (min_le_left _ _)),
        truncatedIncrement_of_abs_le (hsmall.trans (min_le_right _ _))]
  have hi := (integrable_truncatedIncrement ν r).sub (integrable_truncatedIncrement ν s)
  rw [truncatedIncrementMean, truncatedIncrementMean, ← integral_sub
    (integrable_truncatedIncrement ν r) (integrable_truncatedIncrement ν s)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    (∫ x, |truncatedIncrement r x - truncatedIncrement s x| ∂ν) ≤
        ∫ x, tail.indicator (fun _ => max r s) x ∂ν :=
      integral_mono hi.abs ((integrable_const _).indicator htail) hpoint
    _ = max r s * ν.real tail := by
      rw [integral_indicator htail, setIntegral_const, smul_eq_mul, mul_comm]

/-- Centered hard truncation of an increment. -/
noncomputable def centeredTruncatedIncrement
    (ν : Measure ℝ) (radius x : ℝ) : ℝ :=
  truncatedIncrement radius x - truncatedIncrementMean ν radius

theorem measurable_centeredTruncatedIncrement (ν : Measure ℝ) (radius : ℝ) :
    Measurable (centeredTruncatedIncrement ν radius) :=
  (measurable_truncatedIncrement radius).sub measurable_const

/-- A centered hard truncation is integrable under a finite measure without
assuming integrability of the original increment. -/
theorem integrable_centeredTruncatedIncrement
    (ν : Measure ℝ) [IsFiniteMeasure ν] (radius : ℝ) :
    Integrable (centeredTruncatedIncrement ν radius) ν := by
  exact (integrable_truncatedIncrement ν radius).sub (integrable_const _)

/-- Centering the hard truncation gives mean zero under any probability law.
The truncation is bounded, so no moment assumption is needed. -/
theorem integral_centeredTruncatedIncrement
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (radius : ℝ) :
    ∫ x, centeredTruncatedIncrement ν radius x ∂ν = 0 := by
  change (∫ x, truncatedIncrement radius x -
    truncatedIncrementMean ν radius ∂ν) = 0
  rw [integral_sub (integrable_truncatedIncrement ν radius)
      (integrable_const _), integral_const]
  simp [Measure.real, truncatedIncrementMean]

/-- The mean of a hard truncation is bounded by the magnitude of its cutoff. -/
theorem abs_truncatedIncrementMean_le_abs_radius
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (radius : ℝ) :
    |truncatedIncrementMean ν radius| ≤ |radius| := by
  change ‖∫ x, truncatedIncrement radius x ∂ν‖ ≤ |radius|
  have h := norm_integral_le_of_norm_le_const
    (μ := ν) (f := truncatedIncrement radius) (C := |radius|)
    (ae_of_all ν fun x => by
      simpa only [Real.norm_eq_abs] using
        abs_truncatedIncrement_le_abs_radius radius x)
  simpa [Measure.real, truncatedIncrementMean] using h

/-- The absolute truncated mean is bounded by the expected capped absolute
increment. This estimate does not require any moment of the original law. -/
theorem abs_truncatedIncrementMean_le_integral_min_abs
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {radius : ℝ} (hradius : 0 ≤ radius) :
    |truncatedIncrementMean ν radius| ≤ ∫ x, min |x| radius ∂ν := by
  have htrunc : Integrable (truncatedIncrement radius) ν :=
    integrable_truncatedIncrement ν radius
  have hmin : Integrable (fun x : ℝ => min |x| radius) ν := by
    refine Integrable.of_bound (by fun_prop) radius (ae_of_all ν fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg x) hradius)]
    exact min_le_right _ _
  change ‖∫ x, truncatedIncrement radius x ∂ν‖ ≤ _
  calc
    ‖∫ x, truncatedIncrement radius x ∂ν‖ ≤
        ∫ x, ‖truncatedIncrement radius x‖ ∂ν :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x, min |x| radius ∂ν :=
      integral_mono htrunc.norm hmin fun x => by
        rw [Real.norm_eq_abs]
        by_cases hx : |x| ≤ radius
        · simp [truncatedIncrement_of_abs_le hx, min_eq_left hx]
        · rw [truncatedIncrement_of_lt_abs (lt_of_not_ge hx), abs_zero]
          exact le_min (abs_nonneg x) hradius

/-- The centered hard truncation has every finite power integrable under a
probability law, regardless of the original law's moments. -/
theorem integrable_centeredTruncatedIncrement_pow
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (radius : ℝ) (power : ℕ) :
    Integrable (fun x => centeredTruncatedIncrement ν radius x ^ power) ν := by
  have hbound : ∀ x, ‖centeredTruncatedIncrement ν radius x ^ power‖ ≤
      (2 * |radius|) ^ power := by
    intro x
    have habs : |centeredTruncatedIncrement ν radius x| ≤ 2 * |radius| := by
      calc
        |centeredTruncatedIncrement ν radius x| ≤
            |truncatedIncrement radius x| +
              |truncatedIncrementMean ν radius| := abs_sub _ _
        _ ≤ |radius| + |radius| :=
          add_le_add (abs_truncatedIncrement_le_abs_radius radius x)
            (abs_truncatedIncrementMean_le_abs_radius ν radius)
        _ = 2 * |radius| := by ring
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs power
  exact Integrable.of_bound
    ((measurable_centeredTruncatedIncrement ν radius).pow_const power).aestronglyMeasurable
    ((2 * |radius|) ^ power) (ae_of_all ν hbound)

/-- The centered hard truncation has a finite fourth moment under any
probability law. -/
theorem integrable_centeredTruncatedIncrement_pow_four
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (radius : ℝ) :
    Integrable (fun x => centeredTruncatedIncrement ν radius x ^ 4) ν :=
  integrable_centeredTruncatedIncrement_pow ν radius 4

theorem memLp_centeredTruncatedIncrement_four
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (radius : ℝ) :
    MemLp (centeredTruncatedIncrement ν radius) 4 ν := by
  rw [memLp_four_iff_integrable_pow_four
    (measurable_centeredTruncatedIncrement ν radius).aestronglyMeasurable]
  exact integrable_centeredTruncatedIncrement_pow_four ν radius

/-- For a centered increment law, the mean introduced by hard truncation is
exactly the negative mean of the discarded tail. -/
theorem truncatedIncrementMean_eq_neg_integral_tail
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ => x) ν)
    (hcentered : (∫ x : ℝ, x ∂ν) = 0)
    (radius : ℝ) :
    truncatedIncrementMean ν radius =
      -(∫ x, {y : ℝ | radius < |y|}.indicator (fun y => y) x ∂ν) := by
  let tail : Set ℝ := {y | radius < |y|}
  have htail : MeasurableSet tail :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htailInt : Integrable (tail.indicator fun y : ℝ => y) ν :=
    hint.indicator htail
  have htrunc := integrable_truncatedIncrement ν radius
  have hpointwise : ∀ x : ℝ,
      truncatedIncrement radius x + tail.indicator (fun y : ℝ => y) x = x := by
    intro x
    by_cases hx : |x| ≤ radius
    · rw [truncatedIncrement_of_abs_le hx,
        Set.indicator_of_notMem (show x ∉ tail from not_lt_of_ge hx)]
      simp
    · have hx' : radius < |x| := lt_of_not_ge hx
      rw [truncatedIncrement_of_lt_abs hx',
        Set.indicator_of_mem (show x ∈ tail from hx')]
      simp
  have hsum : truncatedIncrementMean ν radius +
      (∫ x, tail.indicator (fun y : ℝ => y) x ∂ν) = 0 := by
    unfold truncatedIncrementMean
    rw [← integral_add htrunc htailInt]
    simpa only [hpointwise] using hcentered
  change truncatedIncrementMean ν radius =
    -(∫ x, tail.indicator (fun y : ℝ => y) x ∂ν)
  linarith

/-- The absolute truncated mean is controlled by the first absolute moment
of the discarded tail. -/
theorem abs_truncatedIncrementMean_le_integral_tail
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ => x) ν)
    (hcentered : (∫ x : ℝ, x ∂ν) = 0)
    (radius : ℝ) :
    |truncatedIncrementMean ν radius| ≤
      ∫ x, {y : ℝ | radius < |y|}.indicator (fun y => |y|) x ∂ν := by
  rw [truncatedIncrementMean_eq_neg_integral_tail ν hint hcentered radius,
    abs_neg]
  let tail : Set ℝ := {y | radius < |y|}
  have hfun : (fun x => ‖tail.indicator (fun y : ℝ => y) x‖) =
      tail.indicator (fun y => |y|) := by
    funext x
    by_cases hx : x ∈ tail <;> simp [hx, Real.norm_eq_abs]
  change |∫ x, tail.indicator (fun y : ℝ => y) x ∂ν| ≤
    ∫ x, tail.indicator (fun y => |y|) x ∂ν
  rw [← hfun]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm
      (tail.indicator fun y : ℝ => y) (μ := ν))

/-- Multiplying the truncation bias by the cutoff converts its first-moment
tail bound into the discarded second moment. -/
theorem radius_mul_abs_truncatedIncrementMean_le_integral_tail_sq
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsq : Integrable (fun x : ℝ => x ^ 2) ν)
    (hcentered : (∫ x : ℝ, x ∂ν) = 0)
    {radius : ℝ} (hradius : 0 ≤ radius) :
    radius * |truncatedIncrementMean ν radius| ≤
      ∫ x, {y : ℝ | radius < |y|}.indicator (fun y => y ^ 2) x ∂ν := by
  let tail : Set ℝ := {y | radius < |y|}
  have htail : MeasurableSet tail :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hmem : MemLp (fun x : ℝ => x) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hsq
  have hint : Integrable (fun x : ℝ => x) ν :=
    hmem.integrable (by norm_num)
  have hbias := abs_truncatedIncrementMean_le_integral_tail
    ν hint hcentered radius
  calc
    radius * |truncatedIncrementMean ν radius| ≤
        radius * ∫ x, tail.indicator (fun y => |y|) x ∂ν :=
      mul_le_mul_of_nonneg_left hbias hradius
    _ = ∫ x, tail.indicator (fun y => radius * |y|) x ∂ν := by
      rw [← integral_const_mul]
      congr 1
      funext x
      by_cases hx : x ∈ tail <;> simp [hx]
    _ ≤ ∫ x, tail.indicator (fun y => y ^ 2) x ∂ν := by
      refine integral_mono
        ((hint.norm.const_mul radius).indicator htail)
        (hsq.indicator htail) ?_
      intro x
      by_cases hx : x ∈ tail
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hx' : radius ≤ |x| := (show radius < |x| from hx).le
        have hmul := mul_le_mul_of_nonneg_right hx' (abs_nonneg x)
        simpa only [abs_mul_abs_self, pow_two] using hmul
      · simp [Set.indicator_of_notMem hx]

/-- Pointwise fourth-power bound for the centered truncation.  The numerical
constant is inessential; its role is to expose a fourth moment controlled by
the original second moment and the cutoff. -/
theorem centeredTruncatedIncrement_pow_four_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {radius x : ℝ} (hradius : 0 ≤ radius) :
    centeredTruncatedIncrement ν radius x ^ 4 ≤
      8 * (radius ^ 2 * x ^ 2 + radius ^ 4) := by
  let a := truncatedIncrement radius x
  let b := truncatedIncrementMean ν radius
  have hab : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b),
      sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 + b ^ 2)]
  have ha : a ^ 4 ≤ radius ^ 2 * x ^ 2 :=
    truncatedIncrement_pow_four_le hradius
  have hbabs : |b| ≤ radius := by
    simpa [abs_of_nonneg hradius] using
      abs_truncatedIncrementMean_le_abs_radius ν radius
  have hb : b ^ 4 ≤ radius ^ 4 := by
    have hs : b ^ 2 ≤ radius ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hradius]
      exact hbabs
    calc
      b ^ 4 = b ^ 2 * b ^ 2 := by ring
      _ ≤ radius ^ 2 * radius ^ 2 :=
        mul_le_mul hs hs (sq_nonneg b) (sq_nonneg radius)
      _ = radius ^ 4 := by ring
  change (a - b) ^ 4 ≤ _
  exact hab.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num))

/-- Pointwise fourth-power bound which retains the actual truncated mean.
Unlike `centeredTruncatedIncrement_pow_four_le`, this estimate does not replace
that mean by the truncation radius and is therefore suitable when the radius
depends on the number of summands. -/
theorem centeredTruncatedIncrement_pow_four_le_mean
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {radius x : ℝ} (hradius : 0 ≤ radius) :
    centeredTruncatedIncrement ν radius x ^ 4 ≤
      8 * (radius ^ 2 * truncatedIncrement radius x ^ 2 +
        truncatedIncrementMean ν radius ^ 4) := by
  let a := truncatedIncrement radius x
  let b := truncatedIncrementMean ν radius
  have hab : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b),
      sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 + b ^ 2)]
  have haAbs : |a| ≤ radius := by
    simpa [abs_of_nonneg hradius] using abs_truncatedIncrement_le_abs_radius radius x
  have haSq : a ^ 2 ≤ radius ^ 2 := by
    rw [← sq_abs a]
    exact (sq_le_sq₀ (abs_nonneg a) hradius).2 haAbs
  have ha : a ^ 4 ≤ radius ^ 2 * a ^ 2 := by
    calc
      a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ radius ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right haSq (sq_nonneg a)
  change (a - b) ^ 4 ≤ _
  exact hab.trans
    (mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) (by norm_num))

/-- Centering a hard truncation cannot increase its second moment. -/
theorem integral_centeredTruncatedIncrement_sq_le_truncated
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (radius : ℝ) :
    (∫ x, centeredTruncatedIncrement ν radius x ^ 2 ∂ν) ≤
      ∫ x, truncatedIncrement radius x ^ 2 ∂ν := by
  have htrunc : MemLp (truncatedIncrement radius) 2 ν :=
    (memLp_two_iff_integrable_sq
      (measurable_truncatedIncrement radius).aestronglyMeasurable).2
        (integrable_truncatedIncrement_pow ν radius 2)
  have hvariance : variance (truncatedIncrement radius) ν =
      ∫ x, centeredTruncatedIncrement ν radius x ^ 2 ∂ν := by
    rw [variance_eq_integral
      (measurable_truncatedIncrement radius).aemeasurable]
    rfl
  rw [← hvariance, variance_eq_sub htrunc]
  calc
    (∫ x, truncatedIncrement radius x ^ 2 ∂ν) -
        (∫ x, truncatedIncrement radius x ∂ν) ^ 2 ≤
        ∫ x, truncatedIncrement radius x ^ 2 ∂ν :=
      sub_le_self _ (sq_nonneg _)
    _ = ∫ x, truncatedIncrement radius x ^ 2 ∂ν := by ring

/-- Under a finite second moment of the original increment, centering a hard
truncation cannot increase its second moment beyond the original one. -/
theorem integral_centeredTruncatedIncrement_sq_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsq : Integrable (fun x : ℝ => x ^ 2) ν)
    (radius : ℝ) :
    (∫ x, centeredTruncatedIncrement ν radius x ^ 2 ∂ν) ≤
      ∫ x, x ^ 2 ∂ν := by
  have htruncSq := integrable_truncatedIncrement_pow ν radius 2
  calc
    (∫ x, centeredTruncatedIncrement ν radius x ^ 2 ∂ν) ≤
        ∫ x, truncatedIncrement radius x ^ 2 ∂ν :=
      integral_centeredTruncatedIncrement_sq_le_truncated ν radius
    _ ≤ ∫ x, x ^ 2 ∂ν := by
      exact integral_mono htruncSq hsq fun x => by
        rw [← sq_abs (truncatedIncrement radius x), ← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncatedIncrement_le_abs radius x) 2

/-- Quantitative fourth-moment estimate for the centered truncation. -/
theorem integral_centeredTruncatedIncrement_pow_four_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {radius : ℝ} (hradius : 0 ≤ radius) :
    (∫ x, centeredTruncatedIncrement ν radius x ^ 4 ∂ν) ≤
      8 * (radius ^ 2 * ∫ x, truncatedIncrement radius x ^ 2 ∂ν +
        truncatedIncrementMean ν radius ^ 4) := by
  have htruncSq := integrable_truncatedIncrement_pow ν radius 2
  have hmajorant : Integrable
      (fun x : ℝ => 8 * (radius ^ 2 * truncatedIncrement radius x ^ 2 +
        truncatedIncrementMean ν radius ^ 4)) ν :=
    ((htruncSq.const_mul (radius ^ 2)).add (integrable_const _)).const_mul 8
  calc
    (∫ x, centeredTruncatedIncrement ν radius x ^ 4 ∂ν) ≤
        ∫ x, 8 * (radius ^ 2 * truncatedIncrement radius x ^ 2 +
          truncatedIncrementMean ν radius ^ 4) ∂ν :=
      integral_mono
        (integrable_centeredTruncatedIncrement_pow_four ν radius)
        hmajorant
        (fun x => centeredTruncatedIncrement_pow_four_le_mean ν hradius)
    _ = 8 * (radius ^ 2 * ∫ x, truncatedIncrement radius x ^ 2 ∂ν +
        truncatedIncrementMean ν radius ^ 4) := by
      rw [integral_const_mul, integral_add, integral_const_mul, integral_const]
      · simp [Measure.real]
      · exact htruncSq.const_mul (radius ^ 2)
      · exact integrable_const _

/-- Fourth moment of a partial sum whose IID increments are the centered hard
truncations of a finite-second-moment law.  The bound is stated entirely in
terms of the original law, the cutoff, and the actual truncation bias. -/
theorem integral_partialSum_pow_four_centeredTruncated_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {radius : ℝ} (hradius : 0 ≤ radius) (n : ℕ) :
    (∫ path : ℕ → ℝ, AdditivePath.displacement n path ^ 4 ∂
        iidSequenceLaw (ν.map (centeredTruncatedIncrement ν radius))) ≤
      (n : ℝ) *
          (8 * (radius ^ 2 * ∫ x, truncatedIncrement radius x ^ 2 ∂ν +
            truncatedIncrementMean ν radius ^ 4)) +
        3 * (n : ℝ) ^ 2 * (∫ x, truncatedIncrement radius x ^ 2 ∂ν) ^ 2 := by
  let f := centeredTruncatedIncrement ν radius
  have hf : Measurable f := measurable_centeredTruncatedIncrement ν radius
  have hmem4Source : MemLp f 4 ν :=
    memLp_centeredTruncatedIncrement_four ν radius
  have hmem4Map : MemLp id 4 (ν.map f) := by
    rw [memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable
      hf.aemeasurable]
    simpa [Function.comp_def, id] using hmem4Source
  have hcenteredMap : ∫ x, x ∂ν.map f = 0 := by
    calc
      (∫ x, x ∂ν.map f) = ∫ x, f x ∂ν := by
        simpa using integral_map (μ := ν) (φ := f)
          hf.aemeasurable measurable_id.aestronglyMeasurable
      _ = 0 := integral_centeredTruncatedIncrement ν radius
  have hbase := integral_partialSum_pow_four_iidSequenceLaw_le
    (ν.map f) hmem4Map hcenteredMap n
  have hfour : (∫ x, x ^ 4 ∂ν.map f) = ∫ x, f x ^ 4 ∂ν := by
    simpa using integral_map (μ := ν) (φ := f)
      hf.aemeasurable (measurable_id.pow_const 4).aestronglyMeasurable
  have htwo : (∫ x, x ^ 2 ∂ν.map f) = ∫ x, f x ^ 2 ∂ν := by
    simpa using integral_map (μ := ν) (φ := f)
      hf.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
  rw [hfour, htwo] at hbase
  refine hbase.trans ?_
  have hfourLe := integral_centeredTruncatedIncrement_pow_four_le ν hradius
  have htwoLe := integral_centeredTruncatedIncrement_sq_le_truncated ν radius
  have hn : 0 ≤ (n : ℝ) := by positivity
  have htwoNonneg : 0 ≤ ∫ x, f x ^ 2 ∂ν :=
    integral_nonneg fun x => sq_nonneg _
  have horiginalNonneg : 0 ≤ ∫ x, truncatedIncrement radius x ^ 2 ∂ν :=
    integral_nonneg fun x => sq_nonneg _
  have htwoSq : (∫ x, f x ^ 2 ∂ν) ^ 2 ≤
      (∫ x, truncatedIncrement radius x ^ 2 ∂ν) ^ 2 := by
    exact pow_le_pow_left₀ htwoNonneg htwoLe 2
  nlinarith

end ProbabilityTheory.RandomWalk
