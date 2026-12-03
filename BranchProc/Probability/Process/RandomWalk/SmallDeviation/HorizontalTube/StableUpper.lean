/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Window.Basic
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.BlockLimit
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Corridor
import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Analysis.Asymptotics.Scale.Block.Count
import Mathlib.Topology.Order.LeftRight

namespace BranchProc

/-!
# Sharp stable horizontal upper rate at the original clock

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.eventually_closedIntervalProbability_le_exp_of_stableDomain`:
  uncentered scalar attraction, α<2 and explicit index-one centering,
  a reference escape rate C and its actual source clock d>0 give, for
  every D>dC/((upper−lower)/2)^α, eventually uniformly over initial x,
  `P(lower aₙ≤x+Sⱼ≤upper aₙ, 0≤j≤Hₙ)≤exp(D Hₙ/κν(aₙ))`.
  Only aₙ→∞, Hₙ>0 and κν(aₙ)/Hₙ→0 are needed for the horizon/space scales.

The path limit is derived from scalar attraction and identified with the
reference by uniqueness, not assumed. Existing Mogul'skii complete-block
bounds and the closed-set path comparison are reused. A fixed widened
range and fixed block amplitude are chosen before n→∞; no boundary-zero
assumption or varying diagonal is introduced. This is the horizontal upper
argument behind Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Theorem 2.3, Corollary 2.5 and the upper direction of
Lemma 2.6, pp. 5–7. The source normalization caveat is not suppressed: d is
lim κν(Bₙ)/n for the actual increment-based truncated-moment clock.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- The source-clock horizontal upper rate, uniform over all initial states.
The reference law and clock identify its constant; functional convergence
and block ratios are derived from the original scalar attraction. Follows
the Mogul'skii upper argument cited in Mallein v2, Corollary 2.5 and Lemma 2.6. -/
theorem eventually_closedIntervalProbability_le_exp_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered ν B)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C)
    (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    {lower upper D : ℝ} (hwidth : lower < upper)
    (hD : d * (C / (((upper - lower) / 2) ^ α)) < D)
    (scale : ℕ → ℝ) (horizon : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop) (hH : ∀ᶠ n in atTop, 0 < horizon n)
    (hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / (horizon n : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment |
        InClosedInterval (lower * scale n) (upper * scale n) (horizon n) initial increment} ≤
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / stableScaleTime α ν (scale n))) := by
  have hStable := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable
  let w := upper - lower
  have hw : 0 < w := sub_pos.mpr hwidth
  have hR : 0 < w / 2 := by positivity
  have hbase : C / ((w / 2) ^ α) < min (D / d) 0 := by
    refine lt_min ?_ ?_
    · apply (lt_div_iff₀ hd).2
      simpa [w, mul_comm] using hD
    · exact div_neg_of_neg_of_pos hEscape.negative (Real.rpow_pos_of_pos hR α)
  have hc : ContinuousAt (fun m : ℝ => C / (((w + 2 * m) / 2) ^ α)) 0 := by
    have harg : (w + 2 * (0 : ℝ)) / 2 ≠ 0 := by simpa using hR.ne'
    have hpow : ((w + 2 * (0 : ℝ)) / 2) ^ α ≠ 0 := by
      simpa using (Real.rpow_pos_of_pos hR α).ne'
    fun_prop (disch := first | assumption | exact Or.inr hStable.alpha_pos.le)
  have hnear : ∀ᶠ m : ℝ in 𝓝 0,
      C / (((w + 2 * m) / 2) ^ α) < min (D / d) 0 :=
    hc.tendsto.eventually (Iio_mem_nhds (by simpa only [mul_zero, add_zero] using hbase))
  obtain ⟨m, hm, hmargin⟩ := hnear.exists_gt
  let R := (w + 2 * m) / 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  obtain ⟨v, hCv, hv⟩ := exists_between hmargin
  have hvD : v * d < D := (lt_div_iff₀ hd).1 (lt_of_lt_of_le hv (min_le_left _ _))
  have hvneg : v < 0 := lt_of_lt_of_le hv (min_le_right _ _)
  let ε := (v - C / (R ^ α)) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hCv) (by norm_num)
  have hvEq : C / R ^ α + 2 * ε = v := by dsimp [ε]; ring
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1
    (hEscape.eventually_tube_lt_of_exp_rate hRpos hε (by rw [hvEq]; exact hvneg))
  let r := max r₀ 1 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right r₀ 1]
  have hlarge : r₀ ≤ r := by dsimp [r]; linarith [le_max_left r₀ 1]
  have hstableBound := (hr₀ r hlarge).1
  rw [hvEq] at hstableBound
  let A := r ^ α / d
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos hr α) hd
  have hdA : d * A = r ^ α := by dsimp [A]; field_simp
  have hamp : (d * A) ^ (1 / α) = r := by
    rw [hdA, ← Real.rpow_mul hr.le, mul_one_div_cancel hStable.alpha_pos.ne', Real.rpow_one]
  let κ := fun n => stableScaleTime α ν (scale n)
  let block := fun n => ⌊A * κ n⌋₊
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation hStable hStable.alpha_pos hα₂
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation
      hStable.alpha_pos hStable.alpha_le_two hslow).comp hscale
  have hblock : Tendsto block atTop atTop :=
    tendsto_nat_floor_atTop.comp (hκ.const_mul_atTop hA)
  have hratio : Tendsto (fun n => B (block n) / scale n) atTop (𝓝 r) := by
    simpa only [hamp, Asymptotics.floorBlockLength, block, κ] using tendsto_floorBlock_normalization_div_scale_of_timeConstant
      (hDOA.tendsto_scale_atTop hStable) hclock hd hStable.alpha_pos
      hStable.alpha_le_two hslow hscale hA
  obtain ⟨P', hP', hconv⟩ := exists_stableClockProcessLaw_of_stableDomain
    hDOA hStable hα₂ hcenter
  have hPeq : (P' : Measure (CadlagPath unitInterval ℝ)) = P :=
    hP'.unitInterval_measure_eq hEscape.isStableClockProcessLaw
  have hconvP : TendstoInDistribution (normalizedStepCadlagPathIcc B) atTop
      (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
      (fun _ => iidSequenceLaw ν) P := by simpa only [hPeq] using hconv
  have hlimit : TendstoInDistribution (normalizedStepBlockCadlagPathIcc scale block) atTop
      (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
      (fun _ => iidSequenceLaw ν) (P.map (Skorokhod.scalePath r)) := by
    simpa only [Measure.map_id] using
      FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
        (normalization := B) (spatialScale := scale) (blockLength := block)
        hconvP.tendsto hblock (hscale.eventually_gt_atTop 0)
        (hblock.eventually hDOA.eventually_scale_pos) hratio
  have hq : P (stableProcessTube (((w + m) + m) / (2 * r))) <
      ENNReal.ofReal (Real.exp (v * r ^ α)) := by
    have heq : ((w + m) + m) / (2 * r) = R / r := by
      dsimp [R]
      rw [div_div]
      congr 1
      ring
    rw [heq]
    exact hstableBound
  have hbound := eventually_partialSumRangeOscillationLTProbability_le_pow_of_blockPathLimit
    (width := w + m) (horizon := horizon) hEscape.isStableClockProcessLaw (hscale.eventually_gt_atTop 0)
    (hblock.eventually_gt_atTop 0) hlimit hr hm hq
  have hblockRatio : Tendsto (fun n => (block n : ℝ) / κ n) atTop (𝓝 A) := by
    have hfloor := Asymptotics.tendsto_floorBlockLength_div_argument (hκ.const_mul_atTop hA)
    have h := hfloor.mul_const A
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [hκ.eventually_gt_atTop 0] with n hn
    change ((block n : ℝ) / (A * κ n)) * A = (block n : ℝ) / κ n
    field_simp [hA.ne', hn.ne']
  have hcountSucc := Asymptotics.tendsto_succ_quotientBlockCount_mul_scale_div
    (hκ.eventually_ge_atTop 0) (hblock.eventually_gt_atTop 0) hH hblockRatio hA hsmall
  have hcount : Tendsto (fun n => ((horizon n / block n : ℕ) : ℝ) * κ n / (horizon n : ℝ))
      atTop (𝓝 (1 / A)) := by
    have h := hcountSucc.sub hsmall
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [] with n
    push_cast
    ring
  let q := v * r ^ α
  have hqA : q / A = v * d := by dsimp [q, A]; field_simp
  have hnormalized : Tendsto (fun n =>
      (q * ((horizon n / block n : ℕ) : ℝ)) * κ n / (horizon n : ℝ))
      atTop (𝓝 (v * d)) := by
    rw [← hqA]
    simpa only [mul_div_assoc, mul_assoc, div_eq_mul_inv, one_mul] using hcount.const_mul q
  filter_upwards [hbound, hnormalized.eventually (Iio_mem_nhds hvD), hH,
    hκ.eventually_gt_atTop 0, hscale.eventually_gt_atTop 0] with n hn hcost hHn hκn hsn
  intro initial
  have hsubset : {increment | InClosedInterval (lower * scale n) (upper * scale n)
      (horizon n) initial increment} ⊆
      partialSumRangeOscillationLTEvent ((w + m) * scale n) (horizon n) := by
    intro increment h i j
    have hi := h i
    have hj := h j
    simp only [history_eq_fromIncrements, AdditivePath.fromIncrements] at hi hj
    apply abs_lt.mpr
    constructor <;> dsimp only [w] <;>
      nlinarith only [hi.1, hi.2, hj.1, hj.2, mul_pos hm hsn]
  have hcost' : q * ((horizon n / block n : ℕ) : ℝ) ≤ D * (horizon n : ℝ) / κ n := by
    apply (le_div_iff₀ hκn).2
    exact ((div_lt_iff₀ (show (0 : ℝ) < horizon n by exact_mod_cast hHn)).1 hcost).le
  calc
    _ ≤ partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
        ((w + m) * scale n) (horizon n) := measure_mono hsubset
    _ ≤ ENNReal.ofReal (Real.exp q) ^ (horizon n / block n) := hn
    _ = ENNReal.ofReal (Real.exp (q * ((horizon n / block n : ℕ) : ℝ))) := by
      rw [mul_comm q, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg q)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcost')

end ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
end
