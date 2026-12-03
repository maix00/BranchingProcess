/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.BlockRates
import BranchProc.Probability.Process.Levy.PathLaw.Range
import BranchProc.Probability.Process.IndepIncrements.Corridor.EndpointBlocks
import BranchProc.Analysis.Asymptotics.Scale.Block.Count
import Mathlib.Data.Fintype.Lattice
import BranchProc.Analysis.Asymptotics.Sequence.LogSum

namespace BranchProc

/-!
# Full-horizon logarithmic bounds on the same slow blocks

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_inverseTime_horizon_log_bounds`:
  the jointly selected range/window rates give convergent lower and upper
  bounding sequences with limit `ℓ*C` at real horizons `Tₙ/n→ℓ`. The lower
  probability is for the corridor enlarged by `1+4ε`; the same upper sequence
  bounds every translated corridor of width `2xₙ` and the range event of that
  width at a positive total horizon, after positivity is known.

Mogul'skii (1974), “Small deviations in the sample function space”, Theorem 4,
§5, immediately after (44), invoking Lemma 3 (31)--(34), pp. 761--763,
DOI:10.1137/1119081. The real quotient floor counts complete blocks, and the
lower cover includes the last partial block.
The seven-window minimum is controlled by finite intersection and an attained
minimum, before logarithmic multiplication. No boundary-nullity premise.
-/

open _root_.Filter _root_.MeasureTheory Skorokhod
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma exists_inverseTime_horizon_log_bounds
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hEscape : HasStableCenteredCorridorEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)

    (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    {horizon : ℕ → ℝ≥0} {ell : ℝ}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell))
    {ε : ℝ} (hε : 0 < ε) (hεsmall : ε < 1 / 4) :
    ∃ lower upper : ℕ → ℝ, Tendsto lower atTop (nhds (ell * C)) ∧ Tendsto upper atTop (nhds (ell * C)) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < P (fullSegmentCorridorEvent X 0 (horizon n)
          (-(scale n * (1 + 4 * ε))) (scale n * (1 + 4 * ε))) ∧
        lower n ≤ stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
          Real.log (P (fullSegmentCorridorEvent X 0 (horizon n)
            (-(scale n * (1 + 4 * ε))) (scale n * (1 + 4 * ε)))).toReal ∧
        (∀ lo hi : ℝ, hi - lo = 2 * scale n →
          0 < P (fullSegmentCorridorEvent X 0 (horizon n) lo hi) →
          stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
            Real.log (P (fullSegmentCorridorEvent X 0 (horizon n) lo hi)).toReal ≤ upper n) ∧
        (0 < horizon n →
          0 < P (rationalHorizonTubeEvent X (horizon n) (2 * scale n)) →
          stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
            Real.log (P (rationalHorizonTubeEvent X (horizon n) (2 * scale n))).toReal ≤
              upper n) := by
  have hwindowBounds (i : Fin 7) :
      -1 < (Corridor.EndpointBlocks.shift i - 1) * ε ∧
        (Corridor.EndpointBlocks.shift i - 1) * ε <
          (Corridor.EndpointBlocks.shift i + 1) * ε ∧
        (Corridor.EndpointBlocks.shift i + 1) * ε ≤ 1 := by
    have hi := i.isLt
    have hin : (i.val : ℝ) ≤ 6 := by exact_mod_cast (show i.val ≤ 6 by omega)
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    dsimp [Corridor.EndpointBlocks.shift]
    constructor
    · nlinarith
    constructor <;> nlinarith
  obtain ⟨k, hkpos, _, _, htimeSmall, htimePos, hrangePos, hrangeRate, hendPos, hendRate⟩ :=
    h.exists_slow_inverseTime_block_rates ν μ hν hY hDOA hcenter hinverse hscale hsmall
      hcdf hEscape hRange (fun _ : Fin 7 => 0)
      (fun i => (Corridor.EndpointBlocks.shift i - 1) * ε)
      (fun i => (Corridor.EndpointBlocks.shift i + 1) * ε)
      (fun _ => by norm_num) (fun i => (hwindowBounds i).1)
      (fun i => (hwindowBounds i).2.1) (fun i => (hwindowBounds i).2.2)
  simp only [zero_sub, zero_add, neg_one_mul, one_mul] at hrangePos hrangeRate hendPos hendRate
  let κ := stableScaleTime α (ν : Measure ℝ)
  let time (n : ℕ) := k n * Asymptotics.floorBlockLength (fun n => κ (scale n)) n
  let p (i : Fin 7) (n : ℕ) := P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
    (-scale n) (scale n) ((Corridor.EndpointBlocks.shift i - 1) * ε * scale n)
      ((Corridor.EndpointBlocks.shift i + 1) * ε * scale n))
  let q (n : ℕ) := ⨅ i : Fin 7, p i n
  let R (n : ℕ) := P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n))
  let count (n : ℕ) := ⌊(horizon n : ℝ) / (time n : ℝ)⌋₊
  let lower (n : ℕ) :=
    ((time n : ℝ) / (n : ℝ) * ((count n + 1 : ℕ) : ℝ)) *
      (κ (scale n) / (time n : ℝ) * Real.log (q n).toReal)
  let upper (n : ℕ) :=
    ((time n : ℝ) / (n : ℝ) * ((count n : ℕ) : ℝ)) *
      (κ (scale n) / (time n : ℝ) * Real.log (R n).toReal)
  have hcount := Asymptotics.tendsto_floorBlockCount_mul_length_div_nat
    (horizon := horizon) (length := fun n => (time n : ℝ≥0)) hH htimeSmall
    (htimePos.mono fun _ hn => by exact_mod_cast hn)
  have hcount' : Tendsto (fun n => (time n : ℝ) / (n : ℝ) * (count n : ℝ))
      atTop (nhds ell) := by
    convert hcount using 1
    funext n
    dsimp only [count]
    simp only [NNReal.coe_natCast]
    ring
  have hcover : Tendsto (fun n => (time n : ℝ) / (n : ℝ) * ((count n + 1 : ℕ) : ℝ))
      atTop (nhds ell) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_zero] using hcount'.add htimeSmall
  have hminimum := Asymptotics.tendsto_mul_log_iInf hendRate
  refine ⟨lower, upper, ?_, ?_, ?_⟩
  · exact hcover.mul hminimum
  · exact hcount'.mul hrangeRate
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow).comp hscale
  filter_upwards [htimePos, hrangePos, eventually_all.2 hendPos,
    hscale.eventually_gt_atTop 0, hκtop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with n hm hR he hx hκ hn
  change 0 < κ (scale n) at hκ
  have hm' : (time n : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Fin 7 => p i n)
  have hqeq : q n = p i n := le_antisymm (iInf_le _ i) (le_iInf hi)
  have hq : 0 < q n := by rw [hqeq]; exact he i
  have hqTop : q n ≠ ⊤ := by rw [hqeq]; exact measure_ne_top _ _
  have hpow : (q n) ^ (count n + 1) ≤
      P (fullSegmentCorridorEvent X 0 (horizon n)
        (-(scale n * (1 + 4 * ε))) (scale n * (1 + 4 * ε))) := by
    have hc : (horizon n) ≤ ((count n + 1 : ℕ) : ℝ≥0) * (time n : ℝ≥0) := by
      apply NNReal.coe_le_coe.mp
      have hmR : 0 < (time n : ℝ) := by exact_mod_cast hm
      have hf := (div_lt_iff₀ hmR).1
        (Nat.lt_floor_add_one ((horizon n : ℝ) / (time n : ℝ)))
      simpa only [count, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast, Nat.cast_add,
        Nat.cast_one] using hf.le
    have hb := BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover (h := h.indepIncrements)
      h.stationaryIncrements (fun t => h.aemeasurable_eval t) h.ae_cadlag
      (horizon n) (time n : ℝ≥0) (count n + 1) (Nat.succ_pos _) hc (scale n) ε hx hε
    apply le_trans (pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ q n) ?_ _) hb
    apply iInf_mono
    intro j
    apply measure_mono
    intro ω hω
    exact ⟨hω.1, hω.2.1, hω.2.2.le⟩
  have hwide : 0 < P (fullSegmentCorridorEvent X 0 (horizon n)
      (-(scale n * (1 + 4 * ε))) (scale n * (1 + 4 * ε))) :=
    (ENNReal.pow_pos hq _).trans_le hpow
  have hfits : ((count n : ℕ) : ℝ≥0) * (time n : ℝ≥0) ≤ (horizon n) := by
    apply NNReal.coe_le_coe.mp
    have hmR : 0 < (time n : ℝ) := by exact_mod_cast hm
    exact (le_div_iff₀ hmR).1 (Nat.floor_le (div_nonneg (horizon n).property hmR.le))
  have hlogUpper (E : Set Ω) (hp : 0 < P E) (hb : P E ≤ R n ^ count n) :
      κ (scale n) / (n : ℝ) * Real.log (P E).toReal ≤ upper n := by
    have hlog := Real.log_le_log (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) hb)
    rw [ENNReal.toReal_pow, Real.log_pow] at hlog
    have hle := mul_le_mul_of_nonneg_left hlog (div_nonneg hκ.le (Nat.cast_nonneg n))
    convert hle using 1
    dsimp only [upper, R, Function.comp_def]
    field_simp [hm', hn']

  refine ⟨hwide, ?_, ?_, ?_⟩
  · have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hpow
    have hlog := Real.log_le_log
      (ENNReal.toReal_pos (ENNReal.pow_pos hq _).ne' (ENNReal.pow_ne_top hqTop)) hreal
    rw [ENNReal.toReal_pow, Real.log_pow] at hlog
    have hle := mul_le_mul_of_nonneg_left hlog (div_nonneg hκ.le (Nat.cast_nonneg n))
    convert hle using 1
    dsimp only [lower, Function.comp_def]
    field_simp [hm', hn']
  · intro lo hi hwidth hp
    apply hlogUpper _ hp
    have hb := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_rangeBlocks (h := h.indepIncrements) h.stationaryIncrements
      (horizon n) (time n : ℝ≥0) (count n) hfits lo hi
    simpa only [hwidth, R] using hb
  · intro hT hp
    exact hlogUpper _ hp (h.measure_range_le_pow_rangeBlocks
      (horizon n) (time n : ℝ≥0) hT (count n) hfits (2 * scale n))

end ProbabilityTheory.IsLevyProcess
