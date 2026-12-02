/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.DomainOfAttraction.Corridor.InverseTime
public import Probability.Process.Levy.Regularity
public import Probability.Process.IndepIncrements.Corridor.Blocks
public import Probability.Process.IndepIncrements.Corridor.EndpointBlocks
public import Analysis.Asymptotics.Scale.Block.Count
public import Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
public import Probability.Process.Stable.PathLaw.UnitInterval
import all Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.Diagonal
import all Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.Horizon

/-!
# Corridor escape rates from scalar stable attraction

## Public declarations

- `ProbabilityTheory.IsLevyProcess.exists_slow_inverseTime_corridor_logRate`:
  scalar stable attraction, its source inverse normalization, index-one sine
  centering, `xₙ→∞`, `xₙ/Bₙ→0`, and `0<Fα(0)<1` give a reference escape
  constant `C<0` and a positive monotone integer multiplier `kₙ→∞`.
  Write `aₙ=kₙ^(1/α)` and `mₙ=kₙ⌊κ(xₙ)⌋=aₙ^α⌊κ(xₙ)⌋`. Then
  `aₙxₙ/Bₙ→0`, `⌊κ(aₙxₙ)⌋/(aₙ^ακ(xₙ))→1`, and the times
  satisfy `mₙ/n→0` and eventually `mₙ≤n`; the source probabilities
  are eventually positive, their log ratio to the stable corridor at radius
  `1/aₙ` tends to one, and both
  `aₙ⁻ᵅ log P(corridor to mₙ)→C` and
  `κ(xₙ)/mₙ * log P(corridor to mₙ)→C`. The same selected blocks give
  complete-horizon upper and lower probability bounds, with respectively
  `⌊n/mₙ⌋` range blocks and `⌊n/mₙ⌋+1` endpoint-return blocks. Both
  covered-time coefficients tend to one; the lower corridor is widened by
  `1+4ε`. These bounds do not identify the extra range/endpoint log rates.

- `ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction`:
  for the original a.e. right-continuous zero-start stationary independent-
  increment process, under the same scalar attraction, inverse-normalization,
  index-one centering and small-scale assumptions, the actual full-horizon
  corridor probabilities are eventually positive and
  `κ(xₙ)/n * log P(corridor to n, -xₙ, xₙ) → C < 0`, with exactly the
  stable range escape constant. One slow selector simultaneously preserves
  (43)--(44), the range upper comparison and all seven open terminal-window
  lower comparisons. The last covering block is retained and the lower-width
  enlargement is removed by regular variation and a spatial squeeze.

The reference escape constant is derived from the existing stable process
rate, not supplied as a new assumption. No increment moment, finite-prefix
positivity, boundary-nullity or target-tightness premise is added. The proof
keeps open and closed corridor probabilities distinct and uses widths
`1/(a+1)` and `1/(a-1)` before choosing the slow diagonal. Thus exact
fixed-width log equivalence is not needed for this rate conclusion.

This is the block-rate core of A. A. Mogul'skii, “Small deviations in the
sample function space”, Theorem 4, §5, reusing (42)--(44), pp. 762--763,
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, *Theory of Probability and Its Applications* 19(4)
(1975), 726--736, DOI:10.1137/1119081. It concerns the actual càdlàg Lévy
model. Choosing `aₙ^α` to be integer is an allowed slow parameter choice; no
probability event is changed merely because two horizons have ratio one.
The full-horizon centered-corridor constant is identified below. Original-model
càdlàg modification existence, terminal-left convention at remaining original
interfaces and path-class geometry remain separate steps; this is not stated
as the whole Theorem 4.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace ProbabilityTheory.IsLevyProcess

/-- The slow inverse-time block rate in Mogul'skii (1974), Theorem 4,
§5, equations (42)--(44), with the stable escape constant identified. -/
theorem exists_slow_inverseTime_corridor_logRate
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
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1) :
    ∃ C : ℝ, C < 0 ∧ HasStableCenteredCorridorEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ Monotone k ∧ Tendsto k atTop atTop ∧
      let a (n : ℕ) := (k n : ℝ) ^ (1 / α)
      let time (n : ℕ) := k n * Asymptotics.floorBlockLength
        (fun n => stableScaleTime α (ν : Measure ℝ) (scale n)) n
      Monotone a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n => a n * (scale n / normalization n)) atTop (nhds 0) ∧
      Tendsto (fun n =>
        (Asymptotics.floorBlockLength
          (fun n => stableScaleTime α (ν : Measure ℝ) (a n * scale n)) n : ℝ) /
          (a n ^ α * stableScaleTime α (ν : Measure ℝ) (scale n))) atTop (nhds 1) ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in atTop, time n ≤ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < P (fullSegmentCorridorEvent X 0
        (time n : ℝ≥0) (-scale n) (scale n))) ∧
      Tendsto (fun n =>
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal /
        Real.log ((hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / a n))).toReal) atTop (nhds 1) ∧
      Tendsto (fun n => (a n)⁻¹ ^ α *
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal) atTop (nhds C) ∧
      Tendsto (fun n =>
        (stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ)) *
          Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
            (-scale n) (scale n))).toReal) atTop (nhds C) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (⨅ i : Fin 7, P (fullSegmentCorridorIocReturnEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n)
          ((Corridor.EndpointBlocks.shift i - 1) * ε * scale n)
          ((Corridor.EndpointBlocks.shift i + 1) * ε * scale n))) ^ (n / time n + 1) ≤
          P (fullSegmentCorridorEvent X 0 (n : ℝ≥0)
            (-(scale n * (1 + 4 * ε))) (scale n * (1 + 4 * ε))) ∧
        P (fullSegmentCorridorEvent X 0 (n : ℝ≥0) (-scale n) (scale n)) ≤
          P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n)) ^ (n / time n)) ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ) * ((n / time n : ℕ) : ℝ))
        atTop (nhds 1) ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ) * ((n / time n + 1 : ℕ) : ℝ))
        atTop (nhds 1) := by
  have hQ := hY.isStableClockProcessLaw_unitIntervalPathLaw
  obtain ⟨C, hC, hEscape⟩ := hQ.exists_centeredCorridorEscapeRate_of_isStableLevyProcess hY hcdf
  obtain ⟨k, hkpos, hkmono, hktop, hamono, hatop, hproduct, hfloorRatio,
      htimeSmall, htimeLe, hp, hlogRatio, hlog, hrate, _⟩ :=
    h.exists_slow_inverseTime_logRate ν μ hν hY hDOA hcenter
      hinverse hscale hsmall hcdf hEscape (extra := fun _ _ => True)
        (fun _ => Eventually.of_forall fun _ => trivial)
  let time (n : ℕ) := k n * Asymptotics.floorBlockLength
    (fun n => stableScaleTime α (ν : Measure ℝ) (scale n)) n
  have hs := hY.increments.strictlyStable
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hs
  have hbaseTop := Asymptotics.tendsto_floorBlockLength_atTop
    ((stableScaleTime_tendsto_atTop_of_stableSlowVariation hs.isAlphaStable.alpha_pos
      hs.isAlphaStable.alpha_le_two hslow).comp hscale)
  have htimePos : ∀ᶠ n : ℕ in atTop, 0 < time n := by
    filter_upwards [hbaseTop.eventually_gt_atTop 0] with n hn
    exact Nat.mul_pos (hkpos n) hn
  have hcovered := Asymptotics.tendsto_blockCount_mul_blockLength_div_nat
    htimePos htimeSmall
  have hcovered' : Tendsto (fun n => (time n : ℝ) / (n : ℝ) * ((n / time n : ℕ) : ℝ))
      atTop (nhds 1) := by
    convert hcovered using 1
    funext n
    simp only [Asymptotics.blockCount, Nat.cast_mul]
    ring
  have hcover' : Tendsto
      (fun n => (time n : ℝ) / (n : ℝ) * ((n / time n + 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_zero] using
      hcovered'.add htimeSmall
  refine ⟨C, hC, hEscape, k, hkpos, hkmono, hktop, hamono, hatop, hproduct,
    hfloorRatio, htimeSmall, htimeLe, hp, hlogRatio, hlog, hrate, ?_, hcovered', hcover'⟩
  intro ε hε
  filter_upwards [htimePos, hscale.eventually_gt_atTop 0] with n hn hxn
  constructor
  · have hcover : (n : ℝ≥0) ≤ ((n / time n + 1 : ℕ) : ℝ≥0) * (time n : ℝ≥0) := by
      exact_mod_cast (Asymptotics.blockCount_mul_blockLength_le_lt_succ time n hn).2.le
    exact h.indepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover
      h.stationaryIncrements (fun t => h.aemeasurable_eval t) h.ae_cadlag
      (n : ℝ≥0) (time n : ℝ≥0) (n / time n + 1) (Nat.succ_pos _) hcover (scale n) ε hxn hε
  · have hfits : ((n / time n : ℕ) : ℝ≥0) * (time n : ℝ≥0) ≤ (n : ℝ≥0) := by
      exact_mod_cast Nat.div_mul_le_self n (time n)
    simpa only [sub_neg_eq_add, ← two_mul] using
      h.indepIncrements.measure_fullCorridor_le_pow_rangeBlocks h.stationaryIncrements
        (n : ℝ≥0) (time n : ℝ≥0) (n / time n) hfits (-scale n) (scale n)

end ProbabilityTheory.IsLevyProcess

namespace ProbabilityTheory.HasIndepIncrements

/-- The centered full-horizon logarithmic limit in Mogul'skii (1974),
Theorem 4, §5 (compare Lemma 4, equation (35)), obtained from
(43)--(44) and Lemma 3 (31)--(34), DOI:10.1137/1119081. This statement is
for the original right-continuous independent stationary-increment model;
finite left limits are derived, not assumed. It assumes neither a moment
nor null mass on path-event boundaries. -/
theorem corridor_logRate_of_stable_attraction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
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
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1) :
    ∃ C : ℝ, C < 0 ∧ HasStableProcessEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ᶠ n : ℕ in atTop,
        0 < P (fullSegmentCorridorEvent X 0 (n : ℝ≥0) (-scale n) (scale n))) ∧
      Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorEvent X 0 (n : ℝ≥0) (-scale n) (scale n))).toReal)
        atTop (nhds C) := by
  have h := IsLevyProcess.of_rightContinuous hstart h hstationary hright
  have hQ := hY.isStableClockProcessLaw_unitIntervalPathLaw
  obtain ⟨C, hC, hEscape⟩ := hQ.exists_centeredCorridorEscapeRate_of_isStableLevyProcess hY hcdf
  obtain ⟨D, hRange⟩ := hQ.hasStableProcessEscapeRate_of_isStableLevyProcess hY hcdf
  obtain ⟨E, _, hbaseE, hcenterE⟩ := hY.exists_centeredCorridor_escape_rate hcdf
  have hcenterC : Tendsto (stableCenteredLogRate P' Y α) (𝓝[>] (0 : ℝ)) (nhds C) := by
    have heq : (fun a : ℝ => a ^ α * Real.log
        ((hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor a)).toReal) = stableCenteredLogRate P' Y α := by
      funext a
      rw [hQ.measure_stableProcessCenteredCorridor_eq hY a]
      rfl
    rw [← heq]
    exact hEscape.tendsto
  have hEC : E = C := tendsto_nhds_unique hcenterE hcenterC
  have hDC : D = C := tendsto_nhds_unique
    (hRange.tendsto_stableRangeLogRate_of_isStableLevyProcess hY) (hEC ▸ hbaseE)
  subst D
  let κ := stableScaleTime α (ν : Measure ℝ)
  let probability (n : ℕ) := P (fullSegmentCorridorEvent X 0 (n : ℝ≥0) (-scale n) (scale n))
  let rate (n : ℕ) := κ (scale n) / (n : ℝ) * Real.log (probability n).toReal
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hlower (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 4) :
      ∃ lower : ℕ → ℝ,
        Tendsto lower atTop (nhds (C * (1 + 4 * ε) ^ α)) ∧
        ∀ᶠ n : ℕ in atTop, 0 < probability n ∧ lower n ≤ rate n := by
    let b := 1 + 4 * ε
    have hb : 0 < b := by dsimp [b]; positivity
    let small (n : ℕ) := scale n / b
    have hsmallTop : Tendsto small atTop atTop := hscale.atTop_div_const hb
    have hsmallNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
      simpa only [zero_div, small, div_div, mul_comm] using hsmall.div_const b
    obtain ⟨L, U, hL, _, hbound⟩ := h.exists_inverseTime_horizon_log_bounds ν μ hν hY
      hDOA hcenter hinverse hsmallTop hsmallNorm hcdf hEscape hRange hε hεsmall
    have hwidth (n : ℕ) : small n * (1 + 4 * ε) = scale n := div_mul_cancel₀ _ hb.ne'
    simp only [hwidth] at hbound
    have hr : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds (b ^ α)) := by
      have ht := (hκ.ratio_tendsto hb).comp hsmallTop
      apply ht.congr'
      filter_upwards [] with n
      simp only [Function.comp_def]
      congr 2
      calc
        b * small n = small n * b := mul_comm _ _
        _ = scale n := hwidth n
    refine ⟨fun n => κ (scale n) / κ (small n) * L n, ?_, ?_⟩
    · simpa only [b, mul_comm] using hr.mul hL
    · filter_upwards [hbound, (hκtop.comp hsmallTop).eventually_gt_atTop 0,
        (hκtop.comp hscale).eventually_gt_atTop 0] with n hn hks hkx
      change 0 < κ (small n) at hks
      change 0 < κ (scale n) at hkx
      refine ⟨hn.1, ?_⟩
      have hh := mul_le_mul_of_nonneg_left hn.2.1 (div_nonneg hkx.le hks.le)
      convert hh using 1
      dsimp only [rate, probability]
      field_simp [hks.ne']; ring
  obtain ⟨L, _, hpositive⟩ := hlower (1 / 8) (by norm_num) (by norm_num)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < probability n := hpositive.mono fun _ hn => hn.1
  obtain ⟨_, U, _, hU, hbound⟩ := h.exists_inverseTime_horizon_log_bounds ν μ hν hY
    hDOA hcenter hinverse hscale hsmall hcdf hEscape hRange
      (ε := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, hRange, hpos, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro x hx
    have ht : Tendsto (fun ε : ℝ => C * (1 + 4 * ε) ^ α) (nhds 0) (nhds C) := by
      have hbase : ContinuousAt (fun ε : ℝ => 1 + 4 * ε) 0 := by fun_prop
      have hh : ContinuousAt (fun ε : ℝ => C * (1 + 4 * ε) ^ α) 0 :=
        continuousAt_const.mul
          ((Real.continuousAt_rpow_const _ α (Or.inl (by norm_num))).comp hbase)
      simpa using hh.tendsto
    have hpositiveEps : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε < 1 / 4 ∧ x < C * (1 + 4 * ε) ^ α :=
      hpositiveEps.and
        (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds).and
          ((ht.eventually (Ioi_mem_nhds hx)).filter_mono nhdsWithin_le_nhds))
    obtain ⟨ε, hε, hεsmall, htarget⟩ := he.exists
    obtain ⟨l, hl, hb⟩ := hlower ε hε hεsmall
    filter_upwards [hb, hl.eventually (Ioi_mem_nhds htarget)] with n hn hln
    exact hln.trans_le hn.2
  · intro x hx
    filter_upwards [hbound, hpos, hU.eventually (Iio_mem_nhds hx)] with n hn hp hUn
    exact (hn.2.2 hp).trans_lt hUn

end ProbabilityTheory.HasIndepIncrements

end
