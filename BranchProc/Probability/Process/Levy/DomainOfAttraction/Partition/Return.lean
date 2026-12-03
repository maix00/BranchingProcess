/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.EndpointLogarithmicRate
public import BranchProc.Probability.Process.Levy.PathLaw.Partition.Return

namespace BranchProc

/-!
# Source endpoint-return rate on a nonuniform partition cell

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.cellIocReturn_logRate_of_stable_attraction`:
  the existing canonical horizon-n law assigns a cell return probability with
  normalized log rate `C * cellLength / ((hi-lo)/2)^α`. The corridor contains
  zero and its terminal window is internal. The left-open/right-closed return
  condition is squeezed between open windows; no endpoint atom-nullity is used.

Mogul'skii (1974), “Small deviations in the sample function space”, Theorem 4,
§5, repeating Theorem 1's finite-cell return construction (15),
DOI:10.1137/1119081. All probabilities are for the original source process.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- The source canonical cell kernel inherits the endpoint rate through the
existing canonical law and stationary increments, without exact source scaling. -/
theorem cellIocReturn_logRate_of_stable_attraction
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
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (upper lower : StepBoundary) (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
    (lo hi a b : ℝ) (hlo : lo < 0) (hhi : 0 < hi)
    (hla : lo < a) (hab : a < b) (hbh : b < hi) :
    (∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        (scaledNormalizedCellIocReturnEvent (α := α) upper lower i
          ((scale n)⁻¹ / commonPartitionCellSpatialScale α upper lower i) lo hi a b)) ∧
    Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
      Real.log ((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        (scaledNormalizedCellIocReturnEvent (α := α) upper lower i
          ((scale n)⁻¹ / commonPartitionCellSpatialScale α upper lower i) lo hi a b)).toReal)
      atTop (nhds (C * commonPartitionCellLength upper lower i / ((hi - lo) / 2) ^ α)) := by
  let D := commonPartitionCellLength upper lower i
  have hD : 0 < D := commonPartitionCellLength_pos upper lower i
  let duration (n : ℕ) := (n : ℝ≥0) * D.toNNReal
  have htime : Tendsto (fun n => (duration n : ℝ) / (n : ℝ)) atTop (nhds D) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [duration, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hD.le]
    field_simp [hnR]
  let r := (hi - lo) / 2
  let z := -(lo + hi) / (hi - lo)
  have hd : 0 < hi - lo := by linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hzlo : -1 < z := (lt_div_iff₀ hd).2 (by linarith)
  have hzhi : z < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have hz : z ∈ Set.Icc (-|z|) |z| := ⟨neg_abs_le _, le_abs_self _⟩
  have hz1 : |z| < 1 := abs_lt.2 ⟨hzlo, hzhi⟩
  have hLo : (-1 - z) * r = lo := by dsimp [z, r]; field_simp [hd.ne']; ring
  have hHi : (1 - z) * r = hi := by dsimp [z, r]; field_simp [hd.ne']; ring
  let small (n : ℕ) := r * scale n
  have hsTop := hscale.const_mul_atTop hr
  have hsNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
    simpa only [small, mul_div_assoc, mul_zero] using hsmall.const_mul r
  let κ := stableScaleTime α (ν : Measure ℝ)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hKratio : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds ((r ^ α)⁻¹)) := by
    simpa only [κ, small, Function.comp_def, inv_div] using
      (((hκ.ratio_tendsto hr).comp hscale).inv₀ (Real.rpow_pos_of_pos hr α).ne')
  let openProb (A B : ℝ) (n : ℕ) := P (fullSegmentCorridorReturnEvent X 0 (duration n)
    (lo * scale n) (hi * scale n) (A * scale n) (B * scale n))
  have hrun (A B : ℝ) (hLA : lo < A) (hAH : A < hi) (hAB : A < B) :
      (∀ᶠ n : ℕ in atTop, 0 < openProb A B n) ∧
      Tendsto (fun n => κ (scale n) / (n : ℝ) * Real.log (openProb A B n).toReal)
        atTop (nhds (C * D / r ^ α)) := by
    have hAn : -1 < A / r + z := by
      have hh : -1 - z < A / r := (lt_div_iff₀ hr).2 (by rw [hLo]; exact hLA)
      linarith
    have hAnH : A / r + z < 1 := by
      have hh : A / r < 1 - z := (div_lt_iff₀ hr).2 (by rw [hHi]; exact hAH)
      linarith
    have hABn : A / r + z < B / r + z := by
      linarith [(div_lt_div_iff_of_pos_right hr).2 hAB]
    have hwindow : max (-1) (A / r + z) < min 1 (B / r + z) := by
      rw [max_eq_right hAn.le]
      exact lt_min hAnH hABn
    obtain ⟨C', _, hR', hp, hU⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.endpoint_logRate_of_stable_attraction (h := h.indepIncrements)
      h.stationaryIncrements h.ae_start_eq_zero (h.ae_cadlag.mono fun _ hf => hf.isRightContinuous)
      ν μ hν hY hDOA hcenter hinverse hsTop hsNorm htime hcdf hD
      (s := |z|) (l := A / r + z) (u := B / r + z) (abs_nonneg _) hz1 hwindow
    have hCeq : C' = C := tendsto_nhds_unique hR'.2.2.2.2 hRange.2.2.2.2
    subst C'
    have hP := hp.mono fun n hn => hn z hz
    have hRate := hU.tendsto_at hz
    have hLoN (n : ℕ) : (-1 - z) * small n = lo * scale n := by
      dsimp only [small]; rw [← mul_assoc, hLo]
    have hHiN (n : ℕ) : (1 - z) * small n = hi * scale n := by
      dsimp only [small]; rw [← mul_assoc, hHi]
    have hAN (n : ℕ) : (A / r + z - z) * small n = A * scale n := by
      dsimp only [small]; field_simp [hr.ne']; ring
    have hBN (n : ℕ) : (B / r + z - z) * small n = B * scale n := by
      dsimp only [small]; field_simp [hr.ne']; ring
    dsimp only [small] at hLoN hHiN hAN hBN
    simp only [hLoN, hHiN, hAN, hBN] at hP hRate
    refine ⟨hP, ?_⟩
    have hh := hKratio.mul hRate
    have hlim : Tendsto (fun n => κ (scale n) / κ (small n) *
        (κ (small n) / (n : ℝ) * Real.log (openProb A B n).toReal))
        atTop (nhds (C * D / r ^ α)) := by
      simpa only [κ, small, openProb, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
    apply hlim.congr'
    filter_upwards [(hκtop.comp hsTop).eventually_gt_atTop 0] with n hn
    change 0 < κ (small n) at hn
    field_simp [hn.ne']
  obtain ⟨hloPos, hloRate⟩ := hrun a b hla (hab.trans hbh) hab
  obtain ⟨hupPos, hupRate⟩ := hrun a (b + 1) hla (hab.trans hbh) (by linarith)
  let prob (n : ℕ) := P (fullSegmentCorridorIocReturnEvent X 0 (duration n)
    (lo * scale n) (hi * scale n) (a * scale n) (b * scale n))
  have hbounds : ∀ᶠ n : ℕ in atTop, openProb a b n ≤ prob n ∧ prob n ≤ openProb a (b + 1) n := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hx
    constructor
    · apply measure_mono
      intro ω hh
      exact ⟨hh.1, hh.2.1, hh.2.2.le⟩
    · apply measure_mono
      intro ω hh
      exact ⟨hh.1, hh.2.1, by nlinarith [hh.2.2]⟩
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < prob n := by
    filter_upwards [hloPos, hbounds] with n hn hb
    exact hn.trans_le hb.1
  have hrate : Tendsto (fun n => κ (scale n) / (n : ℝ) * Real.log (prob n).toReal)
      atTop (nhds (C * D / r ^ α)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hloRate hupRate
    · filter_upwards [hloPos, hbounds, (hκtop.comp hscale).eventually_gt_atTop 0] with n hn hb hk
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _))
        (ENNReal.toReal_mono (measure_ne_top _ _) hb.1)) (div_nonneg hk.le (Nat.cast_nonneg _))
    · filter_upwards [hpos, hbounds, (hκtop.comp hscale).eventually_gt_atTop 0] with n hn hb hk
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _))
        (ENNReal.toReal_mono (measure_ne_top _ _) hb.2)) (div_nonneg hk.le (Nat.cast_nonneg _))
  have heq : ∀ᶠ n : ℕ in atTop,
      (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        (scaledNormalizedCellIocReturnEvent (α := α) upper lower i
          ((scale n)⁻¹ / commonPartitionCellSpatialScale α upper lower i) lo hi a b) = prob n := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hx
    simpa only [prob, duration, D, div_inv_eq_mul] using
      h.unitIntervalPathLaw_measure_cellIocReturn (n : ℝ≥0) upper lower i α (scale n)⁻¹
        lo hi a b (inv_pos.2 hx)
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hpos] with n hn hp
    rw [hn]; exact hp
  · exact hrate.congr' (heq.mono fun n hn => by simp only [hn]; rfl)

end ProbabilityTheory.IsLevyProcess

end
