/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Endpoint

namespace BranchProc

/-!
# Open endpoint-window escape rates under stable path laws

## Public declarations

- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.tendsto_inv_rpow_mul_log_openEndpoint`:
  an open terminal window strictly inside a translated corridor has the same
  logarithmic small-width constant as the stable range event.

This is the open-event form of A. A. Mogul'skii, “Small deviations in the
sample function space”, Lemma 1(II), used with Lemma 3 (33)--(34) in the
proof of Theorem 4, *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI:10.1137/1119081.
The existing left-open/right-closed endpoint theorem is applied to an inner
window and an outer window. No endpoint atom or boundary-nullity premise
is needed. The reference range rate is identified, not independently chosen.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- The open endpoint form of Mogul'skii (1974), Lemma 1(II), used with
Lemma 3 (33)--(34) in Theorem 4, DOI:10.1137/1119081. Inner and outer
`Ioc` windows retain the same range escape constant without atom assumptions. -/
theorem IsStableClockProcessLaw.tendsto_inv_rpow_mul_log_openEndpoint
    {α C : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hbase : Tendsto (stableRangeLogRate Q X α) (𝓝[>] (0 : ℝ)) (𝓝 C))
    {d c b radius : ℝ} (hd : -1 < d ∧ d < 1)
    (hc : -1 < c) (hcb : c < b) (hb : b ≤ 1) (hradius : 0 < radius) :
    Tendsto (fun a : ℝ => a⁻¹ ^ α * Real.log
      (P (rangeInOpenIntervalEndsIn
        ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
        ((radius / a) * (d + c)) ((radius / a) * (d + b)))).toReal)
      atTop (𝓝 (C / radius ^ α)) := by
  let middle := (c + b) / 2
  have hcm : c < middle := by dsimp [middle]; linarith
  have hmb : middle < b := by dsimp [middle]; linarith
  have hlo := hX.tendsto_inv_rpow_mul_log_shiftedEndpointCorridorProbability hcdf
    hbase hd hc hcm (hmb.le.trans hb) hradius
  have hup := hX.tendsto_inv_rpow_mul_log_shiftedEndpointCorridorProbability hcdf
    hbase hd hc hcb hb hradius
  obtain ⟨C', hC', hrange, _⟩ := hX.exists_shiftedEndpointCorridor_escape_rate hcdf
    hd hc hcb hb
  have hC : C < 0 := (tendsto_nhds_unique hbase hrange) ▸ hC'
  have hnegative : C / radius ^ α < 0 := div_neg_of_neg_of_pos hC
    (Real.rpow_pos_of_pos hradius α)
  have heq (a : ℝ) :
      P (rangeInOpenIntervalEndsIn
        ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
        ((radius / a) * (d + c)) ((radius / a) * (d + b))) =
      Q (fullSegmentCorridorReturnEvent X 0 1
        ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
        ((radius / a) * (d + c)) ((radius / a) * (d + b))) :=
    hP.measure_corridorReturnEvent_eq hX _ _ _ _
  have hbounds : ∀ᶠ a : ℝ in atTop,
      a⁻¹ ^ α * Real.log
          (shiftedEndpointCorridorProbability Q X d c middle (radius / a)).toReal ≤
        a⁻¹ ^ α * Real.log (P (rangeInOpenIntervalEndsIn
          ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
          ((radius / a) * (d + c)) ((radius / a) * (d + b)))).toReal ∧
      a⁻¹ ^ α * Real.log (P (rangeInOpenIntervalEndsIn
          ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
          ((radius / a) * (d + c)) ((radius / a) * (d + b)))).toReal ≤
        a⁻¹ ^ α * Real.log
          (shiftedEndpointCorridorProbability Q X d c b (radius / a)).toReal := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlo.eventually (Iio_mem_nhds hnegative)] with a ha hneg
    rw [heq]
    have hr : 0 < radius / a := div_pos hradius ha
    have hsub : shiftedEndpointCorridorProbability Q X d c middle (radius / a) ≤
        Q (fullSegmentCorridorReturnEvent X 0 1
          ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
          ((radius / a) * (d + c)) ((radius / a) * (d + b))) := by
      apply measure_mono
      intro ω hω
      refine ⟨hω.1, hω.2.1, ?_⟩
      exact lt_of_le_of_lt hω.2.2 (mul_lt_mul_of_pos_left (by linarith) hr)
    have hp : 0 < (shiftedEndpointCorridorProbability Q X d c middle (radius / a)).toReal := by
      by_contra hnot
      have hz := le_antisymm (not_lt.1 hnot) ENNReal.toReal_nonneg
      simp only [hz, Real.log_zero, mul_zero] at hneg
      exact lt_irrefl _ hneg
    have hpOpen : 0 < (Q (fullSegmentCorridorReturnEvent X 0 1
        ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
        ((radius / a) * (d + c)) ((radius / a) * (d + b)))).toReal :=
      hp.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hsub)
    have hsup : Q (fullSegmentCorridorReturnEvent X 0 1
        ((radius / a) * (d - 1)) ((radius / a) * (d + 1))
        ((radius / a) * (d + c)) ((radius / a) * (d + b))) ≤
        shiftedEndpointCorridorProbability Q X d c b (radius / a) := by
      apply measure_mono
      intro ω hω
      exact ⟨hω.1, hω.2.1, hω.2.2.le⟩
    exact ⟨mul_le_mul_of_nonneg_left
      (Real.log_le_log hp (ENNReal.toReal_mono (measure_ne_top _ _) hsub))
        (Real.rpow_nonneg (inv_nonneg.2 ha.le) α),
      mul_le_mul_of_nonneg_left
        (Real.log_le_log hpOpen (ENNReal.toReal_mono (measure_ne_top _ _) hsup))
        (Real.rpow_nonneg (inv_nonneg.2 ha.le) α)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hbounds.mono fun _ hn => hn.1) (hbounds.mono fun _ hn => hn.2)

end ProbabilityTheory

end
