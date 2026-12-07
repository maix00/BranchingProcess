/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
import BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.EntranceScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Stable corridor escape rates at large physical times

## Public declarations

- `BranchProc.ProbabilityTheory.IsStableLevyProcess.tendsto_log_fullCorridor_div_time`:
  a centered small-radius rate C gives T⁻¹ log P(full corridor of radius r
  through T) → C/r^α for every r > 0.
- `BranchProc.ProbabilityTheory.IsStableLevyProcess.tendsto_log_closedCorridor_div_time`:
  the same rate holds for the pointwise non-strict event
  {ω : ∀ t ≤ T, |X_t(ω)| ≤ r}, including the terminal time.

Both conclusions use the same process and its unit path law. Stable scaling
and the existing endpoint-return comparison give the first result. The second
is squeezed between uniform open corridors of radii r and s > r, then s ↓ r;
no zero-boundary-probability hypothesis is used. At r = 1/2 the positive rate
is -2^α C, as in B. Mallein, N-Branching random walk with α-stable spine,
arXiv:1503.03762v2, (1.8), p.2. This time/space identification is separate
from repairing that reference's normalization (1.6)–(1.7).
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set
open scoped _root_.Topology _root_.NNReal
@[expose] public section
namespace BranchProc.ProbabilityTheory

private theorem corridorReturn_self {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (s T : ℝ≥0) (a b : ℝ) :
    fullSegmentCorridorReturnEvent X s T a b a b = fullSegmentCorridorEvent X s T a b := by
  ext ω
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    obtain ⟨δ,hδ,hp⟩ := h
    have ht := hp ⊤
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem measure_corridor_scale
    {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} {μ : Measure ℝ}
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q) (T : ℝ≥0) (hT : 0 < T) (r : ℝ) :
    Q (fullSegmentCorridorEvent X 0 T (-r) r) =
      (hX.unitIntervalPathLaw : Measure _) (stableProcessCenteredCorridor
        (r*(T : ℝ)^(-(1/α)))) := by
  have hs := hX.measure_fullSegmentCorridorReturn_scale T hT (-r) r (-r) r
  simp only [corridorReturn_self, neg_mul] at hs
  rw [hs]
  exact (hX.isStableClockProcessLaw_unitIntervalPathLaw.measure_stableProcessCenteredCorridor_eq hX _).symm

theorem IsStableLevyProcess.tendsto_log_fullCorridor_div_time
    {Ω : Type*} [MeasurableSpace Ω] {α C : ℝ} {μ : Measure ℝ}
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hC : HasStableCenteredCorridorEscapeRate α μ
      (hX.unitIntervalPathLaw : Measure _) C) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℝ≥0 => (T : ℝ)⁻¹ *
      Real.log ((Q (fullSegmentCorridorEvent X 0 T (-r) r)).toReal))
      atTop (𝓝 (C/r^α)) := by
  have hα : 0 < α := hC.2.1
  have hc : Tendsto (fun T : ℝ≥0 => (T : ℝ)^(1/α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1/α)).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hlim := (hC.tendsto_inv_rpow_mul_log hr).comp hc
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hprob := measure_corridor_scale hX T hT r
  have hrad : r*(T : ℝ)^(-(1/α)) = r/((T : ℝ)^(1/α)) := by
    simp only [Real.rpow_neg hT0.le, div_eq_mul_inv]
  have hpow : (((T : ℝ)^(1/α))⁻¹)^α = (T : ℝ)⁻¹ := by
    rw [Real.inv_rpow (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le,
      one_div_mul_cancel hα.ne', Real.rpow_one]
  dsimp only [Function.comp_def]
  rw [hpow, ← hrad, ← hprob]

private theorem measure_closed_between_corridors
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hstart : ∀ᵐ ω ∂Q, X 0 ω = 0) (T : ℝ≥0) {r s : ℝ} (hrs : r < s) :
    Q (fullSegmentCorridorEvent X 0 T (-r) r) ≤
        Q {ω | ∀ t : ℝ≥0, t ≤ T → |X t ω| ≤ r} ∧
      Q {ω | ∀ t : ℝ≥0, t ≤ T → |X t ω| ≤ r} ≤
        Q (fullSegmentCorridorEvent X 0 T (-s) s) := by
  constructor
  · apply measure_mono_ae
    filter_upwards [hstart] with ω hω
    intro hw t ht
    obtain ⟨δ,hδ,hpath⟩ := (mem_fullSegmentCorridorEvent_iff_forall_le X 0 T (-r) r ω).mp hw
    have hp := hpath t ht
    simp only [zero_add, hω, sub_zero] at hp
    exact abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩
  · apply measure_mono_ae
    filter_upwards [hstart] with ω hω
    intro hw
    apply (mem_fullSegmentCorridorEvent_iff_forall_le X 0 T (-s) s ω).mpr
    refine ⟨(s-r)/2,by linarith,?_⟩
    intro t ht
    have hp := abs_le.mp (hw t ht)
    simp only [zero_add, hω, sub_zero]
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

theorem IsStableLevyProcess.tendsto_log_closedCorridor_div_time
    {Ω : Type*} [MeasurableSpace Ω] {α C : ℝ} {μ : Measure ℝ}
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hC : HasStableCenteredCorridorEscapeRate α μ
      (hX.unitIntervalPathLaw : Measure _) C) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℝ≥0 => (T : ℝ)⁻¹ *
      Real.log ((Q {ω | ∀ t : ℝ≥0, t ≤ T → |X t ω| ≤ r}).toReal))
      atTop (𝓝 (C/r^α)) := by
  have hstrict := hX.tendsto_log_fullCorridor_div_time hC hr
  have hneg : C/r^α < 0 := div_neg_of_neg_of_pos hC.2.2.1 (Real.rpow_pos_of_pos hr _)
  have hpos : ∀ᶠ T : ℝ≥0 in atTop,
      0 < (Q (fullSegmentCorridorEvent X 0 T (-r) r)).toReal := by
    filter_upwards [hstrict.eventually (Iio_mem_nhds hneg)] with T hn
    by_contra hnot
    have hz : (Q (fullSegmentCorridorEvent X 0 T (-r) r)).toReal = 0 :=
      le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
    simp only [hz, Real.log_zero, mul_zero, lt_self_iff_false] at hn
  have hcmp (T : ℝ≥0) {s : ℝ} (hrs : r < s) :
      (Q (fullSegmentCorridorEvent X 0 T (-r) r)).toReal ≤
        (Q {ω | ∀ t : ℝ≥0, t ≤ T → |X t ω| ≤ r}).toReal ∧
      (Q {ω | ∀ t : ℝ≥0, t ≤ T → |X t ω| ≤ r}).toReal ≤
        (Q (fullSegmentCorridorEvent X 0 T (-s) s)).toReal := by
    have h := measure_closed_between_corridors hX.1.ae_start_eq_zero T hrs
    exact ⟨ENNReal.toReal_mono (measure_ne_top _ _) h.1,
      ENNReal.toReal_mono (measure_ne_top _ _) h.2⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hstrict.eventually (Ioi_mem_nhds ha), hpos] with T hT hp
    have hl := (hcmp T (s := r+1) (by linarith)).1
    exact hT.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log hp hl) (by positivity))
  · intro b hb
    have hc : ContinuousAt (fun s : ℝ => C/s^α) r :=
      continuousAt_const.div (continuousAt_id.rpow_const (Or.inl hr.ne'))
        (Real.rpow_pos_of_pos hr _).ne'
    have hnear : ∀ᶠ s : ℝ in 𝓝[>] r, C/s^α < b :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hb)
    have hright : ∀ᶠ s : ℝ in 𝓝[>] r, r < s := self_mem_nhdsWithin
    obtain ⟨s,hrs,hsb⟩ := (hright.and hnear).exists
    have hupper := hX.tendsto_log_fullCorridor_div_time hC (hr.trans hrs)
    filter_upwards [hupper.eventually (Iio_mem_nhds hsb), hpos] with T hT hp
    have h := hcmp T hrs
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hp.trans_le h.1) h.2)
      (by positivity)).trans_lt hT

end BranchProc.ProbabilityTheory
