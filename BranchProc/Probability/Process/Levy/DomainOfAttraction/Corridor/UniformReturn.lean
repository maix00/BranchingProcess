/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.BlockEvents
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
public import BranchProc.Analysis.Asymptotics.Sequence.LogSum
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.BlockRates
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace BranchProc

/-!
# Uniform starting-core return bounds on source-process slow blocks

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_uniformReturn_log_lower`:
  for the whole interior starting interval `(-w,w)`, `0<w`, and a terminal window
  with an interior subwindow, there are slow block times `mₙ=o(n)`,
  positive common lower probabilities `pₙ`, and the stable range constant
  `C<0`, such that every start `z xₙ`, `-w<z<w`, has corridor/return probability
  at least `pₙ`, `κ(xₙ)/mₙ log pₙ→C/w^α`, and the full-horizon
  steering cost `κ(xₙ)/n log pₙ→0`.

This is the finite-start-cover and window-shrinking step of A. A. Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5, using
Lemma 3 (31)--(34), pp. 761--763, *Teoriya Veroyatnostei i ee Primeneniya*
19(4) (1974), 755--765; English translation, “Small Deviations in a Space of
Trajectories”, *Theory of Probability and Its Applications* 19(4) (1975),
726--736, DOI:10.1137/1119081.
One finite family, including the original seven-window case, uses the existing
slow selector. Stable rates enter through the fixed-block comparisons, never
as the source-process conclusion. No extra moments or boundary-nullity are
assumed. This proves a local slow-block bound, not a finite-partition energy
rate at an arbitrary prescribed full horizon.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory Skorokhod _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- An entire inner starting interval shares one probability lower bound and the exact
shrunk-width logarithmic rate. The process in every probability is the source
Lévy process. `δ` bounds the starting perturbation; the interior terminal subwindow is
chosen independently within the two terminal margins. -/
theorem exists_slow_uniformReturn_log_lower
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
    {w δ l u innerLower innerUpper : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hwidth : w + δ ≤ 1)
    (hl : -w < innerLower) (hlu : innerLower < innerUpper) (hu : innerUpper ≤ w)
    (hterminalLower : l + δ ≤ innerLower) (hterminalUpper : innerUpper ≤ u - δ) :
    ∃ C : ℝ, C < 0 ∧ HasStableProcessEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃ time : ℕ → ℕ, Tendsto time atTop atTop ∧
        Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ))
          atTop (nhds 0) ∧
        (∀ᶠ n : ℕ in atTop, 0 < time n) ∧
        ∃ p : ℕ → ℝ≥0∞, (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
          Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ) *
            Real.log (p n).toReal) atTop (nhds (C / w ^ α)) ∧
          Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
            Real.log (p n).toReal) atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in atTop, ∀ z ∈ Ioo (-w) w,
            p n ≤ P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
              ((-1 - z) * scale n) ((1 - z) * scale n)
              ((l - z) * scale n) ((u - z) * scale n)) := by
  classical
  obtain ⟨F, hFsubset, hFinite, hF⟩ := Metric.finite_approx_of_totallyBounded
    (totallyBounded_Ioo (-w) w) δ hδ
  haveI := hFinite.to_subtype
  let I := F
  haveI : Nonempty I := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.1 (hF (show (0 : ℝ) ∈ Ioo (-w) w by
      constructor <;> linarith))
    exact ⟨⟨z, hz⟩⟩
  let center (i : I) : ℝ := i.val
  have hcenterInside (i : I) : -w < center i ∧ center i < w := hFsubset i.property
  let d (i : I) := -center i / w
  let c (_ : I) := innerLower / w
  let b (_ : I) := innerUpper / w
  have hd (i : I) : -1 < d i ∧ d i < 1 := by
    obtain ⟨hi, hj⟩ := hcenterInside i
    constructor
    · exact (lt_div_iff₀ hw).2 (by linarith)
    · exact (div_lt_iff₀ hw).2 (by linarith)
  have hc (i : I) : -1 < c i := (lt_div_iff₀ hw).2 (by linarith)
  have hcb (i : I) : c i < b i := (div_lt_div_iff_of_pos_right hw).2 hlu
  have hb (i : I) : b i ≤ 1 := (div_le_iff₀ hw).2 (by linarith)
  let small (n : ℕ) := w * scale n
  have hsmallTop : Tendsto small atTop atTop := hscale.const_mul_atTop hw
  have hsmallNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
    simpa only [small, mul_div_assoc, mul_zero] using hsmall.const_mul w
  obtain ⟨C, hC, hEscape, hRange⟩ := hY.exists_jointCorridorEscapeRate hcdf
  obtain ⟨k, hkpos, _, hktop, htimeSmall, htimePos, _, _, hendPos, hendRate⟩ :=
    h.exists_slow_inverseTime_block_rates ν μ hν hY hDOA hcenter hinverse
      hsmallTop hsmallNorm hcdf hEscape hRange d c b hd hc hcb hb
  let time (n : ℕ) := k n * Asymptotics.floorBlockLength
    (fun n => stableScaleTime α (ν : Measure ℝ) (small n)) n
  let prob (i : I) (n : ℕ) := P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
    ((d i - 1) * small n) ((d i + 1) * small n)
    ((d i + c i) * small n) ((d i + b i) * small n))
  let p (n : ℕ) := ⨅ i : I, prob i n
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_all.2 hendPos] with n hn
    obtain ⟨i, hi⟩ := Finite.exists_min (fun i : I => prob i n)
    have he : p n = prob i n := le_antisymm (iInf_le _ i) (le_iInf hi)
    rw [he]
    exact hn i
  have hpRate := Asymptotics.tendsto_mul_log_iInf hendRate
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  let κ := stableScaleTime α (ν : Measure ℝ)
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hratio : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds ((w ^ α)⁻¹)) := by
    have ht := ((hκ.ratio_tendsto hw).comp hscale).inv₀
      (Real.rpow_pos_of_pos hw α).ne'
    simpa only [Function.comp_def, inv_div, small] using ht
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  let base := Asymptotics.floorBlockLength (fun n => κ (small n))
  have hbaseTop := Asymptotics.tendsto_floorBlockLength_atTop (hκtop.comp hsmallTop)
  have htimeTop : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (hkpos n)) hbaseTop
  have hbaseRatio := Asymptotics.tendsto_floorBlockLength_div_argument (hκtop.comp hsmallTop)
  have htimeRatio : Tendsto (fun n => κ (scale n) / (time n : ℝ)) atTop (nhds 0) := by
    have ht := hratio.mul ((hbaseRatio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hktop)))
    simp only [inv_one, mul_zero] at ht
    apply ht.congr'
    filter_upwards [hbaseTop.eventually_gt_atTop 0,
      (hκtop.comp hsmallTop).eventually_gt_atTop 0] with n hb hn
    have hb' : (base n : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hk' : (k n : ℝ) ≠ 0 := by exact_mod_cast (hkpos n).ne'
    change 0 < κ (small n) at hn
    dsimp only [Function.comp_def, time]
    rw [Nat.cast_mul]
    change κ (scale n) / κ (small n) * ((↑(base n) / κ (small n))⁻¹ * (↑(k n))⁻¹) = _
    field_simp [hb', hk', hn.ne']
    change κ (scale n) = κ (scale n) * (base n : ℝ) / (base n : ℝ)
    rw [mul_div_cancel_right₀ _ hb']
  have hlocal : Tendsto (fun n => κ (scale n) / (time n : ℝ) *
      Real.log (p n).toReal) atTop (nhds (C / w ^ α)) := by
    have ht := hratio.mul hpRate
    apply (show Tendsto (fun n => κ (scale n) / κ (small n) *
      (κ (small n) / (time n : ℝ) * Real.log (p n).toReal)) atTop
      (nhds (C / w ^ α)) by simpa only [div_eq_mul_inv, mul_comm C] using ht).congr'
    filter_upwards [(hκtop.comp hsmallTop).eventually_gt_atTop 0] with n hn
    change 0 < κ (small n) at hn
    field_simp [hn.ne']
  refine ⟨C, hC, hRange, time, htimeTop, htimeSmall, htimeRatio, htimePos,
    p, hpos, hlocal, ?_, ?_⟩
  · have hz := htimeSmall.mul hlocal
    simp only [zero_mul] at hz
    apply hz.congr'
    filter_upwards [htimePos] with n hn
    have ht : (time n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (time n : ℝ) / (n : ℝ) *
      (κ (scale n) / (time n : ℝ) * Real.log (p n).toReal) =
      κ (scale n) / (n : ℝ) * Real.log (p n).toReal
    field_simp [ht]
  · filter_upwards [hscale.eventually_gt_atTop 0] with n hx z hz
    obtain ⟨zi, hzi, hzbin⟩ := mem_iUnion₂.1 (hF hz)
    let i : I := ⟨zi, hzi⟩
    have hzdist : |z - center i| < δ := by simpa [Real.dist_eq, i, center] using hzbin
    have hzlo : center i - δ < z := by linarith [(abs_lt.1 hzdist).1]
    have hzhi : z < center i + δ := by linarith [(abs_lt.1 hzdist).2]
    apply (iInf_le (fun j : I => prob j n) i).trans
    apply measure_mono
    apply fullSegmentCorridorReturnEvent_mono_bounds
    all_goals
      dsimp [d, c, b, small]
      field_simp [hw.ne']
      nlinarith

end ProbabilityTheory.IsLevyProcess

end
