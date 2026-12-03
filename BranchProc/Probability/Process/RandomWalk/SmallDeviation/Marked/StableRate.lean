/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableLower
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.StableUpper
import BranchProc.Probability.Process.RandomWalk.Path.Window.Core
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import Mathlib.Topology.Order.Basic

namespace BranchProc

/-!
# Full-horizon horizontal marked stable rate

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorLogRate_of_stableDomain`:
  for α<2, uncentered scalar stable attraction with explicit index-one
  centering and two-sided mass yields d>0 and the original stable escape
  constant C<0. For lower<0<upper, aₙ→∞, Hₙ>0, κν(aₙ)/Hₙ→0 and
  κν(aₙ)ν(mark>thresholdₙ)→0, the marked corridor has eventually positive
  probability pₙ and `κν(aₙ) log(pₙ)/Hₙ→dC/((upper−lower)/2)^α`.

Upper bounds discard the mark constraint and use the canonical law of the
coordinatewise displacement projection. Lower bounds retain the original
joint law. Positivity is proved before taking logarithms; no atomlessness,
independent displacement/mark pair, or supplied path-law limit is required.
This closes the horizontal zero-start survival rate in Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7. General initial/terminal windows, moving boundaries,
unrestricted index-one drift, the discrete Gaussian functional limit and
the printed source norming convention remain separate obligations.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- The horizontal marked survival logarithmic rate, at the original source
clock and with the true terminal generation. Mallein v2, Lemma 2.6, pp. 6–7,
horizontal zero-start case. All scale and tail assumptions are explicit. -/
theorem exists_corridorLogRate_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ lower upper : ℝ, lower < 0 → 0 < upper →
            ∀ (scale threshold : ℕ → ℝ) (horizon : ℕ → ℕ),
            Tendsto scale atTop atTop → (∀ᶠ n in atTop, 0 < horizon n) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
              (horizon n : ℝ)) atTop (𝓝 0) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
            (∀ᶠ n in atTop, 0 < (iidSequenceLaw ν
              (corridorEvent (lower * scale n) (upper * scale n) 0
                (threshold n) (horizon n) 0)).toReal) ∧
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
                (horizon n : ℝ) * Real.log ((iidSequenceLaw ν
                  (corridorEvent (lower * scale n) (upper * scale n) 0
                    (threshold n) (horizon n) 0)).toReal))
              atTop (𝓝 (d * (C / (((upper - lower) / 2) ^ α)))) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hlowerBound⟩ :=
    exists_corridorLowerRate_of_stableDomain ν hDOA hStable hα₂ hcenter hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper hlower hupper scale threshold horizon hscale hH hsmall htail
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let K := d * (C / (((upper - lower) / 2) ^ α))
  let probability := fun n => iidSequenceLaw ν
    (corridorEvent (lower * scale n) (upper * scale n) 0 (threshold n) (horizon n) 0)
  have hκ : Tendsto κ atTop atTop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
    hStable.alpha_le_two
    (hDOA.isSlowlyVarying_stableSlowVariation hStable hStable.alpha_pos hα₂)).comp hscale
  have hfinite (n : ℕ) : probability n ≠ ⊤ := measure_ne_top _ _
  have hLower (D : ℝ) (hD : D < K) : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / κ n)) ≤ probability n :=
    hlowerBound lower upper D hlower hupper hD scale threshold horizon hscale hH hsmall htail
  have hpositive : ∀ᶠ n in atTop, 0 < (probability n).toReal := by
    filter_upwards [hLower (K - 1) (by linarith)] with n hn
    apply ENNReal.toReal_pos_iff.mpr
    exact ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hn, lt_top_iff_ne_top.mpr (hfinite n)⟩
  have hUpper (D : ℝ) (hD : K < D) : ∀ᶠ n in atTop,
      probability n ≤ ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / κ n)) := by
    have hbound := HorizontalTube.eventually_closedIntervalProbability_le_exp_of_stableDomain
      (ν.map Prod.fst) hDOA hα₂ hcenter hEscape hd hclock
      (by linarith : lower < upper) hD scale horizon hscale hH hsmall
    filter_upwards [hbound, hscale.eventually_gt_atTop 0] with n hn hsn
    let E : Set (ℕ → ℝ) := {increment |
      InClosedInterval (lower * scale n) (upper * scale n) (horizon n) 0 increment}
    have hzero : (0 : ℝ) ∈ Set.Icc (lower * scale n) (upper * scale n) := by
      constructor <;> nlinarith
    have hsubset : corridorEvent (lower * scale n) (upper * scale n) 0
        (threshold n) (horizon n) 0 ⊆
        {ω | (fun j => (ω j).1) ∈ E} := by
      intro ω hω
      apply (staysIn_Icc_iff_inClosedInterval _ _ _ _ hzero _).1
      simpa only [sub_zero] using hω.1
    have hmap : iidSequenceLaw ν {ω | (fun j => (ω j).1) ∈ E} =
        iidSequenceLaw (ν.map Prod.fst) E := by
      have hm : Measurable (fun ω : ℕ → ℝ × ℝ => fun j => (ω j).1) :=
        measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)
      rw [← iidSequenceLaw_map_coordinatewise ν Prod.fst measurable_fst,
        Measure.map_apply hm (measurableSet_inClosedInterval _ _ _ _)]
      rfl
    exact (measure_mono hsubset).trans (hmap.le.trans (hn 0))
  refine ⟨hpositive, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨D, hbD, hDK⟩ := exists_between hb
    filter_upwards [hLower D hDK, hpositive, hH, hκ.eventually_gt_atTop 0]
      with n hn hp hHn hκn
    change 0 < κ n at hκn
    have hreal := ENNReal.toReal_mono (hfinite n) hn
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hlog := (Real.le_log_iff_exp_le hp).2 hreal
    have hnorm := mul_le_mul_of_nonneg_left hlog
      (div_pos hκn (show (0 : ℝ) < horizon n by exact_mod_cast hHn)).le
    have heq : κ n / (horizon n : ℝ) * (D * (horizon n : ℝ) / κ n) = D := by
      field_simp [hκn.ne', show (horizon n : ℝ) ≠ 0 by exact_mod_cast hHn.ne']
    rw [heq] at hnorm
    exact hbD.trans_le hnorm
  · intro b hb
    obtain ⟨D, hKD, hDb⟩ := exists_between hb
    filter_upwards [hUpper D hKD, hpositive, hH, hκ.eventually_gt_atTop 0]
      with n hn hp hHn hκn
    change 0 < κ n at hκn
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hlog := (Real.log_le_iff_le_exp hp).2 hreal
    have hnorm := mul_le_mul_of_nonneg_left hlog
      (div_pos hκn (show (0 : ℝ) < horizon n by exact_mod_cast hHn)).le
    have heq : κ n / (horizon n : ℝ) * (D * (horizon n : ℝ) / κ n) = D := by
      field_simp [hκn.ne', show (horizon n : ℝ) ≠ 0 by exact_mod_cast hHn.ne']
    rw [heq] at hnorm
    exact hnorm.trans_lt hDb

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
