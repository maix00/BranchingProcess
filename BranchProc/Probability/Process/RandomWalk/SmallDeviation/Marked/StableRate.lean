/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableLower
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableEndpointLower
import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.StableUpper
import BranchProc.Probability.Process.RandomWalk.Path.Window.Core
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import Mathlib.Topology.Order.Basic

namespace BranchProc

/-!
# Full-horizon horizontal marked stable rate

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_endpointLogRate_of_stableDomain`:
  the infimum of terminal-window probabilities over a compact initial interval
  has the same horizontal corridor rate at generation n. The lower bound
  includes the exact remainder and the upper bound drops the terminal/mark
  constraints. Positivity precedes the logarithm.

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
  have hLower (D : ℝ) (hD : D < K) : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / κ n)) ≤ probability n :=
    hlowerBound lower upper D hlower hupper hD scale threshold horizon hscale hH hsmall htail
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
  apply Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
  · filter_upwards [hκ.eventually_gt_atTop 0, hH] with n hk hn
    exact div_pos hk (by exact_mod_cast hn)
  · intro D hD
    simpa only [div_div_eq_mul_div] using hLower D hD
  · intro D hD
    simpa only [div_div_eq_mul_div] using hUpper D hD

/-- The horizontal marked endpoint rate is uniform over a nonempty compact
initial interval. The infimum ranges over normalized initial positions;
terminal constraints are imposed at the true generation n. This is the
horizontal general-window case of Mallein v2 Lemma 2.6, (2.6)–(2.8). -/
theorem exists_endpointLogRate_of_stableDomain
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
          ∀ lower upper left right target radius : ℝ,
            lower < left → left ≤ right → right < upper →
            lower < target → target < upper → 0 < radius →
            ∀ (scale threshold : ℕ → ℝ), Tendsto scale atTop atTop →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
              (n : ℝ)) atTop (𝓝 0) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
            let probability := fun n => ⨅ x : Set.Icc left right,
              iidSequenceLaw ν
                (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
                  (threshold n) n ((x : ℝ) * scale n)
                  (Set.Icc ((target - radius) * scale n) ((target + radius) * scale n)))
            (∀ᶠ n in atTop, 0 < (probability n).toReal) ∧
              Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
                (n : ℝ) * Real.log (probability n).toReal)
                atTop (𝓝 (d * (C / (((upper - lower) / 2) ^ α)))) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hlowerBound⟩ :=
    exists_endpointLowerRate_of_stableDomain ν hDOA hStable hα₂ hcenter hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper left right target radius hl hlr hu htl htu hradius
    scale threshold hscale hsmall htail
  dsimp only
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let L := d * (C / (((upper - lower) / 2) ^ α))
  let probability := fun n => ⨅ x : Set.Icc left right,
    iidSequenceLaw ν
      (corridorEndpointEvent (lower * scale n) (upper * scale n) 0 (threshold n) n
        ((x : ℝ) * scale n)
        (Set.Icc ((target - radius) * scale n) ((target + radius) * scale n)))
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
      hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation hStable hStable.alpha_pos hα₂)).comp hscale
  have hLower (D : ℝ) (hD : D < L) : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (D * (n : ℝ) / κ n)) ≤ probability n := by
    have h := hlowerBound lower upper left right target radius D hl hlr hu htl htu hradius
      hD scale threshold hscale hsmall htail
    filter_upwards [h, hscale.eventually_gt_atTop 0] with n hn hs
    apply le_iInf
    intro x
    exact hn _ ⟨mul_le_mul_of_nonneg_right x.property.1 hs.le,
      mul_le_mul_of_nonneg_right x.property.2 hs.le⟩
  have hUpper (D : ℝ) (hD : L < D) : ∀ᶠ n in atTop,
      probability n ≤ ENNReal.ofReal (Real.exp (D * (n : ℝ) / κ n)) := by
    have h := HorizontalTube.eventually_closedIntervalProbability_le_exp_of_stableDomain
      (ν.map Prod.fst) hDOA hα₂ hcenter hEscape hd hclock
      (by linarith : lower < upper) hD scale (fun n => n) hscale
      (eventually_gt_atTop 0) hsmall
    filter_upwards [h, hscale.eventually_gt_atTop 0] with n hn hs
    let x : Set.Icc left right := ⟨left, le_rfl, hlr⟩
    refine (iInf_le _ x).trans ?_
    let E : Set (ℕ → ℝ) := {increment |
      InClosedInterval (lower * scale n) (upper * scale n) n (left * scale n) increment}
    have hinitial : left * scale n ∈ Set.Icc (lower * scale n) (upper * scale n) := by
      constructor <;> nlinarith
    have hsubset : corridorEndpointEvent (lower * scale n) (upper * scale n) 0
        (threshold n) n (left * scale n)
        (Set.Icc ((target - radius) * scale n) ((target + radius) * scale n)) ⊆
        {ω | (fun j => (ω j).1) ∈ E} := by
      intro ω hω
      apply (staysIn_Icc_iff_inClosedInterval _ _ _ _ hinitial _).1
      simpa only [sub_zero] using hω.1.1
    have hmap : iidSequenceLaw ν {ω | (fun j => (ω j).1) ∈ E} =
        iidSequenceLaw (ν.map Prod.fst) E := by
      have hm : Measurable (fun ω : ℕ → ℝ × ℝ => fun j => (ω j).1) :=
        measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)
      rw [← iidSequenceLaw_map_coordinatewise ν Prod.fst measurable_fst,
        Measure.map_apply hm (measurableSet_inClosedInterval _ _ _ _)]
      rfl
    exact (measure_mono hsubset).trans (hmap.le.trans (hn (left * scale n)))
  apply Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
  · filter_upwards [hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
    exact div_pos hk (by exact_mod_cast hn)
  · intro D hD
    simpa only [div_div_eq_mul_div] using hLower D hD
  · intro D hD
    simpa only [div_div_eq_mul_div] using hUpper D hD


end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
