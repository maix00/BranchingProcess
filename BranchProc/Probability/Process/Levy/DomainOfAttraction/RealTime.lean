/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.MarginalLaws
public import BranchProc.Probability.Process.StationaryIncrements.Convergence
public import BranchProc.Probability.Distributions.DomainOfAttraction.Block
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Index
public import Mathlib.Analysis.SpecificLimits.Basic

namespace BranchProc

/-!
# Real-time marginals from scalar stable attraction

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.tendstoInDistribution_normalized_eval_mul_nat_of_stable_attraction`:
  if `Law(X₁)=ν`, `Sₙ/Bₙ ⇒ μ` without centering, and `μ` is a nondegenerate
  `α`-stable law, then for every `t ≥ 0`,
  `X(nt)/Bₙ ⇒ t^(1/α) Z`, where `Z` has law `μ`.

Both `Bₙ → ∞` and `B_{⌊nt⌋}/Bₙ → t^(1/α)` are derived from the existing
stable-attraction norming results. The bounded fractional-time remainder
vanishes in probability by stationarity and càdlàg compact-time bounds.
No moment, extra regular-variation, tightness or functional-convergence input
is imposed. This is a marginal result, not a J₁ functional limit theorem.
It supplies the real-time marginal step for A. A. Mogul'skii, *Small deviations
in the sample function space*, Theorem 4, §5, (1974), pp. 764--765,
DOI:10.1137/1119081, reusing the scalar attraction assumption (45).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Scalar uncentered stable attraction of the time-one law gives every
normalized real-time marginal. This conclusion does not assert J₁ tightness. -/
theorem tendstoInDistribution_normalized_eval_mul_nat_of_stable_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hstable : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (t : ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) ω => X ((n : ℝ≥0) * t) ω / normalization n)
      atTop (fun z : ℝ => (t : ℝ) ^ α⁻¹ * z) (fun _ => P) (μ : Measure ℝ) := by
  have hnorm := hDOA.tendsto_scale_atTop hstable
  obtain rfl | ht := eq_zero_or_pos t
  · have heq : ∀ n : ℕ,
        (fun ω => X ((n : ℝ≥0) * 0) ω / normalization n) =ᵐ[P] (fun _ => 0) := by
      intro n
      filter_upwards [h.ae_start_eq_zero] with ω hω
      simp [hω]
    have hzero : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) => (0 : ℝ))
        atTop (fun _ : ℝ => (0 : ℝ)) (fun _ => P) (μ : Measure ℝ) := by
      exact ⟨fun _ => aemeasurable_const, aemeasurable_const,
        by simp only [Measure.map_const, measure_univ, one_smul]; exact tendsto_const_nhds⟩
    have hresult := BranchProc.MeasureTheory.TendstoInDistribution.congr_eventually (h := hzero)
      (Eventually.of_forall fun n => (heq n).symm)
      (fun n => (h.aemeasurable_eval _).div_const _)
    simpa only [NNReal.coe_zero, Real.zero_rpow (inv_pos.2 hstable.1).ne', zero_mul]
      using hresult
  let m : ℕ → ℕ := fun n => ⌊(t : ℝ) * (n : ℝ)⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop (t : ℝ) ht
  have hmratio : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (nhds (t : ℝ)) := by
    exact (tendsto_nat_floor_mul_div_atTop t.2).comp tendsto_natCast_atTop_atTop
  have hnormratio := hDOA.tendsto_norming_ratio hstable m (t : ℝ) ht hmratio
  have hdiscrete := hDOA.tendstoInDistribution_partialSum_div m normalization hm
    (hDOA.eventually_scale_pos.mono fun _ hn => hn.ne') hnormratio
    (by simp only [zero_div]; exact tendsto_const_nhds)
  have hgrid : TendstoInDistribution
      (fun n ω => X (m n : ℝ≥0) ω / normalization n) atTop
      (fun z : ℝ => (t : ℝ) ^ α⁻¹ * z) (fun _ => P) (μ : Measure ℝ) := by
    have hlaws : ∀ᶠ n in atTop,
        (iidSequenceLaw (ν : Measure ℝ)).map
            (fun sequence => (∑ k ∈ Finset.range (m n), sequence k) / normalization n) =
          P.map (fun ω => X (m n : ℝ≥0) ω / normalization n) := by
      filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
      have hraw := h.map_eval_nat_eq_iidSum (m n) hn
      rw [← hν] at hraw
      have hdiv : Measurable (fun x : ℝ => x / normalization n) := by fun_prop
      rw [show (fun ω => X (m n : ℝ≥0) ω / normalization n) =
          (fun x : ℝ => x / normalization n) ∘ (fun ω => X (m n : ℝ≥0) ω) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hdiv.aemeasurable (h.aemeasurable_eval _),
        hraw, Measure.map_map hdiv
          (Finset.measurable_sum _ (fun k _ => measurable_pi_apply k))]
      rfl
    refine ⟨fun n => (h.aemeasurable_eval _).div_const _, ?_, ?_⟩
    · fun_prop
    · have hconv := hdiscrete.tendsto
      simp only [add_zero] at hconv
      apply hconv.congr'
      filter_upwards [hlaws] with n hn
      exact Subtype.ext hn
  let starts : ℕ → ℝ≥0 := fun n => (m n : ℝ≥0)
  let durations : ℕ → ℝ≥0 := fun n => (n : ℝ≥0) * t - starts n
  have hle (n : ℕ) : starts n ≤ (n : ℝ≥0) * t := by
    change (m n : ℝ≥0) ≤ _
    have hh := Nat.floor_le (mul_nonneg t.2 (Nat.cast_nonneg n))
    change (⌊(t : ℝ) * n⌋₊ : ℝ) ≤ (t : ℝ) * n at hh
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, mul_comm] using hh
  have hbound : ∀ᶠ n in atTop, durations n ≤ 1 := by
    filter_upwards [] with n
    dsimp [durations]
    rw [tsub_le_iff_right]
    have hh := (Nat.lt_floor_add_one ((t : ℝ) * (n : ℝ))).le
    change (t : ℝ) * n ≤ (m n : ℝ) + 1 at hh
    apply NNReal.coe_le_coe.mp
    simpa only [starts, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, add_comm, mul_comm] using hh
  have hgrid' : TendstoInDistribution
      (fun n ω => (normalization n)⁻¹ • X (starts n) ω) atTop
      (fun z : ℝ => (t : ℝ) ^ α⁻¹ * z) (fun _ => P) (μ : Measure ℝ) := by
    simpa only [starts, smul_eq_mul, div_eq_mul_inv, mul_comm] using hgrid
  have hfull := h.stationaryIncrements.tendstoInDistribution_smul_eval_add_of_bounded_duration
    h.ae_cadlag h.aemeasurable_eval starts durations hbound
    (tendsto_inv_atTop_zero.comp hnorm) hgrid'
  have heq : ∀ n, starts n + durations n = (n : ℝ≥0) * t :=
    fun n => add_tsub_cancel_of_le (hle n)
  simpa only [heq, Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hfull

end ProbabilityTheory.IsLevyProcess

end
