/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.EndpointLogarithmicRate
public import BranchProc.Probability.Distributions.Gaussian.Interval

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/- A varying deterministic start is controlled by the uniform theorem, not
by a pointwise-in-start limit. The terminal window reaches the lower boundary. -/
example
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
    {horizon : ℕ → ℝ≥0} {ell : ℝ}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    (hell : 0 < ell) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (z : ℕ → ℝ) (hz : ∀ᶠ n : ℕ in atTop, z n ∈ Icc (-s) s) :
    ∃ C : ℝ, C < 0 ∧
      (∀ᶠ n : ℕ in atTop, 0 < P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        ((-1 - z n) * scale n) ((1 - z n) * scale n)
        ((-1 - z n) * scale n) ((1 / 2 - z n) * scale n))) ∧
      Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          ((-1 - z n) * scale n) ((1 - z n) * scale n)
          ((-1 - z n) * scale n) ((1 / 2 - z n) * scale n))).toReal) atTop (nhds (ell * C)) := by
  obtain ⟨C, hC, _, hp, hu⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.endpoint_logRate_of_stable_attraction (h := h)
    hstationary hstart hright ν μ hν hY hDOA hcenter hinverse hscale hsmall hH hcdf hell
    hs hs1 (l := -1) (u := 1 / 2) (by norm_num)
  refine ⟨C, hC, ?_, Metric.tendsto_nhds.2 ?_⟩
  · filter_upwards [hp, hz] with n hn hzn
    exact hn (z n) hzn
  · intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) ε hε, hz] with n hn hzn
    simpa only [dist_comm] using hn (z n) hzn

/- An index-two limit does not impose a finite source variance. The physical
horizon n/2+1/3 is noninteger; the terminal window extends beyond the tube. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 2 (μ : Measure ℝ) Y P')
    {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hinverse : Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (B n) / (n : ℝ))
      atTop (nhds 1)) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / B n) atTop (nhds 0)) :
    ∃ C : ℝ, C < 0 ∧ TendstoUniformlyOn
      (fun n z => stableScaleTime 2 (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorReturnEvent X 0 ((n : ℝ≥0) / 2 + 1 / 3)
          ((-1 - z) * scale n) ((1 - z) * scale n)
          ((-2 - z) * scale n) ((1 / 4 - z) * scale n))).toReal)
      (fun _ => C / 2) atTop (Icc (-3 / 4 : ℝ) (3 / 4)) := by
  obtain ⟨v, hv, hμ⟩ := hY.increments.strictlyStable.exists_gaussianReal_zero
  have hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1 := by
    simpa only [hμ] using cdf_gaussianReal_zero_lt_one hv
  have hsmallTime : Tendsto (fun n : ℕ => (1 / 3 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 3 : ℝ)
  have hH : Tendsto (fun n : ℕ => (((n : ℝ≥0) / 2 + 1 / 3 : ℝ≥0) : ℝ) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
    have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hsmallTime
    simp only [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 1 / 2 + (1 / 3 : ℝ) / (n : ℝ) = ((n : ℝ) / 2 + 1 / 3) / (n : ℝ)
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hnR]
    <;> ring
  obtain ⟨C, hC, _, _, hu⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.endpoint_logRate_of_stable_attraction (h := h) hs h0 hr ν μ hν hY hDOA
    (by intro hh; norm_num at hh) hinverse hscale hsmall hH hcdf (by norm_num)
    (s := 3 / 4) (l := -2) (u := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C, hC, by simpa only [div_eq_mul_inv, mul_comm, one_mul, neg_mul] using hu⟩

/- Positive macroscopic duration cannot simply be dropped for arbitrary
terminal windows: at zero duration the endpoint increment is zero. -/
example {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) :
    fullSegmentCorridorReturnEvent X 0 0 (-1) 1 (1 / 2) (3 / 4) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro ω hω
  have hh := hω.2.1
  norm_num [segmentIncrement] at hh

#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.endpoint_logRate_of_stable_attraction
#print axioms BranchProc.Asymptotics.eventually_nnreal_block_lt_horizon_of_positive_density
#print axioms BranchProc.Asymptotics.tendsto_nnreal_sub_div_nat_of_horizon_and_vanishingBlock
