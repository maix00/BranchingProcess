module

import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.EndpointComparison
import BranchProc.MeasureTheory.Measure.InnerMeasure

open BranchProc

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set Skorokhod
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/- A concrete compact core includes positive and negative starts. A single
probability sequence controls the entire uncountable interval, retaining the
shrunk-width rate rather than incorrectly claiming the unshrunk constant. -/
example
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
    : ∃ C : ℝ, C < 0 ∧ ∃ time : ℕ → ℕ, Tendsto time atTop atTop ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      ∃ p : ℕ → ℝ≥0∞, (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
        Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ) *
          Real.log (p n).toReal) atTop (nhds (C / (3 / 4 : ℝ) ^ α)) ∧
        ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          p n ≤ P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
            ((-1 - z) * scale n) ((1 - z) * scale n)
            ((-1 / 4 - z) * scale n) ((1 / 4 - z) * scale n)) := by
  have hcore : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (- (3 / 4 : ℝ)) (3 / 4) := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  obtain ⟨C, hC, _, time, htime, hsmallTime, _, _, p, hp, hrate, _, hbound⟩ :=
    h.exists_slow_uniformReturn_log_lower ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf
      (w := 3 / 4) (δ := 1 / 8) (l := -1 / 4) (u := 1 / 4)
      (innerLower := -1 / 8) (innerUpper := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C, hC, time, htime, hsmallTime, p, hp, hrate, hbound.mono fun n hn z hz => hn z (hcore hz)⟩

/- Terminal windows may reach both corridor boundaries. Their inner
subwindow is independent of the starting-cover radius. -/
example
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
    : ∃ C : ℝ, C < 0 ∧ ∃ time : ℕ → ℕ, Tendsto time atTop atTop ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      ∃ p : ℕ → ℝ≥0∞, (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
        Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ) *
          Real.log (p n).toReal) atTop (nhds (C / (3 / 4 : ℝ) ^ α)) ∧
        ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          p n ≤ P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
            ((-1 - z) * scale n) ((1 - z) * scale n)
            ((-1 - z) * scale n) ((1 - z) * scale n)) := by
  have hcore : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (- (3 / 4 : ℝ)) (3 / 4) := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  obtain ⟨C, hC, _, time, htime, hsmallTime, _, _, p, hp, hrate, _, hbound⟩ :=
    h.exists_slow_uniformReturn_log_lower ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf
      (w := 3 / 4) (δ := 1 / 8) (l := -1) (u := 1)
      (innerLower := -1 / 8) (innerUpper := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C, hC, time, htime, hsmallTime, p, hp, hrate, hbound.mono fun n hn z hz => hn z (hcore hz)⟩

/- Neither the finite-minimum theorem nor its use needs a positive
normalizer; all common logarithmic limits are preserved even with zero terms. -/
example {A : Type*} {L : Filter A} {p : Bool → A → ℝ≥0∞} {r : A → ℝ} {C : ℝ}
    (hp : ∀ i, Tendsto (fun n => r n * Real.log (p i n).toReal) L (nhds C)) :
    Tendsto (fun n => r n * Real.log (⨅ i : Bool, p i n).toReal) L (nhds C) :=
  Asymptotics.tendsto_mul_log_iInf hp

/- The full corridor/window events are already null-measurable. Thus the
same lower bound is an inner-probability lower bound, without completing the
probability space or rounding a noninteger physical horizon. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (lower upper l u : ℝ) {p : ℝ≥0∞}
    (hp : p ≤ P (fullSegmentCorridorReturnEvent X 0 (3 / 2) lower upper l u)) :
    p ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) (fullSegmentCorridorReturnEvent X 0 (3 / 2) lower upper l u) := by
  exact hp.trans (BranchProc.MeasureTheory.Measure.measure_le_innerMeasure_of_nullMeasurableSet_subset (μ := P)
    (nullMeasurableSet_fullSegmentCorridorReturnEvent P X 0 (3 / 2) lower upper l u
      (fun _ => h.aemeasurable_eval _) h.ae_cadlag) subset_rfl)

#print axioms BranchProc.Asymptotics.tendsto_mul_log_iInf
#print axioms BranchProc.ProbabilityTheory.IsStableLevyProcess.exists_jointCorridorEscapeRate
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_uniformReturn_log_lower

/- The same comparison controls all real horizons exceeding the steering time, with one cardinality
constant and a steering cost tending to zero at the full-horizon log scale. -/
example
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
    : ∃ time : ℕ → ℕ, Tendsto time atTop atTop ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      ∃ p : ℕ → ℝ≥0∞, (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
        Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
          Real.log (p n).toReal) atTop (nhds 0) ∧
        ∃ N : ℕ, 0 < N ∧ ∀ᶠ n : ℕ in atTop, ∀ total : ℝ≥0, (time n : ℝ≥0) < total →
          p n * P (fullSegmentCorridorEvent X 0 (total - (time n : ℝ≥0)) (-(1 / 2) * scale n) ((1 / 2) * scale n)) ≤
            (N : ℝ≥0∞) * P (fullSegmentCorridorReturnEvent X 0 total
              (-(17 / 16) * scale n) ((17 / 16) * scale n)
              (-(5 / 16) * scale n) ((5 / 16) * scale n)) := by
  have hh := h.exists_slow_endpoint_comparison ν μ hν hY hDOA hcenter hinverse
    hscale hsmall hcdf
    (w := 3 / 4) (δ := 1 / 8) (l := -1 / 4) (u := 1 / 4)
    (innerLower := -1 / 8) (innerUpper := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r := 1 / 2) (ε := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh ⊢
  obtain ⟨time, ht, hs, _, p, hp, hz, N, hN, hb⟩ := hh
  exact ⟨time, ht, hs, p, hp, hz, N, hN, hb⟩

#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_endpoint_comparison
