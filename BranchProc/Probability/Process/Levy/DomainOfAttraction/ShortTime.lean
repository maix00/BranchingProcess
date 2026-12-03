/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.RealTime
public import BranchProc.Probability.Process.Levy.Maximal.ShortTime
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Attraction

namespace BranchProc

/-!
# Uniform short-duration bounds from scalar stable attraction

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortIncrement_constants_of_attraction`:
  for each `ε>0`, obtain `C,δ₀>0`, independent of `δ`, so that for every
  `0<δ≤δ₀`, eventually all deterministic `s,d≥0` with `d≤δn` satisfy
  `P(ε≤|X(s+d)−X(s)|/Bₙ)≤Cδ`.
- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortMaximum_constants_of_attraction`:
  with the same quantifier order, `P(∃t∈[s,s+d], εBₙ<|X(t)−X(s)|)≤Cδ`.

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortIncrement_bound_of_attraction`:
  from uncentered stable attraction of the time-one law, `0<α<2`, with source
  sine-centering at `α=1`,
  for every `ε,η>0` there exists `δ>0` such that eventually, simultaneously
  for every deterministic `s,d≥0` with `d≤δn`,
  `P(ε≤|X(s+d)−X(s)|/Bₙ)≤η`.
  No moment, regular variation, inverse-norming or tightness input is added.

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortMaximum_bound_of_attraction`:
  under the same attraction hypotheses, for every `ε,η>0` there is `δ>0`
  such that eventually all deterministic `s,d` with `d≤δn` satisfy
  `P(∃t∈[s,s+d], εBₙ<|X(t)−X(s)|)≤η`.
  The terminal-remainder probability in Ottaviani's inequality is derived
  from the preceding increment bound, not supplied as a new assumption.

All statements assume uncentered scalar attraction of the time-one law to a
nondegenerate stable law with `0<α<2`. At `α=1`, the source condition
`n ∫ sin(x/Bₙ) ν(dx) → 0` remains explicit. The constants are chosen before
`δ`; the eventual horizon may depend on the fixed `δ`. No uniform cutoff
simultaneous over all `δ` is asserted.

Integer times are controlled by the existing truncated block inequality after
its scalar-attraction adapter. The fractional-time remainder is controlled
uniformly by stationary increments and càdlàg bounded-time scaling. This is
an input to A. A. Mogul'skii, “Small deviations in the sample function space”,
Theorem 4, §5 (1974), DOI:10.1137/1119081. The continuous J₁
oscillation-partition argument remains a separate obligation.
At index one the original sine-centering condition remains explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Scalar attraction controls every short deterministic increment uniformly,
without moment assumptions, for stable index strictly between zero and two.
At index one the source sine-centering condition is explicit. -/
theorem exists_shortIncrement_constants_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
        (d : ℝ) ≤ δ * n →
          P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
            ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, δ₀, hδ₀, hblockProvider⟩ :=
    RandomWalk.FunctionalLimit.Stable.exists_shortBlock_constants_of_attraction
      hlimit hDOA hα₂ hcenter (half_pos hε)
  refine ⟨C + 1, by positivity, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle
  have hlength : ∀ᶠ n : ℕ in atTop, 0 < ⌊δ * n⌋₊ := by
    have ht : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    exact (ht.eventually (eventually_ge_atTop (1 : ℝ))).mono
      (fun _ hn => Nat.floor_pos.mpr hn)
  have hratio : ∀ᶠ n : ℕ in atTop, (⌊δ * n⌋₊ : ℝ) / n ≤ δ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hnR).mpr (Nat.floor_le (mul_nonneg hδ.le hnR.le))
  have hblock := hblockProvider δ hδ hδle (fun n => ⌊δ * n⌋₊) hlength hratio
  exact h.eventually_shortIncrement_bound_of_discreteMaximum ν hν
    (hDOA.tendsto_scale_atTop hlimit) hDOA.eventually_scale_pos hε hδ hC.le hblock

/-- The entire short physical-time interval, rather than just one increment,
has small maximum-excursion probability under scalar stable attraction. -/
theorem exists_shortMaximum_constants_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
        (d : ℝ) ≤ δ * n →
          P {ω | ∃ t ∈ Icc s (s + d),
            ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, δ₁, hδ₁, hincProvider⟩ := h.exists_shortIncrement_constants_of_attraction
    ν μ hν hlimit hDOA hα₂ hcenter (half_pos hε)
  let δ₀ := min δ₁ (1 / (4 * C))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨2 * C, by positivity, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle
  have hquarter : C * δ ≤ 1 / 4 := by
    have hd : δ ≤ 1 / (4 * C) := hδle.trans (min_le_right _ _)
    have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hd
    nlinarith
  have hinc := hincProvider δ hδ (hδle.trans (min_le_left _ _))
  exact BranchProc.ProbabilityTheory.HasIndepIncrements.eventually_shortMaximum_bound_of_incrementBound (h := h.indepIncrements)
    h.aemeasurable_eval (h.ae_cadlag.mono fun _ hc => hc.isRightContinuous)
    hDOA.eventually_scale_pos
    hquarter hinc

/-- Small-error form of the quantitative short-increment estimate. -/
theorem exists_eventually_uniform_shortIncrement_bound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
      (d : ℝ) ≤ δ * n →
        P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
          ENNReal.ofReal η := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ := h.exists_shortIncrement_constants_of_attraction
    ν μ hν hlimit hDOA hα₂ hcenter hε
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_pos_mul_lt hη C
  let δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hcost : C * δ ≤ η :=
    ((mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₀) hC.le).trans_lt hsmall).le
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbound δ hδ (min_le_right _ _)] with n hn
  intro s d hd
  exact (hn s d hd).trans (ENNReal.ofReal_le_ofReal hcost)

/-- Small-error form of the quantitative short-maximum estimate. -/
theorem exists_eventually_uniform_shortMaximum_bound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
      (d : ℝ) ≤ δ * n →
        P {ω | ∃ t ∈ Icc s (s + d),
          ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ := h.exists_shortMaximum_constants_of_attraction
    ν μ hν hlimit hDOA hα₂ hcenter hε
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_pos_mul_lt hη C
  let δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hcost : C * δ ≤ η :=
    ((mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₀) hC.le).trans_lt hsmall).le
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbound δ hδ (min_le_right _ _)] with n hn
  intro s d hd
  exact (hn s d hd).trans (ENNReal.ofReal_le_ofReal hcost)

end ProbabilityTheory.IsLevyProcess

end
