/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.UniformWindows
public import BranchProc.Probability.Process.Path.Regularity.DoubleExcursion
public import BranchProc.Probability.Process.IndepIncrements.Maximal.Stationary
public import BranchProc.Topology.Cadlag.Local

namespace BranchProc

/-!
# Left limits for independent increments from short maxima

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_rightContinuous`:
  stationary independent increments, a.e. measurable coordinates and a.e. right
  continuity imply a.e. càdlàg paths in a complete normed additive commutative
  group. No first moment, zero start, scalar attraction or separability is assumed.

- `BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_linear_shortMaximum`:
  a.e. right-continuous paths on `[0,1]` into a complete normed additive
  commutative group are a.e. càdlàg if, at each positive threshold, short
  deterministic maxima have a bound `C(r−l)`. No moment, stationary-increment,
  path-map measurability or state-space separability assumption is used.

The uniform-window estimate is `(m+1)(2C/m)²`, which tends to zero. The
vanishing double-excursion criterion then supplies finite left limits. This
argument does not invoke a compactness theorem already assuming càdlàg paths.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped _root_.Topology _root_.ENNReal _root_.NNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- A linear short-maximum bound excludes left-side non-Cauchy oscillations,
so completeness yields càdlàg regularity of the original paths. -/
theorem ae_isCadlag_of_linear_shortMaximum
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : unitInterval → Ω → E}
    (h : HasIndepIncrements X P) (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hmax : ∀ a > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
      ∀ l r : unitInterval, l ≤ r → (r : ℝ) - l ≤ δ →
        P {ω | ∃ t ∈ Icc l r, a < ‖X t ω - X l ω‖} ≤
          ENNReal.ofReal (C * ((r : ℝ) - l))) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  apply ae_isCadlag_of_doubleExcursionFailure_tendsto_zero hright
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := hmax (ε / 2) (half_pos hε)
  refine ⟨fun n => 1 / (n + 1 : ℝ), fun n => by positivity, ?_⟩
  have hw : Tendsto (fun n : ℕ => 2 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hevent : ∀ᶠ n : ℕ in atTop, 2 / (n + 1 : ℝ) ≤ δ :=
    (hw.eventually (gt_mem_nhds hδ)).mono fun _ hn => hn.le
  let R (n : ℕ) : ℝ := ((n : ℝ) + 2) / (n + 1) * ((2 * C) ^ 2 / (n + 1))
  have hR : Tendsto R atTop (𝓝 0) := by
    have hfirst := tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 1
      (d := (1 : ℝ)) one_ne_zero
    have hsecond := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((2 * C) ^ 2)
    simpa only [R, one_mul, div_one, mul_zero, mul_one, mul_one_div,
      add_comm (2 : ℝ), add_comm (1 : ℝ)] using hfirst.mul hsecond
  have hbound : ∀ᶠ n : ℕ in atTop,
      P {ω | ¬ Skorokhod.HasDoubleExcursionBound (fun t => X t ω)
        (1 / (n + 1 : ℝ)) ε} ≤ ENNReal.ofReal (R n) := by
    filter_upwards [hevent] with n hn
    have hp := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_doubleExcursionFailure_le_of_shortMaximum (h := h)
      (fun ω t => X t ω) hmeas hright (n + 1) (by omega)
      (a := ε / 2) (b := ENNReal.ofReal (2 * C / (n + 1 : ℝ)))
      (by
        intro l r hlr hlen
        simp only [Nat.cast_add, Nat.cast_one] at hlen
        exact (hb l r hlr (hlen.trans hn)).trans (ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left hlen hC
          nlinarith [show C * (2 / (n + 1 : ℝ)) = 2 * C / (n + 1 : ℝ) by ring])))
    have heq : ((n + 1 + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * C / (n + 1 : ℝ)) ^ 2 = ENNReal.ofReal (R n) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [R]
      push_cast
      field_simp
      ring
    rw [heq] at hp
    simpa only [Nat.cast_add, Nat.cast_one, show 2 * (ε / 2) = ε by ring] using hp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.tendsto 0 |>.comp hR)
    (Eventually.of_forall fun _ => bot_le) hbound

/-- A right-continuous stationary independent-increment process in a complete
normed additive commutative group already has finite left limits almost surely.
This proves regularity of the original paths, not only a coordinatewise modification. -/
theorem ae_isCadlag_of_rightContinuous
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  have hlocal (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag
      (fun u : unitInterval => X ((n + 1 : ℝ≥0) * unitInterval.toNNReal u) ω) := by
    let T : ℝ≥0 := n + 1
    have hT : (0 : ℝ) < T := by dsimp [T]; positivity
    let clock : unitInterval → ℝ≥0 := fun u => T * unitInterval.toNNReal u
    have hclock : Monotone clock := by
      intro l r hlr
      change T * unitInterval.toNNReal l ≤ T * unitInterval.toNNReal r
      gcongr
      exact_mod_cast hlr
    have hcc : Continuous clock := by dsimp [clock]; fun_prop
    have hr : ∀ᵐ ω ∂P, IsRightContinuous (fun u => X (clock u) ω) :=
      hright.mono fun ω hω => BranchProc.IsRightContinuous.comp_monotone_continuous (hf := hω) hclock hcc
    apply BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_linear_shortMaximum (h := (BranchProc.ProbabilityTheory.HasIndepIncrements.comp_time (hX := h) clock hclock))
      (fun u => hmeas (clock u)) hr
    intro a ha
    obtain ⟨C, hC, δ, hδ, hb⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortMaximum_bound (h := h) hs hmeas hright ha
    refine ⟨C * T, by positivity, (δ : ℝ) / T, by positivity, ?_⟩
    intro l r hlr hspan
    have horder : clock l ≤ clock r := hclock hlr
    let d : ℝ≥0 := clock r - clock l
    have hd : (d : ℝ) = (T : ℝ) * ((r : ℝ) - l) := by
      rw [show d = clock r - clock l from rfl, NNReal.coe_sub horder]
      change (T : ℝ) * (r : ℝ) - (T : ℝ) * (l : ℝ) = _
      ring
    have hdδ : d ≤ δ := by
      exact_mod_cast (show (d : ℝ) ≤ δ from by
        rw [hd]
        nlinarith [(le_div_iff₀ hT).1 hspan])
    have htime : clock l + d = clock r := add_tsub_cancel_of_le horder
    have hsub : {ω | ∃ u ∈ Icc l r, a < ‖X (clock u) ω - X (clock l) ω‖} ⊆
        {ω | ∃ t ∈ Icc (clock l) (clock l + d), a < ‖X t ω - X (clock l) ω‖} := by
      rintro ω ⟨u, hu, hv⟩
      exact ⟨clock u, ⟨hclock hu.1, htime ▸ hclock hu.2⟩, hv⟩
    refine (measure_mono hsub).trans ((hb (clock l) d hdδ).trans_eq ?_)
    rw [hd]
    congr 1
    ring
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, IsCadlag
      (fun u : unitInterval => X ((n + 1 : ℝ≥0) * unitInterval.toNNReal u) ω) :=
    ae_all_iff.2 hlocal
  filter_upwards [hright, hall] with ω hr hc
  exact IsCadlag.of_unitInterval_restrictions hr hc

end ProbabilityTheory.HasIndepIncrements

end
