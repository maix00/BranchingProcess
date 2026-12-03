/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.Maximal.ShortTime
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Normal.BlockTail
public import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Normalization
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Index

namespace BranchProc

/-!
# Continuous short maxima in a Gaussian domain of attraction

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortMaximum_constants_of_gaussian_attraction`:
  time-one attraction to `N(0,v)`, `v>0`, gives constants `C,δ₀>0` such that
  for every fixed `0<δ≤δ₀`, eventually all deterministic intervals of duration
  at most `δn` have maximum-excursion probability at most `Cδ` at threshold
  `εBₙ`.

No finite variance or positivity of a finite norming prefix is assumed.
The proof standardizes the *limit* variance, invokes the existing normal-domain
truncated block estimate, and reuses the common discrete-to-continuous and
Ottaviani transfers. This supplies the Gaussian functional-limit endpoint in
A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5 (1974), DOI:10.1137/1119081.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped _root_.NNReal _root_.ENNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- A Gaussian attraction limit gives continuous-time `Cδ` maximum bounds;
its variance is not an increment second-moment assumption. -/
theorem exists_shortMaximum_constants_of_gaussian_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {v : ℝ≥0} (hv : v ≠ 0) {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (gaussianReal 0 v)
      normalization (fun _ => 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
        (d : ℝ) ≤ δ * n → P {ω | ∃ t ∈ Icc s (s + d),
          ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal (C * δ) := by
  let σ := Real.sqrt (v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  let scale (n : ℕ) := σ * normalization n
  have ha := hDOA.standardize_gaussian_limit hv
  have hscaleTop : Tendsto scale atTop atTop :=
    ha.tendsto_scale_atTop (isStrictlyAlphaStable_gaussianReal_zero (by norm_num)).isAlphaStable
  let θ := (ε / σ) / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let D := 1 + 4 * (1 + 1) / (θ / 2) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let C := D + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * C, by positivity, 1 / (4 * C), by positivity, ?_⟩
  intro δ hδ hδle
  have hlength : ∀ᶠ n : ℕ in atTop, 0 < ⌊δ * n⌋₊ := by
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    exact (ht.eventually (eventually_ge_atTop (1 : ℝ))).mono (fun _ hn => Nat.floor_pos.2 hn)
  have hratio : ∀ᶠ n : ℕ in atTop, (⌊δ * n⌋₊ : ℝ) / n ≤ δ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
    exact Nat.floor_le (by positivity)
  have hb := RandomWalk.FunctionalLimit.Normal.eventually_measure_blockPrefixExceedance_le_of_gaussian
    ha (radiusMultiplier := 1) (thresholdMultiplier := θ / 2)
    (by norm_num) (by positivity) hδ.le (by norm_num : (0 : ℝ) < 1) hlength hratio
  have hi := h.eventually_shortIncrement_bound_of_discreteMaximum ν hν hscaleTop
    ha.eventually_scale_pos hθ hδ hD.le (by simpa only [D, scale, σ, mul_comm] using hb)
  have hquarter : C * δ ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).1 hδle
    nlinarith
  have hm := BranchProc.ProbabilityTheory.HasIndepIncrements.eventually_shortMaximum_bound_of_incrementBound (h := h.indepIncrements)
    h.aemeasurable_eval (h.ae_cadlag.mono fun _ hc => hc.isRightContinuous) ha.eventually_scale_pos
    hquarter hi
  have hθeq : (ε / σ) / 2 = θ := rfl
  have heq (n : ℕ) : (ε / σ) * scale n = ε * normalization n := by
    dsimp [scale]
    field_simp
  have heq' (n : ℕ) : (ε / σ) * (Real.sqrt (v : ℝ) * normalization n) = ε * normalization n :=
    heq n
  simpa only [hθeq, heq'] using hm

end ProbabilityTheory.IsLevyProcess

end
