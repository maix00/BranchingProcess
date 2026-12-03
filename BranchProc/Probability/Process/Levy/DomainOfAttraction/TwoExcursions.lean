/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.ShortTime
public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.RightContinuous

namespace BranchProc

/-!
# Quantitative continuous two-excursion bounds from stable attraction

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortTwoExcursions_constants_of_attraction`:
  scalar attraction to a non-Gaussian stable law gives `C,δ₀>0` such that for
  every fixed `0<δ≤δ₀`, eventually all deterministic intervals of length
  at most `δn` have two-excursion probability at most `(ofReal(Cδ))²`, at
  excursion threshold `εBₙ`.

At stable index one, Mogul'skii's original sine-centering condition remains
explicit. No moment, regular-variation, path-tightness or random-time
independence premise is added. The constants precede the choice of `δ`, and
only the eventual horizon may depend on that fixed `δ`. This is the
continuous-time probabilistic input for the functional limit (6) used in
A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5 (1974), DOI:10.1137/1119081. The full functional-limit assembly is separate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- A continuous interval has two ordered large excursions with probability
of quadratic order in its normalized duration. Factorization is proved on
finite deterministic observation sets and extended through a dense set. -/
theorem exists_shortTwoExcursions_constants_of_attraction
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
          P {ω | ∃ i ∈ Icc s (s + d), ∃ j ∈ Icc s (s + d),
            ∃ k ∈ Icc s (s + d), ∃ v ∈ Icc s (s + d),
            i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
            ε * normalization n < ‖X j ω - X i ω‖ ∧
            ε * normalization n < ‖X v ω - X k ω‖} ≤
              (ENNReal.ofReal (C * δ)) ^ 2 := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ := h.exists_shortMaximum_constants_of_attraction
    ν μ hν hlimit hDOA hα₂ hcenter (half_pos hε)
  refine ⟨C, hC, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle
  filter_upwards [hbound δ hδ hδle] with n hn
  intro s d hd
  have hf (t : ℝ≥0) (ht : t ∈ Icc s (s + d)) :
      P {ω | ∃ u ∈ Icc t (s + d),
        (ε / 2) * normalization n < ‖X u ω - X t ω‖} ≤ ENNReal.ofReal (C * δ) := by
    have hlen : ((s + d - t : ℝ≥0) : ℝ) ≤ δ * n := by
      rw [NNReal.coe_sub ht.2]
      have hst : (s : ℝ) ≤ t := ht.1
      have hcoed : (d : ℝ) ≤ δ * n := hd
      push_cast
      linarith
    simpa only [add_tsub_cancel_of_le ht.2] using hn t (s + d - t) hlen
  have hb := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalTwoExcursions_le_mul (h := h.indepIncrements)
    h.aemeasurable_eval (h.ae_cadlag.mono fun _ hc => hc.isRightContinuous) s (s + d) (by simp)
    (a := (ε / 2) * normalization n)
    (hn s d hd) hf
  have hthreshold : 2 * ((ε / 2) * normalization n) = ε * normalization n := by ring
  simpa only [hthreshold, pow_two] using hb

end ProbabilityTheory.IsLevyProcess

end
