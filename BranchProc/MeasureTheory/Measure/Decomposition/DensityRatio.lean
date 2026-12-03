/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

namespace BranchProc

/-!
# Lebesgue decomposition through a common dominating measure

## Public declarations

In `MeasureTheory.Measure`:

* `singularPart_eq_restrict_densityRatio` identifies the singular part of `ν`
  relative to `μ` as its restriction to the set where
  `(dν/dρ)/(dμ/dρ)=∞`, for any sigma-finite measure `ρ` dominating both.
* `withDensity_add_restrict_densityRatio` gives
  `ν = μ.withDensity ((dν/dρ)/(dμ/dρ)) + ν.restrict {ratio=∞}`.

All three measures may have infinite mass; only sigma-finiteness is needed.
These are static measure identities, separate from any filtration, tree, or
martingale. They give the measure decomposition underlying *Branching random
walk*, Fudan University lecture notes (Fall 2023), p. 14 (author unidentified
in the supplied copy), with an arbitrary dominating measure instead of the
particular mixture `(P+Q)/2`. Native RN derivatives and singular parts are reused.
-/

@[expose] public section

namespace MeasureTheory.Measure
open _root_.MeasureTheory _root_.MeasureTheory.Measure

open scoped _root_.ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν ρ : Measure Ω}
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

/-- The infinite likelihood-ratio set supports exactly the singular component. -/
theorem singularPart_eq_restrict_densityRatio (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    ν.singularPart μ = ν.restrict
      {ω | ν.rnDeriv ρ ω / μ.rnDeriv ρ ω = ∞} := by
  have hsν : ν.singularPart μ ≪ ν :=
    (singularPart_le ν μ).absolutelyContinuous
  have hsing : ∀ᵐ ω ∂ν.singularPart μ,
      ν.rnDeriv ρ ω / μ.rnDeriv ρ ω = ∞ := by
    filter_upwards [hsν (rnDeriv_mul_rnDeriv' (μ := μ) hν),
      μ.rnDeriv_eq_zero_ae_singularPart ν,
      hsν (rnDeriv_pos hν)] with ω hchain hz hpos
    change μ.rnDeriv ν ω * ν.rnDeriv ρ ω = μ.rnDeriv ρ ω at hchain
    rw [hz, zero_mul] at hchain
    rw [← hchain, ENNReal.div_zero]
    simp [hpos.ne']
  have hzero : μ {ω | ν.rnDeriv ρ ω / μ.rnDeriv ρ ω = ∞} = 0 := by
    have h : ∀ᵐ ω ∂μ, ν.rnDeriv ρ ω / μ.rnDeriv ρ ω ≠ ∞ := by
      filter_upwards [rnDeriv_eq_div hν hμ, ν.rnDeriv_ne_top μ] with ω heq ht
      simpa only [← heq] using ht
    simpa only [ae_iff, not_not] using h
  exact singularPart_eq_restrict
    (ae_iff.mp hsing) hzero

/-- The common-measure density ratio and its infinite set give the native
Lebesgue decomposition, without probability or finite-mass assumptions. -/
theorem withDensity_add_restrict_densityRatio (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    μ.withDensity (fun ω => ν.rnDeriv ρ ω / μ.rnDeriv ρ ω) +
      ν.restrict {ω | ν.rnDeriv ρ ω / μ.rnDeriv ρ ω = ∞} = ν := by
  rw [withDensity_congr_ae (rnDeriv_eq_div hν hμ).symm,
    ← singularPart_eq_restrict_densityRatio hμ hν]
  exact rnDeriv_add_singularPart ν μ

end MeasureTheory.Measure
