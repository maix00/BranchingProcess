module

public import MeasureTheory.Measure.Decomposition.DensityRatio

@[expose] public section

open MeasureTheory
open scoped ENNReal

-- The static decomposition is sigma-finite, not restricted to finite or
-- normalized measures. The dominating measure is arbitrary.
example {Ω : Type*} [MeasurableSpace Ω] (μ ν ρ : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    μ.withDensity (fun ω => ν.rnDeriv ρ ω / μ.rnDeriv ρ ω) +
      ν.restrict {ω | ν.rnDeriv ρ ω / μ.rnDeriv ρ ω = ∞} = ν :=
  Measure.withDensity_add_restrict_densityRatio hμ hν

#print axioms MeasureTheory.Measure.singularPart_eq_restrict_densityRatio
#print axioms MeasureTheory.Measure.withDensity_add_restrict_densityRatio
