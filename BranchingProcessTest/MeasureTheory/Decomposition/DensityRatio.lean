module

public import BranchProc.MeasureTheory.Measure.Decomposition.DensityRatio

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.ENNReal

-- The static decomposition is sigma-finite, not restricted to finite or
-- normalized measures. The dominating measure is arbitrary.
example {Ω : Type*} [MeasurableSpace Ω] (μ ν ρ : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    μ.withDensity (fun ω => ν.rnDeriv ρ ω / μ.rnDeriv ρ ω) +
      ν.restrict {ω | ν.rnDeriv ρ ω / μ.rnDeriv ρ ω = ∞} = ν :=
  Measure.withDensity_add_restrict_densityRatio hμ hν

#print axioms BranchProc.MeasureTheory.Measure.singularPart_eq_restrict_densityRatio
#print axioms BranchProc.MeasureTheory.Measure.withDensity_add_restrict_densityRatio
