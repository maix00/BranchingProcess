/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.UnitInterval
public import BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.Prefix

namespace BranchProc

/-!
# Prefixes under the canonical Lévy path law

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_prefix`: the pushforward
  of the horizon-`T` law by `u ↦ f(ru)` is the horizon-`Tr` law, for any real
  nonnegative `T` and any `r∈[0,1]`, including both zero and full prefixes.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_scaled_prefix`: the
  same identity after arbitrary real spatial scaling, with no positivity input.

These identities use the existing rational-coordinate `pathMap` and canonical
law. There is no second prefix law, integer-grid restriction or continuity-of-
restriction assumption. They identify physical-time prefixes in Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5 (1974),
DOI:10.1137/1119081, before any rate or path-class comparison.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

/-- Restricting the canonical path law retains the actual terminal value,
including at arbitrary noninteger physical horizons. -/
theorem unitIntervalPathLaw_prefix (h : IsLevyProcess X P)
    (T : ℝ≥0) (r : unitInterval) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)).map (prefixPath r) =
      (h.unitIntervalPathLaw (T * unitInterval.toNNReal r) :
        Measure (CadlagPath unitInterval ℝ)) := by
  let process (t : unitInterval) (ω : Ω) := X (T * unitInterval.toNNReal t) ω
  let shorter (t : unitInterval) (ω : Ω) :=
    X ((T * unitInterval.toNNReal r) * unitInterval.toNNReal t) ω
  have heq : prefixPath r ∘ Process.Path.Cadlag.pathMap process =ᵐ[P]
      Process.Path.Cadlag.pathMap shorter := by
    filter_upwards [h.ae_unitIntervalPath_eq T,
      h.ae_unitIntervalPath_eq (T * unitInterval.toNNReal r)] with ω hfull hshort
    apply CadlagPath.ext
    intro u
    simp only [Function.comp_apply, prefixPath_apply]
    rw [hfull, hshort]
    congr 1
    apply NNReal.coe_injective
    change (T : ℝ) * ((r : ℝ) * (u : ℝ)) = (T : ℝ) * (r : ℝ) * (u : ℝ)
    ring
  change (P.map (Process.Path.Cadlag.pathMap process)).map (prefixPath r) =
    P.map (Process.Path.Cadlag.pathMap shorter)
  rw [AEMeasurable.map_map_of_aemeasurable
    (MeasureTheory.CadlagPath.measurable_prefixPath r).aemeasurable
    (Process.Path.Cadlag.aemeasurable_pathMap process (fun _ => h.aemeasurable_eval _))]
  exact Measure.map_congr heq

/-- Spatial normalization and physical-time prefixing are compatible under
the same canonical law, with no restriction on the spatial factor. -/
theorem unitIntervalPathLaw_scaled_prefix (h : IsLevyProcess X P)
    (T : ℝ≥0) (r : unitInterval) (q : ℝ) :
    ((h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)).map (scalePath q)).map
        (prefixPath r) =
      (h.unitIntervalPathLaw (T * unitInterval.toNNReal r) :
        Measure (CadlagPath unitInterval ℝ)).map (scalePath q) := by
  have hscale : Measurable (scalePath q : CadlagPath unitInterval ℝ → _) :=
    (Skorokhod.continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  have hp := MeasureTheory.CadlagPath.measurable_prefixPath r
  rw [← h.unitIntervalPathLaw_prefix T r, Measure.map_map hp hscale,
    Measure.map_map hscale hp]
  congr 1

end ProbabilityTheory.IsLevyProcess

end
