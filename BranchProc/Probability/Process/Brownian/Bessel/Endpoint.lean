/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Brownian.Bessel.ThreeDimensional
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Endpoint

namespace BranchProc

/-!
# The endpoint of a three-dimensional Bessel path

## Public declarations

- `BranchProc.ProbabilityTheory.BrownianBessel3.ae_pos_endpoint`: for three independent
  Brownian coordinates, the radial endpoint $R_1$ is positive almost surely;
  this uses only the one-time Gaussian law.
- `BranchProc.ProbabilityTheory.BrownianBessel3.ae_pos_endpoint_pathLaw`: the same
  conclusion under the pushed-forward Bessel path law.

This is the endpoint fact used with the density in J.-P. Imhof, “Density
factorizations for Brownian motion, meander and the three-dimensional Bessel
process, and applications,” *Journal of Applied Probability* 21(3) (1984),
500–510, Theorem 1, DOI: 10.2307/3213612.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal

namespace ProbabilityTheory.BrownianBessel3
open _root_.ProbabilityTheory

/-- The first coordinate of a three-dimensional Brownian sample is
nonzero at time one almost surely. -/
private lemma ae_first_coordinate_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBrownian : IsBrownianReal B P) :
    ∀ᵐ ω ∂productLaw P, B 1 ω.1 ≠ 0 := by
  have hsingle : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := by
    exact (hBrownian.hasLaw_eval 1).ae_iff
      (measurableSet_setOfPred.1 (by
        convert (measurableSet_singleton (0 : ℝ)).compl using 1
        ext x
        simp)) |>.2
      (@Measure.ae_ne ℝ _ (gaussianReal 0 1)
        (nullSingletonClass_gaussianReal (by norm_num)) 0)
  change ∀ᵐ ω ∂P.prod (P.prod P), B 1 ω.1 ≠ 0
  exact (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P.prod P)).ae hsingle

/-- The radius at time one of three independent Brownian coordinates is
strictly positive almost surely. This uses only the one-time Gaussian law. -/
theorem ae_pos_endpoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBrownian : IsBrownianReal B P) :
    ∀ᵐ ω ∂productLaw P, 0 < radius B 1 ω := by
  filter_upwards [ae_first_coordinate_ne_zero hBrownian] with ω hfirst
  change 0 < Real.sqrt ((B 1 ω.1) ^ 2 +
    (B 1 ω.2.1) ^ 2 + (B 1 ω.2.2) ^ 2)
  apply Real.sqrt_pos.2
  have hsq : 0 < (B 1 ω.1) ^ 2 := sq_pos_of_ne_zero hfirst
  nlinarith [sq_nonneg (B 1 ω.2.1), sq_nonneg (B 1 ω.2.2)]

/-- The Bessel path law concentrates on paths with a positive endpoint. -/
theorem ae_pos_endpoint_pathLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBrownian : IsBrownianReal B P)
    (hcontinuous : ∀ ω, Continuous (B · ω))
    (hmeasurable : ∀ t, Measurable (B t)) :
    ∀ᵐ path ∂pathLaw P B hcontinuous, 0 < path ⊤ := by
  unfold pathLaw
  apply (ae_map_iff (measurable_path hcontinuous hmeasurable).aemeasurable
    (isOpen_lt continuous_const
      Skorokhod.continuous_apply_top).measurableSet).2
  filter_upwards [ae_pos_endpoint hBrownian] with ω hω
  have htop : unitInterval.toNNReal ⊤ = 1 := unitInterval.toNNReal_one
  rw [path, cadlagunitIntervalPath_apply, htop]
  exact hω

end ProbabilityTheory.BrownianBessel3

end
