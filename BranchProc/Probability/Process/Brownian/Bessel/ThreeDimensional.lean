/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Brownian.PathLaw.Skorokhod
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.MeasureTheory.Measure.Prod

namespace BranchProc

/-!
# Three-dimensional Bessel paths

## Public declarations

- `BranchProc.ProbabilityTheory.BrownianBessel3.productLaw`: $P\otimes P\otimes P$ for
  three independent samples from one probability space.
- `BranchProc.ProbabilityTheory.BrownianBessel3.radius`:
  $R_t=\sqrt{B_t^{(1)2}+B_t^{(2)2}+B_t^{(3)2}}$.
- `BranchProc.ProbabilityTheory.BrownianBessel3.path` and
  `BranchProc.ProbabilityTheory.BrownianBessel3.pathLaw`: the radial path on $[0,1]$ and
  its pushforward law $P^{\otimes3}\circ R^{-1}$.
- `BranchProc.ProbabilityTheory.BrownianBessel3.pathLawOfBrownian`: the radial path law
  formed from the measurable continuous modification of a Brownian process.
- `BranchProc.ProbabilityTheory.BrownianBessel3.isProbabilityMeasure_pathLawOfBrownian`:
  this path law has total mass one.
- `BranchProc.ProbabilityTheory.BrownianBessel3.continuous_radius`, `measurable_radius`,
  `measurable_path`, and `isProbabilityMeasure_pathLaw`: continuity,
  measurability, and unit total mass of this path construction.

For a Brownian coordinate process, this is the radial construction of the
BES(3) process used in J.-P. Imhof, “Density factorizations for Brownian
motion, meander and the three-dimensional Bessel process, and applications,”
*Journal of Applied Probability* 21(3) (1984), 500–510, Theorem 1,
DOI: 10.2307/3213612.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal

namespace ProbabilityTheory.BrownianBessel3
open _root_.ProbabilityTheory

abbrev Triple (Ω : Type*) := Ω × (Ω × Ω)

/-- The product law of three independent copies of a probability law. -/
noncomputable def productLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : Measure (Triple Ω) := P.prod (P.prod P)

noncomputable instance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (productLaw P) := by
  unfold productLaw
  infer_instance

/-- The radial process formed from three copies of a real process. -/
noncomputable def radius {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Triple Ω) : ℝ :=
  Real.sqrt ((B t ω.1) ^ 2 + (B t ω.2.1) ^ 2 + (B t ω.2.2) ^ 2)

/-- A radial path stays close to the first coordinate's target whenever
each coordinate stays close to its corresponding target. -/
theorem continuous_radius {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ ω, Continuous (B · ω)) (ω : Triple Ω) :
    Continuous (radius B · ω) := by
  unfold radius
  exact Real.continuous_sqrt.comp
    (((hB ω.1).pow 2).add ((hB ω.2.1).pow 2) |>.add ((hB ω.2.2).pow 2))

theorem measurable_radius {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, Measurable (B t))
    (t : ℝ≥0) : Measurable (radius B t) := by
  unfold radius
  exact Real.continuous_sqrt.measurable.comp
    ((((hB t).comp measurable_fst).pow_const 2).add
      (((hB t).comp (measurable_fst.comp measurable_snd)).pow_const 2) |>.add
      (((hB t).comp (measurable_snd.comp measurable_snd)).pow_const 2))

/-- The radial process as a unit-interval Skorokhod path. -/
noncomputable def path {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ ω, Continuous (B · ω)) :
    Triple Ω → CadlagPath unitInterval ℝ :=
  cadlagunitIntervalPath (radius B) (continuous_radius hB)

theorem measurable_path {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ ω, Continuous (B · ω))
    (hBmeas : ∀ t, Measurable (B t)) :
    Measurable (path B hB) :=
  measurable_cadlagunitIntervalPath (radius B)
    (continuous_radius hB) (measurable_radius hBmeas)

/-- The path law of the radial process from three independent copies. -/
noncomputable def pathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ ω, Continuous (B · ω)) :
    Measure (CadlagPath unitInterval ℝ) :=
  (productLaw P).map (path B hB)

/-- The radial path law of three independent copies of a Brownian process,
using the measurable continuous version determined by its coordinate laws. -/
noncomputable def pathLawOfBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    Measure (CadlagPath unitInterval ℝ) :=
  pathLaw P (hB.toIsPreBrownianReal.mk B)
    (hB.toIsPreBrownianReal.continuous_mk)

theorem isProbabilityMeasure_pathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : ∀ ω, Continuous (B · ω))
    (hBmeas : ∀ t, Measurable (B t)) :
    IsProbabilityMeasure (pathLaw P B hB) := by
  unfold pathLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_path hB hBmeas).aemeasurable).2 inferInstance

/-- The radial path law from the measurable continuous version of a
Brownian process is a probability measure. -/
theorem isProbabilityMeasure_pathLawOfBrownian
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    IsProbabilityMeasure (pathLawOfBrownian hB) := by
  exact isProbabilityMeasure_pathLaw P
    (hB.toIsPreBrownianReal.mk B)
    (hB.toIsPreBrownianReal.continuous_mk)
    (hB.toIsPreBrownianReal.measurable_mk)

end ProbabilityTheory.BrownianBessel3

end
