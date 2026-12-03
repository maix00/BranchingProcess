/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

namespace BranchProc

/-!
# Conditional expectation under a measurable observation

## Public declarations

* `BranchProc.MeasureTheory.condExp_map_comp` identifies conditional expectation under
  an observation's image law with conditional expectation on its pulled-back
  information. The observation need not be injective or surjective.
* `BranchProc.MeasureTheory.condLExp_map_comp` gives the nonnegative version without
  requiring a finite integral.

The proof uses native conditional-expectation uniqueness and image-law set
integrals. Nonnegative transport needs only sigma-finiteness of the conditioned
image measure; pullback sigma-finiteness is derived with native `SigmaFinite.of_map`.
It changes the realization of a law, not the probabilistic model.
-/

@[expose] public section
namespace MeasureTheory
open _root_.MeasureTheory
open scoped _root_.ENNReal
variable {Ω Y E : Type*} {mΩ : MeasurableSpace Ω} {mY : MeasurableSpace Y}
  {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Conditional expectation commutes with a measurable observation when its
conditioning information is pulled back along that same observation. -/
theorem condExp_map_comp {g : Ω → Y} (hg : Measurable g)
    {m : MeasurableSpace Y} (hm : m ≤ mY) {f : Y → E}
    (hf : Integrable f (@Measure.map Ω Y mΩ mY g μ)) :
    (fun ω => (@Measure.map Ω Y mΩ mY g μ)[f | m] (g ω)) =ᵐ[μ]
      μ[(fun ω => f (g ω)) | m.comap g] := by
  have hle : m.comap g ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hg.comap_le
  let : MeasurableSpace Y := mY
  have hi : Integrable (fun ω => f (g ω)) μ := hf.comp_aemeasurable hg.aemeasurable
  have hc : Integrable (fun ω => (@Measure.map Ω Y mΩ mY g μ)[f | m] (g ω)) μ :=
    integrable_condExp.comp_aemeasurable hg.aemeasurable
  apply ae_eq_condExp_of_forall_setIntegral_eq hle hi (fun _ _ _ => hc.integrableOn)
  · rintro _ ⟨s, hs, rfl⟩ _
    rw [← setIntegral_map (hm _ hs) integrable_condExp.aestronglyMeasurable hg.aemeasurable,
      setIntegral_condExp hm hf hs,
      setIntegral_map (hm _ hs) hf.aestronglyMeasurable hg.aemeasurable]
  · have hgm : @Measurable Ω Y (m.comap g) m g := Measurable.of_comap_le le_rfl
    have hsm : StronglyMeasurable[m] ((@Measure.map Ω Y mΩ mY g μ)[f | m]) :=
      stronglyMeasurable_condExp
    exact (hsm.comp_measurable hgm).aestronglyMeasurable

omit [IsFiniteMeasure μ] in
/-- Nonnegative conditional expectation also commutes with a measurable
observation, assuming only sigma-finite conditioning of the image law and
without a finite expectation hypothesis. -/
theorem condLExp_map_comp {g : Ω → Y} (hg : Measurable g)
    {m : MeasurableSpace Y} (hm : m ≤ mY)
    [SigmaFinite ((@Measure.map Ω Y mΩ mY g μ).trim hm)]
    {f : Y → ℝ≥0∞} (hf : Measurable[mY] f) :
    (fun ω => (@Measure.map Ω Y mΩ mY g μ)⁻[f | m] (g ω)) =ᵐ[μ]
      μ⁻[(fun ω => f (g ω)) | m.comap g] := by
  have hle : m.comap g ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hg.comap_le
  let : MeasurableSpace Y := mY
  have hgm : @Measurable Ω Y (m.comap g) m g := Measurable.of_comap_le le_rfl
  have hmap : @Measure.map Ω Y (m.comap g) m g (μ.trim hle) =
      (@Measure.map Ω Y mΩ mY g μ).trim hm := by
    apply @Measure.ext Y m
    intro A hA
    rw [@Measure.map_apply Ω Y (m.comap g) m (μ.trim hle) g hgm A hA,
      trim_measurableSet_eq hle (show MeasurableSet[m.comap g] (g ⁻¹' A) from ⟨A,hA,rfl⟩),
      trim_measurableSet_eq hm hA, Measure.map_apply hg (hm _ hA)]
  have hσ : SigmaFinite (@Measure.map Ω Y (m.comap g) m g (μ.trim hle)) := by
    rw [hmap]
    infer_instance
  have hgmAE := @Measurable.aemeasurable Ω Y (m.comap g) m g (μ.trim hle) hgm
  have : SigmaFinite (μ.trim hle) :=
    @SigmaFinite.of_map Ω Y (m.comap g) m (μ.trim hle) g hgmAE hσ
  apply ae_eq_condLExp hle μ (fun ω => f (g ω))
    ((measurable_condLExp m (@Measure.map Ω Y mΩ mY g μ) f).comp hgm)
  rintro _ ⟨s, hs, rfl⟩
  change (∫⁻ ω in g ⁻¹' s, (@Measure.map Ω Y mΩ mY g μ)⁻[f | m] (g ω) ∂μ) =
    ∫⁻ ω in g ⁻¹' s, f (g ω) ∂μ
  rw [← setLIntegral_map (hm _ hs) (measurable_condLExp' m _ f) hg,
    setLIntegral_condLExp hm _ f hs, setLIntegral_map (hm _ hs) hf hg]

end MeasureTheory
