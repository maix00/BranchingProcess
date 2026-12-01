/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional expectation under a measurable observation

## Public declarations

* `MeasureTheory.condExp_map_comp` identifies conditional expectation under
  an observation's image law with conditional expectation on its pulled-back
  information. The observation need not be injective or surjective.

The proof uses native conditional-expectation uniqueness and image-law set
integrals. It changes the realization of a law, not the probabilistic model.
-/

@[expose] public section
namespace MeasureTheory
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

end MeasureTheory
