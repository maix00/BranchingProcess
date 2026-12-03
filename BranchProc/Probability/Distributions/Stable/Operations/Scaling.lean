/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Basic
import BranchProc.Probability.Distributions.Scaling

namespace BranchProc

/-!
# Nonzero rescaling of stable laws

## Public declarations

* `IsAlphaStable.map_mul`: if `μ` is α-stable, then the law of `rX` is
  α-stable for every `r ≠ 0`, with the affine shift scaled by `r`.
* `IsStrictlyAlphaStable.map_mul`: the same nonzero rescaling preserves strict
  α-stability, with no added location shift. Reflection is the case `r = -1`.

For every `r\ne0`, pushforward under multiplication by `r` preserves both
stability classes; for the affine class the location parameter is multiplied
by `r`:

\[
\mu\text{ is }\alpha\text{-stable}
\Longrightarrow (x\mapsto rx)_\#\mu\text{ is }\alpha\text{-stable},
\qquad
\mu\text{ is strictly }\alpha\text{-stable}
\Longrightarrow (x\mapsto rx)_\#\mu\text{ is strictly }\alpha\text{-stable}.
\]
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

set_option linter.style.haveILetI false in
/-- A nonzero spatial rescaling preserves stability and multiplies its
affine shift by the same factor. -/
theorem IsAlphaStable.map_mul
    {α : ℝ} {μ : Measure ℝ} (h : IsAlphaStable α μ)
    (r : ℝ) (hr : r ≠ 0) : IsAlphaStable α (μ.map fun x => r * x) := by
  let f : ℝ → ℝ := fun x => r * x
  let g : ℝ → ℝ := fun x => r⁻¹ * x
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  letI : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hμ' : IsProbabilityMeasure (μ.map f) := by infer_instance
  refine ⟨h.1, h.2.1, hμ', ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hleft : μ = (μ.map f).map g := by
      have hcomp : g ∘ f = id := by
        funext x
        change r⁻¹ * (r * x) = x
        rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      rw [Measure.map_map hg hf, hcomp]
      simp
    have hright : (μ.map f).map g = Measure.dirac (g y) := by
      rw [hy, Measure.map_dirac' hg]
    exact h.nondegenerate ⟨g y, hleft.trans hright⟩
  · intro a b ha hb
    obtain ⟨shift, hstable⟩ := h.2.2.2.2 a b ha hb
    refine ⟨r * shift, ?_⟩
    calc
      ((μ.map f).prod (μ.map f)).map (weightedSum a b) =
          ((μ.prod μ).map (weightedSum a b)).map f := by
        rw [Measure.map_prod_map μ μ hf hf]
        rw [Measure.map_map (measurable_weightedSum a b) (hf.prodMap hf)]
        rw [Measure.map_map hf (measurable_weightedSum a b)]
        apply Measure.map_congr
        filter_upwards [] with p
        simp [weightedSum, f]
        ring
      _ = (μ.map (affine (alphaStableScale α a b) shift)).map f := by
        rw [hstable]
      _ = (μ.map f).map (affine (alphaStableScale α a b) (r * shift)) := by
        rw [Measure.map_map hf (measurable_affine _ _),
          Measure.map_map (measurable_affine _ _) hf]
        apply Measure.map_congr
        filter_upwards [] with x
        simp [f, affine]
        ring

set_option linter.style.haveILetI false in
/-- Nonzero spatial scaling preserves strict stability, with the same
strict-stability convention and no added location shift. -/
theorem IsStrictlyAlphaStable.map_mul
    {α : ℝ} {μ : Measure ℝ} (h : IsStrictlyAlphaStable α μ)
    (r : ℝ) (hr : r ≠ 0) :
    IsStrictlyAlphaStable α (μ.map fun x => r * x) := by
  let f : ℝ → ℝ := fun x => r * x
  let g : ℝ → ℝ := fun x => r⁻¹ * x
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  letI : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hμ' : IsProbabilityMeasure (μ.map f) := by infer_instance
  refine ⟨h.1, h.2.1, hμ', ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hleft : μ = (μ.map f).map g := by
      have hcomp : g ∘ f = id := by
        funext x
        change r⁻¹ * (r * x) = x
        rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      rw [Measure.map_map hg hf, hcomp]
      simp
    have hright : (μ.map f).map g = Measure.dirac (g y) := by
      rw [hy, Measure.map_dirac' hg]
    exact h.nondegenerate ⟨g y, hleft.trans hright⟩
  · intro a b ha hb
    calc
      ((μ.map f).prod (μ.map f)).map (weightedSum a b) =
          ((μ.prod μ).map (weightedSum a b)).map f := by
        rw [Measure.map_prod_map μ μ hf hf]
        rw [Measure.map_map (measurable_weightedSum a b) (hf.prodMap hf)]
        rw [Measure.map_map hf (measurable_weightedSum a b)]
        apply Measure.map_congr
        filter_upwards [] with p
        simp [weightedSum, f]
        ring
      _ = (μ.map fun x => alphaStableScale α a b * x).map f := by
        rw [h.2.2.2.2 a b ha hb]
      _ = (μ.map f).map fun x => alphaStableScale α a b * x := by
        rw [Measure.map_map hf (by fun_prop), Measure.map_map (by fun_prop) hf]
        apply Measure.map_congr
        filter_upwards [] with x
        simp [f]
        ring

end ProbabilityTheory

end
