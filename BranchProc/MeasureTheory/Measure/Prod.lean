/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Measure.Prod

namespace BranchProc

/-!
# Joint observations of product measures

## Public declarations

- `Measure.map_prod_pair_eq_of_ae_map_eq`: if measurable observations of two
  noise spaces have the same law for ρ-a.e. parameter, their joint laws with
  that parameter agree under the corresponding product measures. The parameter
  measure ρ is arbitrary; only the two noise measures are s-finite.
-/

@[expose] public section

namespace MeasureTheory.Measure
open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-- Equality of conditional observation laws gives equality jointly with the
parameter. No regular conditional distribution or finiteness of ρ is needed. -/
theorem map_prod_pair_eq_of_ae_map_eq
    {S A B T : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace T]
    (ρ : Measure S) (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (f : S × A → T) (g : S × B → T) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ s ∂ρ, μ.map (fun a => f (s, a)) = ν.map (fun b => g (s, b))) :
    (ρ.prod μ).map (fun x => (x.1, f x)) = (ρ.prod ν).map (fun x => (x.1, g x)) := by
  have hfp : Measurable (fun x : S × A => (x.1, f x)) := measurable_fst.prodMk hf
  have hgp : Measurable (fun x : S × B => (x.1, g x)) := measurable_fst.prodMk hg
  ext E hE
  rw [map_apply hfp hE, map_apply hgp hE, prod_apply (hfp hE), prod_apply (hgp hE)]
  apply lintegral_congr_ae
  filter_upwards [h] with s hs
  have hsection := hE.preimage (measurable_prodMk_left (x := s))
  have heval := congrArg (fun η : Measure T => η (Prod.mk s ⁻¹' E)) hs
  have hfs : Measurable (fun a : A => f (s, a)) := hf.comp measurable_prodMk_left
  have hgs : Measurable (fun b : B => g (s, b)) := hg.comp measurable_prodMk_left
  rw [map_apply hfs hsection, map_apply hgs hsection] at heval
  exact heval

end MeasureTheory.Measure
