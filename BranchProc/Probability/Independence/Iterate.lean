/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import BranchProc.Probability.Independence.FiniteFamily
import Mathlib.Data.Fin.Rev

namespace BranchProc
/-!
# Independent marks extracted by a stationary regeneration map

## Public declarations

In `BranchProc.ProbabilityTheory`:
* `iIndepFun_iterate_of_indepFun` proves mutual independence of
  (mark ∘ shift^[k])_k if shift preserves P and mark is independent of
  the entire state shift. It does not assume independent shifted states.
* `identDistrib_iterate` identifies each mark ∘ shift^[k] with mark under
  any measure preserved by shift.

The regeneration application can use a finite stopping shift, with mark
measurable at its stopping time. The result itself needs only native
measurability, independence and a measure-preserving map.
-/
@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory
variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]

private theorem finite_independent_comp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {shift : Ω → Ω} (hs : MeasurePreserving shift μ μ) {n : ℕ}
    {f : Fin n → Ω → M} (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f μ) :
    iIndepFun (fun i ω => f i (shift ω)) μ := by
  change iIndepFun (fun i => f i ∘ shift) μ
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hf i).comp hs.measurable).aemeasurable)).mpr
  have hmap (g : Ω → M) (hg : Measurable g) :
      μ.map (fun ω => g (shift ω)) = μ.map g := by
    change μ.map (g ∘ shift) = μ.map g
    rw [← Measure.map_map hg hs.measurable,hs.map_eq]
  have hjoint : μ.map (fun ω i => f i (shift ω)) = μ.map (fun ω i => f i ω) := by
    change μ.map ((fun ω i => f i ω) ∘ shift) = _
    rw [← Measure.map_map (Measurable.of_eval hf) hs.measurable,hs.map_eq]
  change μ.map (fun ω i => f i (shift ω)) =
    Measure.pi (fun i => μ.map (fun ω => f i (shift ω)))
  rw [hjoint]
  simp_rw [hmap _ (hf _)]
  exact hi.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)

/-- Repeated stationary extraction gives a mutually independent family of
marks; independence of the overlapping successive states is not required. -/
theorem iIndepFun_iterate_of_indepFun
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (shift : Ω → Ω) (hs : MeasurePreserving shift μ μ)
    (mark : Ω → M) (hm : Measurable mark) (hi : IndepFun mark shift μ) :
    iIndepFun (fun k ω => mark (shift^[k] ω)) μ := by
  have hfinite : ∀ n, iIndepFun (fun i : Fin n => fun ω => mark (shift^[i.val] ω)) μ := by
    intro n
    have hreverse : ∀ n, iIndepFun
        (fun i : Fin n => fun ω => mark (shift^[i.rev.val] ω)) μ := by
      intro n
      induction n with
      | zero =>
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets hsets
        have hz : S = ∅ := Finset.eq_empty_of_isEmpty S
        simp [hz]
      | succ n ih =>
        apply BranchProc.ProbabilityTheory.iIndepFun.finSucc
        · intro i
          exact (hm.comp ((hs.iterate i.rev.val).measurable)).aemeasurable
        · have hprev := finite_independent_comp hs
            (fun i : Fin n => hm.comp ((hs.iterate i.rev.val).measurable)) ih
          convert hprev using 1
          funext i ω
          simp [Fin.rev_castSucc,Function.iterate_succ_apply]
        · have hfuture : Measurable (fun ω (i : Fin n) => mark (shift^[i.rev.val] ω)) :=
            Measurable.of_eval fun i => hm.comp ((hs.iterate i.rev.val).measurable)
          have h := (hi.comp measurable_id hfuture).symm
          convert h using 1
          · funext ω i
            simp [Fin.rev_castSucc,Function.iterate_succ_apply]
          · funext ω
            simp
    have h := (hreverse n).precomp (g := Fin.rev) (by
      intro i j hij
      simpa using congrArg Fin.rev hij)
    simpa only [Fin.rev_rev] using h
  apply iIndepFun_iff_finset.mpr
  intro S
  let embed (i : S) : Fin (S.sup id + 1) :=
    ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hinj : Function.Injective embed := by
    intro i j hij
    apply Subtype.ext
    exact congrArg Fin.val hij
  exact (hfinite (S.sup id+1)).precomp (g := embed) hinj

/-- Every iterated observation has the same law under a preserved measure. -/
theorem identDistrib_iterate (μ : Measure Ω)
    (shift : Ω → Ω) (hs : MeasurePreserving shift μ μ)
    (mark : Ω → M) (hm : Measurable mark) (k : ℕ) :
    IdentDistrib (fun ω => mark (shift^[k] ω)) mark μ μ := by
  refine ⟨(hm.comp (hs.iterate k).measurable).aemeasurable,hm.aemeasurable,?_⟩
  change μ.map (mark ∘ shift^[k]) = μ.map mark
  rw [← Measure.map_map hm (hs.iterate k).measurable,(hs.iterate k).map_eq]
end ProbabilityTheory
end
