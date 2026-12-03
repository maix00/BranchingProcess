/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

namespace BranchProc

/-!
# Independence under a realization of a probability law

## Public declarations

- `BranchProc.ProbabilityTheory.HasLaw.iIndepFun_iff`: if `Y` has law `Q` under `P`,
  a family of measurable observations `fᵢ` is independent under `Q` exactly
  when `fᵢ ∘ Y` is independent under `P`. The index family is arbitrary;
  no countability, topology, injectivity or measurable inverse is needed.

This is native finite-event factorization transported using `HasLaw.measure_eq`.
It does not introduce an alternative law or independence predicate.
-/

@[expose] public section

open _root_.MeasureTheory _root_.Set

namespace ProbabilityTheory.HasLaw
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasLaw

/-- Independence of measurable observations depends only on the law of the
object they observe. The realization itself need only be a.e. measurable. -/
theorem iIndepFun_iff
    {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    {P : Measure Ω} {Q : Measure S} {Y : Ω → S} (hY : HasLaw Y Q P)
    (f : ∀ i, S → E i) (hf : ∀ i, Measurable (f i)) :
    iIndepFun f Q ↔ iIndepFun (fun i => f i ∘ Y) P := by
  have heq (A : Finset I) (sets : ∀ i, Set (E i))
      (hm : ∀ i ∈ A, MeasurableSet (sets i)) :
      Q (⋂ i ∈ A, f i ⁻¹' sets i) = ∏ i ∈ A, Q (f i ⁻¹' sets i) ↔
      P (⋂ i ∈ A, (f i ∘ Y) ⁻¹' sets i) =
        ∏ i ∈ A, P ((f i ∘ Y) ⁻¹' sets i) := by
    have hj : MeasurableSet (⋂ i ∈ A, f i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet A) fun i hi =>
        (hm i hi).preimage (hf i)
    have hjoint := hY.measure_eq hj
    change P (Y ⁻¹' (⋂ i ∈ A, f i ⁻¹' sets i)) =
      Q (⋂ i ∈ A, f i ⁻¹' sets i) at hjoint
    have hpre : Y ⁻¹' (⋂ i ∈ A, f i ⁻¹' sets i) =
        ⋂ i ∈ A, (f i ∘ Y) ⁻¹' sets i := by ext ω; simp
    rw [hpre] at hjoint
    have hp : (∏ i ∈ A, Q (f i ⁻¹' sets i)) =
        ∏ i ∈ A, P ((f i ∘ Y) ⁻¹' sets i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (hY.measure_eq ((hm i hi).preimage (hf i))).symm
    rw [← hjoint, hp]
  constructor
  · intro h
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
    intro A sets hm
    exact (heq A sets hm).1 (h.measure_inter_preimage_eq_mul A hm)
  · intro h
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
    intro A sets hm
    exact (heq A sets hm).2 (h.measure_inter_preimage_eq_mul A hm)

end ProbabilityTheory.HasLaw

end
