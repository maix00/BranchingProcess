/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace BranchProc
/-!
# A bounded entrance window for a real observation and mark

## Public declarations

* `MeasureTheory.Measure.exists_negativeWindow_with_bounded_mark`:
  if ν{X<0}>0 for a measure on ℝ×ℝ, then there exist 0<x<y and A>0
  such that ν{−y≤X≤−x, B≤A}>0. The coordinates need not be independent.

An open rectangle around a support point of {X<0} suffices. No probability
normalization or moment condition is needed. This is the marked entrance
window in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.10, in reflected coordinates.
-/
@[expose] public section
namespace MeasureTheory
open _root_.MeasureTheory

/-- A negative real observation with positive mass can be confined away
from zero and infinity while simultaneously bounding its correlated mark. -/
theorem Measure.exists_negativeWindow_with_bounded_mark (ν : Measure (ℝ × ℝ))
    (hneg : 0 < ν {z | z.1 < 0}) :
    ∃ x y A : ℝ, 0 < x ∧ x < y ∧ 0 < A ∧
      0 < ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} := by
  obtain ⟨z, hz, hs⟩ := ν.nonempty_inter_support_of_pos hneg
  change z.1 < 0 at hz
  let x := -z.1/2
  let y := -z.1+1
  let A := |z.2|+1
  have hx : 0 < x := by dsimp [x]; linarith
  have hxy : x < y := by dsimp [x,y]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hin : z ∈ Set.Ioo (-y) (-x) ×ˢ Set.Iio A := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change -y < z.1
      dsimp [y]; linarith
    · change z.1 < -x
      dsimp [x]; linarith
    · change z.2 < A
      dsimp [A]; linarith [le_abs_self z.2]
  have hmass : 0 < ν (Set.Ioo (-y) (-x) ×ˢ Set.Iio A) :=
    (Measure.mem_support_iff_forall z).mp hs _
      ((isOpen_Ioo.prod isOpen_Iio).mem_nhds hin)
  refine ⟨x,y,A,hx,hxy,hA,hmass.trans_le (measure_mono ?_)⟩
  intro w hw
  exact ⟨⟨hw.1.1.le,hw.1.2.le⟩,hw.2.le⟩
end MeasureTheory
end
