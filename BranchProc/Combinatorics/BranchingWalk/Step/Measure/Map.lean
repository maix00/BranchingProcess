/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Combinatorics.BranchingWalk.Step.Map
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.ExponentialWeight
namespace BranchProc
/-!
# Exponential weights under measurable interpretation of child marks

## Public declarations

In `Combinatorics.Branching`:

* `Step.potentialValue'_map`: the optional scalar reading of map(f,ξ) is
  the original reading through the potential φ∘f, including absent slots.
* `realizedPotentialWeight_map`: present-slot exponential weights agree.
* `totalPotentialWeight_map`: `W_φ(θ,map(f,ξ))=W_(φ∘f)(θ,ξ)` for arbitrary
  slot types, without summability or probability assumptions.

This is functorial interpretation of the existing optional-slot step, not a
second family representation. It supplies the ordinary state-kernel adapter
in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 3.4, pp.10–11.
-/
@[expose] public section
namespace Combinatorics.Branching
open _root_.MeasureTheory
open scoped _root_.ENNReal
theorem Step.potentialValue'_map {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (φ : Potential Y) (f : X → Y) (hf : Measurable f) (ξ : Step ι X) (i : ι) :
    (ξ.map f).potentialValue' φ i = ξ.potentialValue' (φ.comp f hf) i := by
  cases hi : ξ i <;> simp [Step.potentialValue', Step.potentialAt?, Step.map, hi, Potential.comp_apply]

theorem realizedPotentialWeight_map {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (φ : Potential Y) (f : X → Y) (hf : Measurable f) (θ : ℝ) (ξ : Step ι X) (i : ι) :
    realizedPotentialWeight φ θ (ξ.map f) i = realizedPotentialWeight (φ.comp f hf) θ ξ i := by
  cases hi : ξ i <;> simp [realizedPotentialWeight, survive, Step.map, hi,
    Step.potentialValue', Step.potentialAt?, Potential.comp_apply]

theorem totalPotentialWeight_map {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (φ : Potential Y) (f : X → Y) (hf : Measurable f) (θ : ℝ) (ξ : Step ι X) :
    totalPotentialWeight φ θ (ξ.map f) = totalPotentialWeight (φ.comp f hf) θ ξ := by
  simp only [totalPotentialWeight, realizedPotentialWeight_map φ f hf]

end Combinatorics.Branching
end
