/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.ByPotential
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.ExponentialWeight

namespace BranchProc

/-!
# Affine changes of a scalar observation

## Public declarations

- `BranchProc.Combinatorics.Branching.Potential.affine` defines `x ↦ a * φ(x) + b`
  without changing the marks.
  `BranchProc.Combinatorics.Branching.Potential.affine_apply` gives this identity.
- `BranchProc.Combinatorics.Branching.Step.IsOrderedBy.affine` states that an
  existing ordered optional-slot step remains ordered under this potential
  when `a ≥ 0`; absence and multiplicities are unchanged.
- `BranchProc.Combinatorics.Branching.realizedPotentialWeight_affine` and
  `BranchProc.Combinatorics.Branching.totalPotentialWeight_affine` give the
  one-child and whole-family identity `W_(aφ+b)(θ) = exp(θb) W_φ(θa)`,
  also for infinite families and infinite total weight.
-/

@[expose] public section

namespace Combinatorics.Branching

/-- An affine change of the scalar observation; it does not change child marks. -/
def Potential.affine {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (a b : ℝ) : Potential X where
  toFun := fun x => a * φ x + b
  measurable_toFun := (measurable_const.mul φ.measurable_toFun).add measurable_const

@[simp] theorem Potential.affine_apply {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (a b : ℝ) (x : X) : φ.affine a b x = a * φ x + b := rfl

/-- A nonnegative affine change preserves the existing ordered enumeration. -/
theorem Step.IsOrderedBy.affine {ι X : Type*} [LT ι] [MeasurableSpace X]
    {φ : Potential X} {ξ : Step ι X} (h : ξ.IsOrderedBy φ)
    (a b : ℝ) (ha : 0 ≤ a) : ξ.IsOrderedBy (φ.affine a b) := by
  refine ⟨?_, ?_⟩
  · intro i j hij hi
    have hi' : ξ.map φ i = none := by
      simpa only [Step.map_apply, Option.map_eq_none_iff] using hi
    have hj := h.1 i j hij hi'
    simpa only [Step.map_apply, Option.map_eq_none_iff] using hj
  · apply (siblingRel_optionMap_iff (fun x y => φ.affine a b x ≤ φ.affine a b y)
      (· ≤ ·) (φ.affine a b) (fun _ _ => Iff.rfl) ξ).2
    have hh := (siblingRel_optionMap_iff (fun x y => φ x ≤ φ y) (· ≤ ·) φ
      (fun _ _ => Iff.rfl) ξ).1 h.2
    intro i j x y hij hx hy
    simpa only [Potential.affine_apply, add_comm] using
      add_le_add_right (mul_le_mul_of_nonneg_left (hh i j x y hij hx hy) ha) b

/-- Affine re-observation factors out the same constant at every present child. -/
theorem realizedPotentialWeight_affine {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (a b θ : ℝ) (ξ : Step ι X) (i : ι) :
    realizedPotentialWeight (φ.affine a b) θ ξ i =
      ENNReal.ofReal (Real.exp (θ * b)) * realizedPotentialWeight φ (θ * a) ξ i := by
  classical
  by_cases hi : survive ξ i
  · obtain ⟨x, hx⟩ := hi
    have hi : survive ξ i := ⟨x, hx⟩
    simp only [realizedPotentialWeight, hi, ↓reduceIte, Step.potentialValue',
      Step.potentialAt?, hx, Option.map_some, Option.getD_some, Potential.affine_apply]
    rw [show θ * (a * φ x + b) = θ * b + (θ * a) * φ x by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · simp [realizedPotentialWeight, hi]

/-- The total exponential weight identity does not require summability. -/
theorem totalPotentialWeight_affine {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (a b θ : ℝ) (ξ : Step ι X) :
    totalPotentialWeight (φ.affine a b) θ ξ =
      ENNReal.ofReal (Real.exp (θ * b)) * totalPotentialWeight φ (θ * a) ξ := by
  simp only [totalPotentialWeight, realizedPotentialWeight_affine]
  exact ENNReal.tsum_mul_left

end Combinatorics.Branching

end
