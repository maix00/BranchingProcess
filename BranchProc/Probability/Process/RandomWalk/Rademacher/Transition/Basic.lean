/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace BranchProc

/-!
# The analytic one-step transition of the Rademacher walk

## Public declarations

For a function $f:\mathbb R\to\mathbb R$, its one-step average is
$Af(x)=\frac{f(x-1)+f(x+1)}2$. The public declarations are:

- `BranchProc.ProbabilityTheory.RandomWalk.Rademacher.symmetricStep` defines $A$;
  `symmetricStep_sine` proves
  $A(\sin(\omega\,\cdot))(x)=\cos(\omega)\sin(\omega x)$.
- `BranchProc.ProbabilityTheory.RandomWalk.Rademacher.dirichletSine` defines
  $\phi_L(x)=\sin(\pi x/L)$. Theorems `dirichletSine_zero`,
  `dirichletSine_right`, and `dirichletSine_pos` give its boundary values
  and positivity on $0<x<L$.
- `symmetricStep_dirichletSine` and
  `iterate_symmetricStep_dirichletSine` prove
  $A\phi_L=\cos(\pi/L)\phi_L$ and
  $A^n\phi_L=\cos^n(\pi/L)\phi_L$.
-/

@[expose] public section

namespace ProbabilityTheory.RandomWalk.Rademacher

/-- The one-step averaging operator of the symmetric Rademacher walk. -/
noncomputable def symmetricStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x - 1) + f (x + 1)) / 2

/-- A sine wave is an eigenfunction of the symmetric averaging operator. -/
theorem symmetricStep_sine (frequency x : ℝ) :
    symmetricStep (fun y => Real.sin (frequency * y)) x =
      Real.cos frequency * Real.sin (frequency * x) := by
  rw [symmetricStep]
  rw [show frequency * (x - 1) = frequency * x - frequency by ring,
    show frequency * (x + 1) = frequency * x + frequency by ring]
  rw [Real.sin_sub, Real.sin_add]
  ring

/-- The Dirichlet sine profile for an interval of real length `length`. -/
noncomputable def dirichletSine (length x : ℝ) : ℝ :=
  Real.sin ((Real.pi / length) * x)

@[simp]
theorem dirichletSine_zero (length : ℝ) :
    dirichletSine length 0 = 0 := by
  simp [dirichletSine]

@[simp]
theorem dirichletSine_right (length : ℝ) (hlength : length ≠ 0) :
    dirichletSine length length = 0 := by
  simp [dirichletSine, hlength]

/-- The Dirichlet sine profile is strictly positive inside a positive
interval. -/
theorem dirichletSine_pos {length x : ℝ} (hlength : 0 < length)
    (hx : x ∈ Set.Ioo 0 length) :
    0 < dirichletSine length x := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (div_pos Real.pi_pos hlength) hx.1
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hlength]
    nlinarith [Real.pi_pos, hx.2]

/-- The sine ground state has eigenvalue `cos (π / length)`. -/
theorem symmetricStep_dirichletSine (length x : ℝ) :
    symmetricStep (dirichletSine length) x =
      Real.cos (Real.pi / length) * dirichletSine length x := by
  change symmetricStep (fun y => Real.sin ((Real.pi / length) * y)) x = _
  exact symmetricStep_sine (Real.pi / length) x

/-- Iterating the symmetric averaging operator raises the sine eigenvalue to
the corresponding power. -/
theorem iterate_symmetricStep_dirichletSine (length : ℝ) (n : ℕ) :
    (symmetricStep^[n]) (dirichletSine length) =
      fun x => Real.cos (Real.pi / length) ^ n * dirichletSine length x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp only [symmetricStep, dirichletSine]
      rw [show (Real.pi / length) * (x - 1) =
          (Real.pi / length) * x - Real.pi / length by ring,
        show (Real.pi / length) * (x + 1) =
          (Real.pi / length) * x + Real.pi / length by ring]
      rw [Real.sin_sub, Real.sin_add]
      ring

end ProbabilityTheory.RandomWalk.Rademacher
