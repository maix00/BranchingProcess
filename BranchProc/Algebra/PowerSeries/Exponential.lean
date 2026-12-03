/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Algebra.Rat

namespace BranchProc

/-!
# Formal exponential from a logarithmic derivative

## Public declarations

- `BranchProc.PowerSeries.eq_of_derivative_eq_mul`: over an additively torsion-free
  commutative semiring, solutions
  of $f'=fh$ with the same constant coefficient are equal.
- `BranchProc.PowerSeries.eq_exp_subst_of_derivative_eq_mul`: if $H(0)=0$, $f(0)=1$
  and $f'=fH'$, then $f=\exp(H)$, using native formal substitution.

- `BranchProc.PowerSeries.mk_eq_exp_subst_of_convolution`: over a characteristic-zero
  field, $q_0=1$ and $(n+1)q_{n+1}=\sum_{i=0}^n q_i p_{n+1-i}$
  imply $\sum q_nX^n=\exp(\sum_{n\ge1}p_nX^n/n)$.

These are formal power-series statements; no analytic evaluation or
convergence radius is asserted.
-/

@[expose] public section

namespace PowerSeries
open _root_.PowerSeries

/-- Uniqueness for a first-order formal linear differential equation. -/
theorem eq_of_derivative_eq_mul {A : Type*} [CommSemiring A] [HasUniqueDiv A]
    {f g h : PowerSeries A}
    (hf : derivative f = f * h) (hg : derivative g = g * h)
    (hc : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hm : coeff n (f * h) = coeff n (g * h) := by
        simp only [coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [ih p.1 (by have := Finset.mem_antidiagonal.mp hp; omega)]
      have he := (congrArg (coeff n) hf).trans (hm.trans (congrArg (coeff n) hg).symm)
      simp only [coeff_derivative] at he
      rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, mul_comm, ← nsmul_eq_mul] at he
      exact (smul_right_inj (Nat.succ_ne_zero n)).mp he

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Solve a formal logarithmic-derivative equation by native exponential substitution. -/
theorem eq_exp_subst_of_derivative_eq_mul {f H : PowerSeries A}
    (hH : constantCoeff H = 0) (hf : constantCoeff f = 1)
    (hd : derivative f = f * derivative H) : f = (exp A).subst H := by
  let : HasUniqueDiv A := .of_module_rat A
  apply eq_of_derivative_eq_mul hd
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' hH), derivative_exp]
  · have he : constantCoeff ((exp A).subst H) = 1 := by
      rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hH,
        constantCoeff_exp, map_one]
    exact hf.trans he.symm

/-- A convolution recurrence determines the ordinary generating function as a
formal exponential. No bounds or convergence assumptions on the coefficients are needed. -/
theorem mk_eq_exp_subst_of_convolution {K : Type*} [Field K] [CharZero K]
    (q p : ℕ → K) (hq : q 0 = 1)
    (hrec : ∀ n, q (n + 1) * (n + 1 : K) =
      ∑ i ∈ Finset.antidiagonal n, q i.1 * p (i.2 + 1)) :
    mk q = (exp K).subst (mk fun n ↦ if n = 0 then 0 else p n / (n : K)) := by
  let H : PowerSeries K := mk fun n ↦ if n = 0 then 0 else p n / (n : K)
  have hH : constantCoeff H = 0 := by simp [H, ← coeff_zero_eq_constantCoeff_apply]
  have hD : derivative H = mk (fun n ↦ p (n + 1)) := by
    ext n
    simp only [coeff_derivative, H, coeff_mk, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [← Nat.cast_add_one]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  apply eq_exp_subst_of_derivative_eq_mul hH
  · simpa [← coeff_zero_eq_constantCoeff_apply] using hq
  · rw [hD]
    ext n
    simpa only [coeff_derivative, coeff_mk, coeff_mul] using hrec n

end PowerSeries

end
