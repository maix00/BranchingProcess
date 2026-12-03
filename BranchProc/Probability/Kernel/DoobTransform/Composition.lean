/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.DoobTransform.Basic
public import BranchProc.Probability.Kernel.Composition.Pow

namespace BranchProc

/-!
# Composition and iteration of Doob transforms

## Public declarations

* `BranchProc.ProbabilityTheory.Kernel.doobTransform_comp`: for a finite positive
  measurable weight, `Lʰ ∘ Kʰ = (L ∘ K)ʰ`.
* `BranchProc.ProbabilityTheory.Kernel.doobTransform_pow`: native kernel powers
  satisfy `(Kʰ)^n = (K^n)ʰ`.

The proof cancels the intermediate weight in the iterated integral.
This is the iterated form of Zhan Shi, *Branching Random Walks*, LNM 2151
(2015), Chapter 4, §4.2, (4.4), DOI 10.1007/978-3-319-25372-5.
Composition and powers are Mathlib's native kernel operations.
-/

@[expose] public section

namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel

open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.ProbabilityTheory

variable {S : Type*} [MeasurableSpace S]

/-- Finite positive weights cancel at an intermediate transition. -/
theorem doobTransform_comp (K L : Kernel S S) [IsSFiniteKernel K] [IsSFiniteKernel L]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (hzero : ∀ x, h x ≠ 0) (htop : ∀ x, h x ≠ ∞) :
    doobTransform L h ∘ₖ doobTransform K h = doobTransform (L ∘ₖ K) h := by
  apply Kernel.ext_fun
  intro x f hf
  rw [lintegral_comp _ _ _ hf,
    lintegral_doobTransform K hh hf.lintegral_kernel]
  simp_rw [lintegral_doobTransform L hh hf]
  have hcancel : ∀ y,
      h y * ((∫⁻ z, h z * f z ∂L y) / h y) =
        ∫⁻ z, h z * f z ∂L y := by
    intro y
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel (hzero y) (htop y), mul_one]
  simp_rw [hcancel]
  rw [lintegral_doobTransform (L ∘ₖ K) hh hf]
  congr 1
  exact (lintegral_comp L K x (hh.mul hf)).symm

/-- Doob transformation commutes with native finite kernel powers. -/
theorem doobTransform_pow (K : Kernel S S) [IsSFiniteKernel K]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (hzero : ∀ x, h x ≠ 0) (htop : ∀ x, h x ≠ ∞) (n : ℕ) :
    doobTransform K h ^ n = doobTransform (K ^ n) h := by
  induction n with
  | zero =>
    apply Kernel.ext_fun
    intro x f hf
    change (∫⁻ y, f y ∂Kernel.id x) = _
    rw [lintegral_doobTransform _ hh hf]
    change (∫⁻ y, f y ∂Kernel.id x) = (∫⁻ y, h y * f y ∂Kernel.id x) / h x
    rw [Kernel.id_apply, lintegral_dirac' _ hf]
    change f x = (∫⁻ y, (h * f) y ∂Measure.dirac x) / h x
    rw [lintegral_dirac' _ (hh.mul hf)]
    change f x = h x * f x / h x
    rw [div_eq_mul_inv, mul_comm (h x), mul_assoc,
      ENNReal.mul_inv_cancel (hzero x) (htop x), mul_one]
  | succ n ih =>
    rw [pow_succ, ih]
    change doobTransform (K ^ n) h ∘ₖ doobTransform K h =
      doobTransform ((K ^ n) ∘ₖ K) h
    exact doobTransform_comp K (K ^ n) hh hzero htop

end ProbabilityTheory.Kernel

end
