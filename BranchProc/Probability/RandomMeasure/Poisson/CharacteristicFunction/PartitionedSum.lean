/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.RandomMeasure.Poisson.CharacteristicFunction.Piece
import Mathlib.Probability.Independence.CharacteristicFunction

namespace BranchProc

/-!
# Characteristic function of finite Poisson partition sums

## Public declarations

- `BranchProc.ProbabilityTheory.IsPoissonPointFamily.charFun_prefixPieceSum_eq_exp_setIntegrals`: for a
  Poisson point family with intensity `m` and measurable `f : E → ℝ`,
  `charFun (P.map (∑ k ∈ range (n + 1), pieceSum K X f k)) ξ` equals
  `exp (∑ k ∈ range (n + 1), ∫ x in prmPiece m k,
  (exp (i ξ f x) - 1) ∂m)`.

The proof multiplies the independent single-piece characteristic functions
across a finite prefix of the canonical σ-finite partition.

Write `S_n(\omega)=\sum_{k=0}^{n}\operatorname{pieceSum}(K,X,f,k,\omega)` for
the sum over the first `n+1` partition pieces. Its characteristic function is

\[
\operatorname{charFun}\bigl(P.\mathrm{map}(S_n),\xi\bigr)
=\exp\!\left(\sum_{k=0}^{n}\int_{\operatorname{prmPiece}(m,k)}
  \bigl(e^{i\xi f(x)}-1\bigr)\,m(dx)\right).
\]
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.Complex

/-- A finite-intensity Poisson piece contributes the integral of `w - 1`
against the original intensity. This also covers zero-mass pieces, whose
normalized law is an arbitrary Dirac probability measure. -/
private theorem pieceExponent_eq_integral
    {E : Type} [MeasurableSpace E]
    {m : Measure E} [SigmaFinite m] [Nonempty E]
    (k : ℕ) {w : E → ℂ} (hw : Measurable w)
    (hbound : ∀ x, ‖w x‖ ≤ 1) :
    (m (prmPiece m k)).toReal *
      ((∫ x, w x ∂(prmPieceLaw m k)) - 1) =
      ∫ x in prmPiece m k, (w x - 1) ∂m := by
  by_cases hk : m (prmPiece m k) = 0
  · rw [setIntegral_measure_zero _ hk]
    simp [hk]
  · have hInt : Integrable w (prmPieceLaw m k) :=
      (integrable_const (1 : ℝ)).mono' hw.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
    have hsub : (∫ x, w x - 1 ∂(prmPieceLaw m k)) =
        (∫ x, w x ∂(prmPieceLaw m k)) - 1 := by
      rw [integral_sub hInt (integrable_const (1 : ℂ))]
      simp
    have h := integral_smul_prmPieceLaw hk (fun x => w x - 1)
    rw [hsub, Complex.real_smul] at h
    exact h

private theorem IsPoissonPointFamily.charFun_prefixPieceSum
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {K : ℕ → Ω → ℕ} {X : ℕ → ℕ → Ω → E}
    {m : Measure E} [SigmaFinite m] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : IsPoissonPointFamily K X m P)
    {f : E → ℝ} (hf : Measurable f) (n : ℕ) (ξ : ℝ) :
    charFun (P.map (fun ω =>
      ∑ k ∈ Finset.range (n + 1), pieceSum K X f k ω)) ξ =
      Complex.exp (∑ k ∈ Finset.range (n + 1),
        (m (prmPiece m k)).toReal *
          ((∫ x, Complex.exp (((ξ * f x : ℝ) : ℂ) * Complex.I)
              ∂(prmPieceLaw m k)) - 1)) := by
  induction n with
  | zero =>
      simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] using
        hd.charFun_pieceSum hf 0 ξ
  | succ n ih =>
      have hprefix : Measurable (fun ω : Ω =>
          ∑ k ∈ Finset.range (n + 1), pieceSum K X f k ω) := by
        exact Finset.measurable_sum _ fun k _ =>
          measurable_pieceSum (hd.measurable_count k)
            (hd.measurable_point k) hf
      have hnext : Measurable (pieceSum K X f (n + 1)) :=
        measurable_pieceSum (hd.measurable_count (n + 1))
          (hd.measurable_point (n + 1)) hf
      have hfactor := congrFun
        ((indepFun_pieceSum_prefix_next hd hf n).charFun_map_fun_add_eq_mul
          hprefix.aemeasurable hnext.aemeasurable) ξ
      simp only [add_assoc, ← Finset.sum_range_succ] at hfactor ⊢
      rw [hfactor, Pi.mul_apply, ih, hd.charFun_pieceSum hf (n + 1) ξ,
        ← Complex.exp_add, Finset.sum_range_succ]
      congr 1
      simp only [show n + (1 + 1) = (n + 1) + 1 by omega,
        Finset.sum_range_succ]

/-- The finite-prefix formula expressed in the original intensity measure,
with no normalized piece laws in the result. -/
theorem IsPoissonPointFamily.charFun_prefixPieceSum_eq_exp_setIntegrals
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {K : ℕ → Ω → ℕ} {X : ℕ → ℕ → Ω → E}
    {m : Measure E} [SigmaFinite m] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : IsPoissonPointFamily K X m P)
    {f : E → ℝ} (hf : Measurable f) (n : ℕ) (ξ : ℝ) :
    charFun (P.map (fun ω =>
      ∑ k ∈ Finset.range (n + 1), pieceSum K X f k ω)) ξ =
      Complex.exp (∑ k ∈ Finset.range (n + 1),
        ∫ x in prmPiece m k,
          (Complex.exp (((ξ * f x : ℝ) : ℂ) * Complex.I) - 1) ∂m) := by
  rw [hd.charFun_prefixPieceSum hf n ξ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply pieceExponent_eq_integral k (by fun_prop)
  intro x
  simpa using (Complex.norm_exp_ofReal_mul_I (ξ * f x)).le

end ProbabilityTheory
