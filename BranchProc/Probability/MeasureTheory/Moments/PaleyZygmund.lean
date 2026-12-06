/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace BranchProc

/-!
# Paley--Zygmund inequalities

For a nonnegative square-integrable random variable `X`, write
`m=∫ X dμ` and `s=∫ X² dμ`. If `s>0` and `0≤t<m`, then

\[
\mu\{X\geq t\}\geq\frac{(m-t)^2}{s}.
\]

In particular, if `2t≤m` and `s≤C m²` for `C>0`, the same event has
probability at least `1/(4C)`. For a measurable `ENNReal`-valued `X`, set
`m=∫⁻ X dμ`. If `s>0` and `∫⁻ X² dμ≤s<∞`, the third declaration gives

\[
\frac{m^2}{s}\leq\mu\{X\neq0\}.
\]

## Public declarations

* `BranchProc.ProbabilityTheory.measure_ge_threshold_of_moments`: for a nonnegative
  square-integrable random variable `X` on a probability space, with mean `m`,
  second moment `s > 0`, and `0 ≤ t < m`,
  `(m - t) ^ 2 / s ≤ ℙ(t ≤ X)`.
* `BranchProc.ProbabilityTheory.measure_ge_threshold_of_secondMoment_le`: if in addition
  `2 * t ≤ m` and `s ≤ C * m ^ 2` for `C > 0`, then
  `1 / (4 * C) ≤ ℙ(t ≤ X)`.
* `BranchProc.ProbabilityTheory.measure_ne_zero_ge_lintegral_sq_div_lintegral_sq`: for a
  measurable `ENNReal`-valued function `X` on a probability space, if
  `∫⁻ X = m` and `∫⁻ X² ≤ s < ∞` with `s > 0`, then
  `m² / s ≤ ℙ(X ≠ 0)`.
* `BranchProc.ProbabilityTheory.sq_div_le_measure_ne_zero_of_first_moment_ge`:
  if in addition `a ≤ ∫⁻ X`, then `a² / b ≤ ℙ(X ≠ 0)` for any `b ≥ ∫⁻ X²`.

These statements depend only on the first two moments of a nonnegative random
variable on a probability space. They do not depend on a particular process
or distribution. The first inequality is the random-variable form of Paley and
Zygmund, [“On some series of functions, (3),” *Mathematical Proceedings of the
Cambridge Philosophical Society* 28(2) (1932), 190–205, Lemma 19, p. 192]
(https://doi.org/10.1017/S0305004100010860).
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- A second-moment lower bound for a threshold event on a probability space.
This is the Paley--Zygmund estimate. -/
theorem measure_ge_threshold_of_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hX_nonneg : 0 ≤ᵐ[μ] X)
    (hX_integrable : Integrable X μ)
    (hX_memLp : MemLp X 2 μ)
    (mean second threshold : ℝ)
    (hmean : ∫ ω, X ω ∂μ = mean)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = second)
    (hthreshold : 0 ≤ threshold) (hmean_threshold : threshold < mean)
    (hsecond_pos : 0 < second) :
    (μ.real {ω | threshold ≤ X ω}) ≥ (mean - threshold) ^ 2 / second := by
  let A : Set Ω := {ω | threshold ≤ X ω}
  have hA : MeasurableSet A := hXmeas measurableSet_Ici
  have hX2_integrable : Integrable (fun ω => X ω ^ 2) μ := hX_memLp.integrable_sq
  have hX2_nonneg : 0 ≤ᵐ[μ] fun ω => X ω ^ 2 := by
    filter_upwards [hX_nonneg] with ω hω
    exact sq_nonneg (X ω)
  have hmeasureAc : μ.real Aᶜ ≤ 1 := by
    calc
      μ.real Aᶜ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hcompl_bound : (∫ ω in Aᶜ, X ω ∂μ) ≤ threshold := by
    calc
      (∫ ω in Aᶜ, X ω ∂μ) ≤ ∫ ω in Aᶜ, (fun _ => threshold) ω ∂μ := by
        apply setIntegral_mono_on hX_integrable.integrableOn
          (integrable_const threshold).integrableOn hA.compl
        intro ω hω
        simp only [Set.mem_compl_iff] at hω
        exact (not_le.mp hω).le
      _ = μ.real Aᶜ * threshold := by
        rw [integral_const, smul_eq_mul]
        rw [measureReal_restrict_apply_univ]
      _ ≤ threshold := by nlinarith [mul_nonneg hthreshold (sub_nonneg.mpr hmeasureAc)]
  have hA_lower : mean - threshold ≤ ∫ ω in A, X ω ∂μ := by
    have hsplit := integral_add_compl hA hX_integrable
    rw [hmean] at hsplit
    linarith
  let μA : Measure Ω := μ.restrict A
  have hX_nonnegA : 0 ≤ᵐ[μA] X := by
    exact ae_mono Measure.restrict_le_self hX_nonneg
  have hX_memLpA : MemLp X 2 μA := by
    exact hX_memLp.mono_measure Measure.restrict_le_self
  have hOne_memLpA : MemLp (fun _ : Ω => (1 : ℝ)) 2 μA := memLp_const _
  have hOne_nonnegA : 0 ≤ᵐ[μA] fun _ : Ω => (1 : ℝ) := ae_of_all _ (fun _ => by norm_num)
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    convert Real.HolderConjugate.conjExponent (show 1 < (2 : ℝ) by norm_num) using 1
    norm_num [Real.conjExponent]
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg h22 hX_nonnegA hOne_nonnegA
    (by simpa using hX_memLpA) (by simpa using hOne_memLpA)
  have hsq_restrict_le :
      ∫ ω, X ω ^ 2 ∂μA ≤ second := by
    calc
      ∫ ω, X ω ^ 2 ∂μA ≤ ∫ ω, X ω ^ 2 ∂μ := by
        exact integral_mono_measure Measure.restrict_le_self hX2_nonneg hX2_integrable
      _ = second := hsecond
  have hmeasureA_nonneg : 0 ≤ μ.real A := measureReal_nonneg
  have hHolder_set :
      (∫ ω in A, X ω ∂μ) ≤ Real.sqrt second * Real.sqrt (μ.real A) := by
    have hHolder' :
        (∫ ω in A, X ω ∂μ) ≤
          Real.sqrt (∫ ω, X ω ^ 2 ∂μA) * Real.sqrt ((μA).real Set.univ) := by
      simpa [μA, integral_const, smul_eq_mul, Real.sqrt_eq_rpow] using hHolder
    have hsqrtmean :
        Real.sqrt (∫ ω, X ω ^ 2 ∂μA) ≤ Real.sqrt second :=
      Real.sqrt_le_sqrt hsq_restrict_le
    have hsqrtprob : Real.sqrt ((μA).real Set.univ) = Real.sqrt (μ.real A) := by
      simp [μA]
    rw [hsqrtprob] at hHolder'
    exact hHolder'.trans (mul_le_mul_of_nonneg_right hsqrtmean (Real.sqrt_nonneg _))
  have hleft_nonneg : 0 ≤ mean - threshold := by linarith
  have hright_nonneg : 0 ≤ Real.sqrt second * Real.sqrt (μ.real A) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_bound : (mean - threshold) ^ 2 ≤ second * μ.real A := by
    have hlin : mean - threshold ≤ Real.sqrt second * Real.sqrt (μ.real A) :=
      hA_lower.trans hHolder_set
    have hsq := (sq_le_sq₀ hleft_nonneg hright_nonneg).2 hlin
    simpa only [mul_pow, Real.sq_sqrt hsecond_pos.le,
      Real.sq_sqrt hmeasureA_nonneg] using hsq
  have hdiv : (mean - threshold) ^ 2 / second ≤ μ.real A :=
    (div_le_iff₀ hsecond_pos).2 (by nlinarith [hsq_bound])
  exact hdiv

/-- If the mean is at least twice the threshold and the second moment is at
most `C` times the squared mean, the threshold is reached with probability at
least `1 / (4 * C)`. -/
theorem measure_ge_threshold_of_secondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hX_nonneg : 0 ≤ᵐ[μ] X)
    (hX_integrable : Integrable X μ)
    (hX_memLp : MemLp X 2 μ)
    (mean second threshold C : ℝ)
    (hmean : ∫ ω, X ω ∂μ = mean)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = second)
    (hthreshold : 0 ≤ threshold) (hmean_pos : 0 < mean)
    (hthreshold_le : 2 * threshold ≤ mean)
    (hsecond_pos : 0 < second)
    (hC_pos : 0 < C) (hsecond_le : second ≤ C * mean ^ 2) :
    (μ.real {ω | threshold ≤ X ω}) ≥ 1 / (4 * C) := by
  have hmean_threshold : threshold < mean := by linarith
  have hPZ := measure_ge_threshold_of_moments μ X hXmeas hX_nonneg
    hX_integrable hX_memLp mean second threshold hmean hsecond hthreshold
    hmean_threshold hsecond_pos
  have hgap : mean / 2 ≤ mean - threshold := by linarith
  have hgap_nonneg : 0 ≤ mean - threshold := by linarith
  have hgap_sq : mean ^ 2 / 4 ≤ (mean - threshold) ^ 2 := by
    nlinarith [sq_nonneg (mean / 2), sq_nonneg (mean - threshold)]
  have hfrac : 1 / (4 * C) ≤ (mean - threshold) ^ 2 / second := by
    apply (le_div_iff₀ hsecond_pos).2
    have hnum : second / (4 * C) ≤ mean ^ 2 / 4 := by
      have hmul := div_le_div_of_nonneg_right hsecond_le (by positivity : 0 ≤ 4 * C)
      convert hmul using 1
      field_simp
    have hleft : 1 / (4 * C) * second = second / (4 * C) := by
      field_simp [hC_pos.ne']
    rw [hleft]
    exact hnum.trans hgap_sq
  exact le_trans hfrac hPZ

/-- Support-event form of the Paley--Zygmund inequality for a nonnegative
`ENNReal`-valued observable. -/
theorem measure_ne_zero_ge_lintegral_sq_div_lintegral_sq
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ≥0∞) (hX : Measurable X)
    (mean second : ℝ≥0∞)
    (hmean : (∫⁻ ω, X ω ∂μ) = mean)
    (hsecond : (∫⁻ ω, X ω ^ 2 ∂μ) ≤ second)
    (hsecond_pos : 0 < second) (hsecond_top : second ≠ ∞) :
    mean ^ 2 / second ≤ μ {ω | X ω ≠ 0} := by
  let A : Set Ω := {ω | X ω ≠ 0}
  let indicator : Ω → ℝ≥0∞ := A.indicator fun _ => 1
  have hA : MeasurableSet A := by
    change MeasurableSet (X ⁻¹' ({0}ᶜ))
    exact (measurableSet_singleton 0).compl.preimage hX
  have hindicator : Measurable indicator := measurable_const.indicator hA
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    convert Real.HolderConjugate.conjExponent
      (show 1 < (2 : ℝ) by norm_num) using 1 <;>
      norm_num [Real.conjExponent]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h22
    hindicator.aemeasurable hX.aemeasurable
  have hindicator_sq : (fun ω => indicator ω ^ (2 : ℝ)) = indicator := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [indicator, hω]
  have hindicator_integral :
      (∫⁻ ω, indicator ω ^ (2 : ℝ) ∂μ) = μ A := by
    rw [hindicator_sq]
    exact lintegral_indicator_one hA
  have hX_on_A : ∀ ω, indicator ω * X ω = X ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp [indicator, hω]
    · have hzero : X ω = 0 := by
        by_contra hne
        exact hω hne
      simp [indicator, hω, hzero]
  have hHolder' :
      mean ≤ (μ A) ^ (1 / 2 : ℝ) * second ^ (1 / 2 : ℝ) := by
    calc
      mean = ∫⁻ ω, indicator ω * X ω ∂μ := by
        rw [lintegral_congr fun ω => hX_on_A ω, hmean]
      _ ≤ (∫⁻ ω, indicator ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, X ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hHolder
      _ ≤ (μ A) ^ (1 / 2 : ℝ) * second ^ (1 / 2 : ℝ) := by
        rw [hindicator_integral]
        gcongr
        simpa [pow_two] using hsecond
  have hroot (x : ℝ≥0∞) :
      x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    calc
      x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) =
          (x ^ (1 / 2 : ℝ)) ^ 2 := by rw [pow_two]
      _ = x ^ ((1 / 2 : ℝ) * (2 : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
      _ = x := by
        have hhalf : (1 / 2 : ℝ) * (2 : ℝ) = 1 := by norm_num
        rw [hhalf, ENNReal.rpow_one]
  have hsq : mean ^ 2 ≤ μ A * second := by
    have hmul := mul_le_mul hHolder' hHolder' (by positivity) (by positivity)
    calc
      mean ^ 2 = mean * mean := by rw [pow_two]
      _ ≤ ((μ A) ^ (1 / 2 : ℝ) * second ^ (1 / 2 : ℝ)) ^ 2 := by
        simpa [pow_two] using hmul
      _ = μ A * second := by
        rw [pow_two]
        calc
          ((μ A) ^ (1 / 2 : ℝ) * second ^ (1 / 2 : ℝ)) *
              ((μ A) ^ (1 / 2 : ℝ) * second ^ (1 / 2 : ℝ)) =
            ((μ A) ^ (1 / 2 : ℝ) * (μ A) ^ (1 / 2 : ℝ)) *
              (second ^ (1 / 2 : ℝ) * second ^ (1 / 2 : ℝ)) := by ac_rfl
          _ = μ A * second := by rw [hroot, hroot]
  apply (ENNReal.div_le_iff_le_mul
    (Or.inl hsecond_pos.ne') (Or.inl hsecond_top)).2
  simpa [mul_comm] using hsq

/-- Survival lower bound from separate first- and second-moment bounds: if
`a ≤ ∫⁻ X` and `∫⁻ X² ≤ b`, then `a² / b ≤ μ{X ≠ 0}`. This is the form used
when the first moment is bounded below by an entrance estimate and the second
moment above by a finite-bin aggregation.

Positivity of the upper bound `b` is **not** assumed. If `b = 0` then
`∫⁻ X² = 0`, hence `X = 0` almost surely, hence `μ{X ≠ 0} = 0`; the first-moment
inequality then forces `a = 0`, and `0 / 0 = 0`. Thus a vanishing envelope makes
the Paley--Zygmund quotient vanish rather than diverge, and the positivity
hypothesis of the classical statement is redundant. -/
theorem sq_div_le_measure_ne_zero_of_first_moment_ge
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ≥0∞) (hX : Measurable X)
    (a b : ℝ≥0∞) (hfirst : a ≤ ∫⁻ ω, X ω ∂μ)
    (hsecond : (∫⁻ ω, X ω ^ 2 ∂μ) ≤ b)
    (hb_top : b ≠ ∞) :
    a ^ 2 / b ≤ μ {ω | X ω ≠ 0} := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    have hzero : (∫⁻ ω, X ω ^ 2 ∂μ) = 0 := le_antisymm (by simpa using hsecond) zero_le
    have hX2 : (fun ω => X ω ^ 2) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff (hX.pow_const 2)).1 hzero
    have hX0 : X =ᵐ[μ] 0 := by
      filter_upwards [hX2] with ω hω
      exact (pow_eq_zero_iff (by norm_num)).1 hω
    have hnull : μ {ω | X ω ≠ 0} = 0 := by
      simpa [ne_eq] using (ae_iff (μ := μ) (p := fun ω => X ω = 0)).1 hX0
    have hzero' : (∫⁻ ω, X ω ∂μ) = 0 := by
      calc (∫⁻ ω, X ω ∂μ) = ∫⁻ ω, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae hX0
        _ = 0 := by simp
    have ha : a = 0 := le_antisymm (hfirst.trans (le_of_eq hzero')) zero_le
    rw [ha, hnull]
    simp
  · have hmono : a ^ 2 / b ≤ (∫⁻ ω, X ω ∂μ) ^ 2 / b := by
      gcongr
    exact hmono.trans
      (measure_ne_zero_ge_lintegral_sq_div_lintegral_sq μ X hX
        (∫⁻ ω, X ω ∂μ) b rfl hsecond (pos_iff_ne_zero.2 hb) hb_top)

end ProbabilityTheory
