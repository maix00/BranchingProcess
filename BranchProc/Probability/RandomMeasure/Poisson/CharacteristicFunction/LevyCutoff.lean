/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.Levy.Cutoff
public import BranchProc.Probability.Distributions.InfinitelyDivisible.LevyKhintchine.FiniteVariation
public import BranchProc.Probability.RandomMeasure.Poisson.CharacteristicFunction.Independent
public import BranchProc.Probability.RandomMeasure.Poisson.CharacteristicFunction.TimeWindow
public import BranchProc.Probability.RandomMeasure.Poisson.Intensity.Support
import BranchProc.Probability.RandomMeasure.Poisson.Intensity.TimeMark
import BranchProc.Probability.RandomMeasure.Poisson.Integration.Integrability

namespace BranchProc

/-!
# Characteristic intensity across time and jump cutoffs

Let $N_s(\omega_s)$ and $N_b(\omega_b)$ be the realized small- and
large-jump measures from independent point families with cutoff intensities
$dt\otimes(\nu\restriction_{\mathrm{smallJumpBand}(n)})$ and
$dt\otimes(\nu\restriction_{\mathrm{largeJumpBand}(n)})$. For a measurable
window $S\subseteq[0,1]$, define
$$
Z_S(\omega_s,\omega_b)=
  \int \mathbf 1_{\{z_1\in S\}}z_2\,N_s(\omega_s)(dz)
  +\int \mathbf 1_{\{z_1\in S\}}z_2\,N_b(\omega_b)(dz).
$$
Under the integrability hypotheses in the declarations, the split sum has
the characteristic function and law
$$
\mathbb E_{P_s\otimes P_b}\!\left[e^{i\xi Z_S}\right]
  =\exp\!\left(\operatorname{Leb}(S)
    \int_{\mathbb R}(e^{i\xi x}-1)\,\nu(dx)\right),
$$
and, whenever a probability measure $\mu$ has this characteristic function
for every $\xi\in\mathbb R$,
$$
(P_s\otimes P_b)\circ Z_S^{-1}=\mu.
$$
For $S=[0,1]$ this is the unit-time endpoint law. If the endpoint law is
identified and $\nu((0,\infty))=0$, then $\mu((0,\infty))=0$; if
$\nu((-\infty,0))=0$, then $\mu((-\infty,0))=0$.

## Public declarations

- `BranchProc.ProbabilityTheory.integral_exp_unitTime_split_poissonRandomMeasures`: the characteristic
  integral of the sum of the small- and large-jump Poisson sources at unit
  time is `exp (∫ (exp (i ξ x) - 1) dν)`.
- `BranchProc.ProbabilityTheory.law_unitTime_split_poissonRandomMeasures`: if a probability measure has
  this Lévy characteristic function, it is the law of the unit-time split
  jump sum.
- `BranchProc.ProbabilityTheory.integral_exp_timeWindow_split_poissonRandomMeasures`: for any measurable
  window `S`, the split-source characteristic exponent is
  `|S| ∫ (exp (i ξ x) - 1) dν`.
- `BranchProc.ProbabilityTheory.law_timeWindow_split_poissonRandomMeasures`: identifies the law of the
  split jump sum on a measurable time window from that characteristic
  function.
- `BranchProc.ProbabilityTheory.measure_Ioi_zero_of_split_poisson_law_no_positive_intensity`: if the
  split jump-sum law is identified and `ν (Ioi 0) = 0`, then its law gives
  zero mass to `Ioi 0`.
- `BranchProc.ProbabilityTheory.measure_Iio_zero_of_split_poisson_law_no_negative_intensity`: if the
  split jump-sum law is identified and `ν (Iio 0) = 0`, then its law gives
  zero mass to `Iio 0`.

The two independent Poisson sources use the small- and large-jump
restrictions of the same Lévy measure, so their unit-time intensities recover
the unsplit exponent.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

attribute [local instance] Classical.propDecidable

/-- Integrating an uncompensated jump exponent over the two disjoint
unit-time sources gives exactly the unsplit Lévy exponent. -/
private theorem _root_.BranchProc.MeasureTheory.IsLevyMeasure.integral_unitTime_uncompensated_split
    {ν : Measure ℝ} [SigmaFinite ν] (hν : MeasureTheory.IsLevyMeasure ν)
    (hsmall : Integrable smallJumpDisplacement ν)
    (n : ℕ) (ξ : ℝ) :
    (∫ z : unitInterval × ℝ, levyUncompensatedIntegrand ξ z.2
      ∂((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n)))) +
    (∫ z : unitInterval × ℝ, levyUncompensatedIntegrand ξ z.2
      ∂((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n)))) =
    ∫ x, levyUncompensatedIntegrand ξ x ∂ν := by
  have hf := hν.integrable_uncompensatedIntegrand hsmall ξ
  have hs : Integrable (levyUncompensatedIntegrand ξ)
      (ν.restrict (smallJumpBand n)) :=
    hf.mono_measure Measure.restrict_le_self
  have hl : Integrable (levyUncompensatedIntegrand ξ)
      (ν.restrict (largeJumpBand n)) :=
    hf.mono_measure Measure.restrict_le_self
  rw [integral_unitTime_prod_mark _ _ hs,
    integral_unitTime_prod_mark _ _ hl]
  exact hν.integral_smallJumpBand_add_largeJumpBand n hf

/-- The endpoint sum of independent small- and large-jump Poisson sources
has the characteristic exponent of the unsplit Lévy measure. The large-jump
first moment is not required. -/
theorem integral_exp_unitTime_split_poissonRandomMeasures
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (hν : MeasureTheory.IsLevyMeasure ν) (hsmall : Integrable smallJumpDisplacement ν)
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤)
    (ξ : ℝ) :
    (∫ ω : Ωs × Ωb,
      Complex.exp (((ξ * ((∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
          (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))) : ℝ) : ℂ) *
        Complex.I) ∂(Ps.prod Pb)) =
      Complex.exp (∫ x, levyUncompensatedIntegrand ξ x ∂ν) := by
  let gs : unitInterval × ℝ → ℂ := fun z =>
    Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) - 1
  have hbase : Integrable (levyUncompensatedIntegrand ξ) ν :=
    hν.integrable_uncompensatedIntegrand hsmall ξ
  have hgeq (x : ℝ) :
      Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1 =
        levyUncompensatedIntegrand ξ x := by
    simp only [levyUncompensatedIntegrand]
    congr 1
    push_cast
    ring_nf
  have hgmark : Integrable
      (fun x : ℝ => Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1) ν := by
    simpa only [hgeq] using hbase
  have hgs : Integrable gs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) := by
    exact (hgmark.mono_measure Measure.restrict_le_self).comp_snd _
  have hgb : Integrable gs
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) := by
    exact (hgmark.mono_measure Measure.restrict_le_self).comp_snd _
  have hsreal := hds.ae_integrable_poissonRandomMeasure
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2))
    (by
      have hn : (∫⁻ z, ‖z.2‖ₑ
          ∂((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n)))) < ⊤ :=
        hasFiniteIntegral_iff_enorm.mp hsfirst.hasFiniteIntegral
      simpa only [Real.enorm_eq_ofReal_abs] using hn)
  have hbmass : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) Set.univ < ⊤ := by
    have hmass := unitTime_prod_markWindow
      (ν.restrict (largeJumpBand n)) Set.univ
    simp only [Set.univ_prod_univ, Measure.restrict_apply_univ] at hmass
    rw [hmass]
    exact hbigfinite
  have hbreal := hdb.ae_integrable_of_finite_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hbmass
  rw [integral_exp_sum_independent_poissonRandomMeasures hds hdb
    (by fun_prop) (by fun_prop) ξ hsreal hbreal hgs hgb]
  congr 1
  simpa only [gs, hgeq] using
    hν.integral_unitTime_uncompensated_split hsmall n ξ

/-- The endpoint law of the full small-plus-large jump sum is determined by
the given uncompensated characteristic exponent. This identification does
not use a favorable jump window or an entrance event. -/
theorem law_unitTime_split_poissonRandomMeasures
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν μ : Measure ℝ} [SigmaFinite ν] [IsProbabilityMeasure μ]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (hν : MeasureTheory.IsLevyMeasure ν) (hsmall : Integrable smallJumpDisplacement ν)
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤)
    (hμ : ∀ ξ : ℝ, charFun μ ξ =
      Complex.exp (∫ x, levyUncompensatedIntegrand ξ x ∂ν)) :
    (Ps.prod Pb).map (fun ω : Ωs × Ωb =>
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))) = μ := by
  let F : Ωs × Ωb → ℝ := fun ω =>
    (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
    (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))
  have hbigmass : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) Set.univ < ⊤ := by
    have hmass := unitTime_prod_markWindow
      (ν.restrict (largeJumpBand n)) Set.univ
    simp only [Set.univ_prod_univ, Measure.restrict_apply_univ] at hmass
    rwa [hmass]
  have hsreal := hds.ae_integrable_poissonRandomMeasure
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2))
    (by
      have hn : (∫⁻ z, ‖z.2‖ₑ
          ∂((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n)))) < ⊤ :=
        hasFiniteIntegral_iff_enorm.mp hsfirst.hasFiniteIntegral
      simpa only [Real.enorm_eq_ofReal_abs] using hn)
  have hbreal := hdb.ae_integrable_of_finite_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hbigmass
  have hF : AEMeasurable F (Ps.prod Pb) :=
    (hds.aemeasurable_integral_poissonRandomMeasure (by fun_prop) hsreal).comp_fst.add
      (hdb.aemeasurable_integral_poissonRandomMeasure (by fun_prop) hbreal).comp_snd
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply_real, integral_map hF (by fun_prop)]
  simpa only [F, Complex.ofReal_mul, mul_assoc] using
    (integral_exp_unitTime_split_poissonRandomMeasures hν hsmall n hds hdb
      hsfirst hbigfinite ξ).trans (hμ ξ).symm

set_option maxHeartbeats 800000 in
/-- For every measurable observation window, the two cutoff sources have
the unsplit Lévy exponent multiplied by the window's Lebesgue mass. -/
theorem integral_exp_timeWindow_split_poissonRandomMeasures
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (hν : MeasureTheory.IsLevyMeasure ν) (hsmall : Integrable smallJumpDisplacement ν)
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤)
    (S : Set unitInterval) (hS : MeasurableSet S) (ξ : ℝ) :
    (∫ ω : Ωs × Ωb,
      Complex.exp (((ξ * ((∫ z,
          (if z.1 ∈ S then z.2 else 0 : ℝ)
          ∂(poissonRandomMeasure Ks Xs ω.1)) +
        (∫ z, (if z.1 ∈ S then z.2 else 0 : ℝ)
          ∂(poissonRandomMeasure Kb Xb ω.2))) : ℝ) : ℂ) * Complex.I)
      ∂(Ps.prod Pb)) =
    Complex.exp (((volume : Measure unitInterval) S).toReal •
      (∫ x, levyUncompensatedIntegrand ξ x ∂ν)) := by
  have hsmallreal := hds.ae_integrable_poissonRandomMeasure
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2))
    (by
      have hn : (∫⁻ z, ‖z.2‖ₑ
          ∂((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n)))) < ⊤ :=
        hasFiniteIntegral_iff_enorm.mp hsfirst.hasFiniteIntegral
      simpa only [Real.enorm_eq_ofReal_abs] using hn)
  have hbigmass : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) Set.univ < ⊤ := by
    have hmass := unitTime_prod_markWindow
      (ν.restrict (largeJumpBand n)) Set.univ
    simp only [Set.univ_prod_univ, Measure.restrict_apply_univ] at hmass
    rwa [hmass]
  have hbigreal := hdb.ae_integrable_of_finite_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hbigmass
  have hregion : MeasurableSet (S ×ˢ Set.univ : Set (unitInterval × ℝ)) :=
    hS.prod MeasurableSet.univ
  have hsreal : ∀ᵐ ω ∂Ps, Integrable
      (fun z : unitInterval × ℝ => if z.1 ∈ S then z.2 else 0)
      (poissonRandomMeasure Ks Xs ω) := by
    filter_upwards [hsmallreal] with ω hω
    exact hω.indicator (hS.preimage measurable_fst)
  have hbreal : ∀ᵐ ω ∂Pb, Integrable
      (fun z : unitInterval × ℝ => if z.1 ∈ S then z.2 else 0)
      (poissonRandomMeasure Kb Xb ω) := by
    filter_upwards [hbigreal] with ω hω
    exact hω.indicator (hS.preimage measurable_fst)
  have hg := hν.integrable_uncompensatedIntegrand hsmall ξ
  have hgs := hg.mono_measure (Measure.restrict_le_self (s := smallJumpBand n))
  have hgb := hg.mono_measure (Measure.restrict_le_self (s := largeJumpBand n))
  have hchar := integral_exp_sum_timeWindow_jumpSums hds hdb S hS ξ
    hsreal hbreal hgs hgb
  rw [hchar]
  congr 1
  rw [hν.integral_smallJumpBand_add_largeJumpBand n hg]

set_option maxHeartbeats 800000 in
/-- The sum of jump contributions from a measurable time window has the
law prescribed by the unsplit Lévy exponent at that window length. -/
theorem law_timeWindow_split_poissonRandomMeasures
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν μ : Measure ℝ} [SigmaFinite ν] [IsProbabilityMeasure μ]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (hν : MeasureTheory.IsLevyMeasure ν) (hsmall : Integrable smallJumpDisplacement ν)
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤)
    (S : Set unitInterval) (hS : MeasurableSet S)
    (hμ : ∀ ξ : ℝ, charFun μ ξ =
      Complex.exp (((volume : Measure unitInterval) S).toReal •
        (∫ x, levyUncompensatedIntegrand ξ x ∂ν))) :
    (Ps.prod Pb).map (fun ω : Ωs × Ωb =>
      (∫ z, (if z.1 ∈ S then z.2 else 0 : ℝ)
        ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, (if z.1 ∈ S then z.2 else 0 : ℝ)
        ∂(poissonRandomMeasure Kb Xb ω.2))) = μ := by
  let f : unitInterval × ℝ → ℝ := fun z => if z.1 ∈ S then z.2 else 0
  let F : Ωs × Ωb → ℝ := fun ω =>
    (∫ z, f z ∂(poissonRandomMeasure Ks Xs ω.1)) +
    (∫ z, f z ∂(poissonRandomMeasure Kb Xb ω.2))
  have hf : Measurable f :=
    Measurable.ite (hS.preimage measurable_fst) measurable_snd measurable_const
  have hsreal0 := hds.ae_integrable_poissonRandomMeasure
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2))
    (by
      have hn : (∫⁻ z, ‖z.2‖ₑ
          ∂((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n)))) < ⊤ :=
        hasFiniteIntegral_iff_enorm.mp hsfirst.hasFiniteIntegral
      simpa only [Real.enorm_eq_ofReal_abs] using hn)
  have hbmass : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) Set.univ < ⊤ := by
    have hmass := unitTime_prod_markWindow
      (ν.restrict (largeJumpBand n)) Set.univ
    simp only [Set.univ_prod_univ, Measure.restrict_apply_univ] at hmass
    rwa [hmass]
  have hbreal0 := hdb.ae_integrable_of_finite_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hbmass
  have hsreal : ∀ᵐ ω ∂Ps, Integrable f (poissonRandomMeasure Ks Xs ω) := by
    filter_upwards [hsreal0] with ω hω
    exact hω.indicator (hS.preimage measurable_fst)
  have hbreal : ∀ᵐ ω ∂Pb, Integrable f (poissonRandomMeasure Kb Xb ω) := by
    filter_upwards [hbreal0] with ω hω
    exact hω.indicator (hS.preimage measurable_fst)
  have hF : AEMeasurable F (Ps.prod Pb) :=
    (hds.aemeasurable_integral_poissonRandomMeasure hf hsreal).comp_fst.add
      (hdb.aemeasurable_integral_poissonRandomMeasure hf hbreal).comp_snd
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply_real, integral_map hF (by fun_prop)]
  simpa only [F, f, Complex.ofReal_mul, mul_assoc] using
    (integral_exp_timeWindow_split_poissonRandomMeasures hν hsmall n hds hdb
      hsfirst hbigfinite S hS ξ).trans (hμ ξ).symm

/-- If the Lévy intensity has no positive marks, the realized sum of the
two cutoff sources is nonpositive almost surely. -/
private theorem ae_unitTime_split_poissonRandomMeasures_nonpos
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hνpos : ν (Set.Ioi 0) = 0) :
    ∀ᵐ ω ∂(Ps.prod Pb),
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2)) ≤ 0 := by
  have hmark (A : Set ℝ) : (ν.restrict A) (Set.Ioi 0) = 0 := by
    exact le_antisymm
      ((Measure.restrict_le_self (μ := ν) (s := A)) (Set.Ioi 0) |>.trans_eq hνpos)
      bot_le
  have hpositiveSet : ({z : unitInterval × ℝ | 0 < z.2}) =
      Set.univ ×ˢ Set.Ioi 0 := by
    ext z
    simp
  have hs0 : ((volume : Measure unitInterval).prod
      (ν.restrict (smallJumpBand n))) {z | 0 < z.2} = 0 := by
    rw [hpositiveSet, unitTime_prod_markWindow]
    exact hmark _
  have hb0 : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) {z | 0 < z.2} = 0 := by
    rw [hpositiveSet, unitTime_prod_markWindow]
    exact hmark _
  have hs := hds.ae_integral_nonpos_of_no_positive_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hs0
  have hb := hdb.ae_integral_nonpos_of_no_positive_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hb0
  have hs' : ∀ᵐ ω ∂(Ps.prod Pb),
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) ≤ 0 :=
    ae_of_ae_map (μ := Ps.prod Pb) measurable_fst.aemeasurable (by simpa using hs)
  have hb' : ∀ᵐ ω ∂(Ps.prod Pb),
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2)) ≤ 0 :=
    ae_of_ae_map (μ := Ps.prod Pb) measurable_snd.aemeasurable (by simpa using hb)
  filter_upwards [hs', hb'] with ω h1 h2
  exact add_nonpos h1 h2

/-- The full endpoint jump sum is almost everywhere measurable under the
same small-first-moment and large-finite-activity conditions as its law. -/
private theorem aemeasurable_unitTime_split_poissonRandomMeasures
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤) :
    AEMeasurable (fun ω : Ωs × Ωb =>
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))) (Ps.prod Pb) := by
  have hsreal := hds.ae_integrable_poissonRandomMeasure
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2))
    (by
      have hn : (∫⁻ z, ‖z.2‖ₑ
          ∂((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n)))) < ⊤ :=
        hasFiniteIntegral_iff_enorm.mp hsfirst.hasFiniteIntegral
      simpa only [Real.enorm_eq_ofReal_abs] using hn)
  have hbmass : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) Set.univ < ⊤ := by
    have hmass := unitTime_prod_markWindow
      (ν.restrict (largeJumpBand n)) Set.univ
    simp only [Set.univ_prod_univ, Measure.restrict_apply_univ] at hmass
    rwa [hmass]
  have hbreal := hdb.ae_integrable_of_finite_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hbmass
  exact (hds.aemeasurable_integral_poissonRandomMeasure (by fun_prop) hsreal).comp_fst.add
    (hdb.aemeasurable_integral_poissonRandomMeasure (by fun_prop) hbreal).comp_snd

/-- A law represented by the full cutoff jump sum cannot have positive
mass if the underlying Lévy measure has no positive jumps. -/
theorem measure_Ioi_zero_of_split_poisson_law_no_positive_intensity
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν μ : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤)
    (hlaw : (Ps.prod Pb).map (fun ω : Ωs × Ωb =>
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))) = μ)
    (hνpos : ν (Set.Ioi 0) = 0) :
    μ (Set.Ioi 0) = 0 := by
  let F : Ωs × Ωb → ℝ := fun ω =>
    (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
    (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))
  have hF := aemeasurable_unitTime_split_poissonRandomMeasures
    n hds hdb hsfirst hbigfinite
  have hnonpos := ae_unitTime_split_poissonRandomMeasures_nonpos
    n hds hdb hνpos
  have hnull : (Ps.prod Pb) {ω | 0 < F ω} = 0 := by
    have h := ae_iff.mp hnonpos
    simpa only [F, not_le] using h
  rw [← hlaw, Measure.map_apply_of_aemeasurable hF measurableSet_Ioi]
  exact hnull

/-- A full cutoff jump sum with no negative Lévy jumps cannot have a
negative endpoint under its identified law. -/
theorem measure_Iio_zero_of_split_poisson_law_no_negative_intensity
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν μ : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb)
    (hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))))
    (hbigfinite : ν (largeJumpBand n) < ⊤)
    (hlaw : (Ps.prod Pb).map (fun ω : Ωs × Ωb =>
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))) = μ)
    (hνneg : ν (Set.Iio 0) = 0) :
    μ (Set.Iio 0) = 0 := by
  let F : Ωs × Ωb → ℝ := fun ω =>
    (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
    (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))
  have hmark (A : Set ℝ) : (ν.restrict A) (Set.Iio 0) = 0 := by
    exact le_antisymm
      ((Measure.restrict_le_self (μ := ν) (s := A)) (Set.Iio 0) |>.trans_eq hνneg)
      bot_le
  have hnegativeSet : ({z : unitInterval × ℝ | z.2 < 0}) =
      Set.univ ×ˢ Set.Iio 0 := by
    ext z
    simp
  have hs0 : ((volume : Measure unitInterval).prod
      (ν.restrict (smallJumpBand n))) {z | z.2 < 0} = 0 := by
    rw [hnegativeSet, unitTime_prod_markWindow]
    exact hmark _
  have hb0 : ((volume : Measure unitInterval).prod
      (ν.restrict (largeJumpBand n))) {z | z.2 < 0} = 0 := by
    rw [hnegativeSet, unitTime_prod_markWindow]
    exact hmark _
  have hs := hds.ae_integral_nonneg_of_no_negative_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hs0
  have hb := hdb.ae_integral_nonneg_of_no_negative_intensity
    (by fun_prop : Measurable (fun z : unitInterval × ℝ => z.2)) hb0
  have hs' : ∀ᵐ ω ∂(Ps.prod Pb),
      0 ≤ (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) :=
    ae_of_ae_map (μ := Ps.prod Pb) measurable_fst.aemeasurable (by simpa using hs)
  have hb' : ∀ᵐ ω ∂(Ps.prod Pb),
      0 ≤ (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2)) :=
    ae_of_ae_map (μ := Ps.prod Pb) measurable_snd.aemeasurable (by simpa using hb)
  have hF := aemeasurable_unitTime_split_poissonRandomMeasures
    n hds hdb hsfirst hbigfinite
  have hnull : (Ps.prod Pb) {ω | F ω < 0} = 0 := by
    have hnonneg : ∀ᵐ ω ∂(Ps.prod Pb), 0 ≤ F ω := by
      filter_upwards [hs', hb'] with ω h1 h2
      exact add_nonneg h1 h2
    have h := ae_iff.mp hnonneg
    simpa only [F, not_le] using h
  rw [← hlaw, Measure.map_apply_of_aemeasurable hF measurableSet_Iio]
  exact hnull

end ProbabilityTheory
