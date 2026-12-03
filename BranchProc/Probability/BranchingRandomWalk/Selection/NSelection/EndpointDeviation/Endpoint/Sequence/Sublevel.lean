/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Basic
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.Sum
public import BranchProc.Analysis.Asymptotics.Sequence.LogarithmicScale

namespace BranchProc
/-!
# Polynomial bound for the selected-population endpoint sublevel

For the generation-`H_n` endpoint event $E_n$, this file converts an eventual
finite-horizon estimate of the form
$\mathbb P(E_n)\le N_n(H_n+1)^2e^{-B_n}+m_ne^{z_n-qH_n/B_n^2}$
into $\mathbb P(E_n)\le N_n^{-\epsilon}$ under the stated logarithmic-scale
limits.

## Public declarations

- `eventually_finiteRootStepFieldLaw_firstNSelectedEndpointBelow_le_polynomial_of_finiteHorizonEstimate`:
  applies the exponent conversion to the first-$N$ selected endpoint event
  under a supplied finite-horizon estimate.
-/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.ENNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open ProbabilityTheory.RandomWalk
open ProbabilityTheory.RandomWalk.SmallDeviation.Drawdown
open ProbabilityTheory.BranchingRandomWalk.Spine

private lemma tendsto_horizon_div_square_div_log
    {H B L : ℕ → ℝ} {t b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hH : Tendsto (fun n => H n / L n ^ 3) atTop (𝓝 t))
    (hB : Tendsto (fun n => B n / L n) atTop (𝓝 b))
    (hb : 0 < b) :
    Tendsto (fun n => (H n / B n ^ 2) / L n)
      atTop (𝓝 (t / b ^ 2)) := by
  have hden : Tendsto (fun n => (B n / L n) ^ 2) atTop (𝓝 (b ^ 2)) :=
    hB.pow 2
  have hratio : Tendsto (fun n => (H n / L n ^ 3) / (B n / L n) ^ 2)
      atTop (𝓝 (t / b ^ 2)) :=
    hH.div hden (ne_of_gt (sq_pos_of_pos hb))
  have hLpos : ∀ᶠ n : ℕ in atTop, 0 < L n := hL.eventually_gt_atTop 0
  have hBne : ∀ᶠ n : ℕ in atTop, B n ≠ 0 := by
    have hBpositive : ∀ᶠ n : ℕ in atTop, 0 < B n / L n := by
      filter_upwards [hB.eventually (Ioi_mem_nhds (by linarith : b / 2 < b))]
        with n hn
      linarith
    filter_upwards [hLpos, hBpositive] with n hLn hBn
    have hprod : 0 < (B n / L n) * L n := mul_pos hBn hLn
    have heq : (B n / L n) * L n = B n := by field_simp
    rw [heq] at hprod
    exact ne_of_gt hprod
  have heq : (fun n => (H n / B n ^ 2) / L n) =ᶠ[atTop]
      fun n => (H n / L n ^ 3) / (B n / L n) ^ 2 := by
    filter_upwards [hLpos, hBne] with n hLn hBn
    field_simp
  exact hratio.congr' heq.symm

/-- The raw finite-horizon endpoint decomposition has a polynomial bound when
the large-drop scale is `b log N`, the horizon is `t log^3 N`, the endpoint
threshold is `ζ log N`, and the selected population has size at most `N^a`.
The effective drawdown rate is `q`; the strict inequality is precisely the
remaining exponent margin in (4.16). -/
private lemma eventually_probability_le_polynomial_of_raw_endpoint_bound
    {P : ℕ → ℝ≥0∞} {m N H : ℕ → ℕ} {B threshold : ℕ → ℝ}
    {a b t zeta q : ℝ}
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3)
      atTop (𝓝 t))
    (hB : Tendsto (fun n => B n / Real.log (N n : ℝ)) atTop (𝓝 b))
    (hthreshold : Tendsto
      (fun n => threshold n / Real.log (N n : ℝ)) atTop (𝓝 zeta))
    (ht : 0 < t) (hb : 1 < b)
    (hmargin : a + zeta < q * t / b ^ 2)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ (N n : ℝ) ^ a)
    (hraw : ∀ᶠ n : ℕ in atTop,
      P n ≤ (N n : ℝ≥0∞) *
          (((H n : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (Real.exp (-B n))) +
        (m n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (threshold n)) *
            ENNReal.ofReal (Real.exp
              (-q * ((H n : ℝ) / B n ^ 2))))) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ᶠ n : ℕ in atTop,
      P n ≤ ENNReal.ofReal (Real.exp (-epsilon * Real.log (N n : ℝ))) := by
  let L : ℕ → ℝ := fun n => Real.log (N n : ℝ)
  let U : ℕ → ℝ := fun n => (H n : ℝ)
  have hNcast : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hL : Tendsto L atTop atTop := by
    exact Real.tendsto_log_atTop.comp hNcast
  have hLpos : ∀ᶠ n : ℕ in atTop, 0 < L n := hL.eventually_gt_atTop 0
  have hUscale : Tendsto (fun n => U n / L n ^ 3) atTop (𝓝 t) := by
    simpa [L, U] using hH
  have hBscale : Tendsto (fun n => B n / L n) atTop (𝓝 b) := by
    simpa [L] using hB
  have hthresholdScale : Tendsto (fun n => threshold n / L n)
      atTop (𝓝 zeta) := by
    simpa [L] using hthreshold
  have hUbound : ∀ᶠ n : ℕ in atTop,
      U n ≤ (t + 1) * L n ^ (3 : ℝ) := by
    have hratio := hUscale.eventually
      (Iio_mem_nhds (by linarith : t < t + 1))
    filter_upwards [hratio, hLpos] with n hratio hLn
    calc
      U n ≤ (t + 1) * L n ^ 3 :=
        ((div_lt_iff₀ (pow_pos hLn 3)).mp hratio).le
      _ = (t + 1) * L n ^ (3 : ℝ) := by
        congr 1
        exact (Real.rpow_natCast (L n) 3).symm
  have hlogH : Tendsto (fun n => Real.log (U n + 1) / L n)
      atTop (𝓝 0) := by
    exact Asymptotics.tendsto_log_add_one_div_scale_of_power_bound hL
      (Filter.Eventually.of_forall (fun n => Nat.cast_nonneg (H n)))
      (by linarith : 0 ≤ t + 1)
      (by norm_num : (0 : ℝ) < 3) hUbound
  have hHB : Tendsto (fun n => (U n / B n ^ 2) / L n)
      atTop (𝓝 (t / b ^ 2)) :=
    tendsto_horizon_div_square_div_log hL hUscale hBscale (by linarith)
  have hrate1 : Tendsto
      (fun n => (L n + 2 * Real.log (U n + 1) - B n) / L n)
      atTop (𝓝 (1 - b)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hsum := (hone.add (hlogH.const_mul 2)).sub hBscale
    have heq : (fun n => (L n + 2 * Real.log (U n + 1) - B n) / L n) =ᶠ[atTop]
        fun n => 1 + 2 * (Real.log (U n + 1) / L n) - B n / L n := by
      filter_upwards [hLpos] with n hn
      field_simp
    simpa using hsum.congr' heq.symm
  have hrate2 : Tendsto
      (fun n => (a * L n + threshold n - q * (U n / B n ^ 2)) / L n)
      atTop (𝓝 (a + zeta - q * (t / b ^ 2))) := by
    have ha : Tendsto (fun _ : ℕ => (a : ℝ)) atTop (𝓝 a) := tendsto_const_nhds
    have hsum := (ha.add hthresholdScale).sub (hHB.const_mul q)
    have heq : (fun n => (a * L n + threshold n - q * (U n / B n ^ 2)) / L n)
        =ᶠ[atTop] fun n => a + threshold n / L n -
          q * ((U n / B n ^ 2) / L n) := by
      filter_upwards [hLpos] with n hn
      field_simp
    simpa using hsum.congr' heq.symm
  let epsilon : ℝ := min (b - 1) (q * t / b ^ 2 - (a + zeta)) / 4
  have hgap1 : 0 < b - 1 := by linarith
  have hgap2 : 0 < q * t / b ^ 2 - (a + zeta) := by linarith
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    positivity
  have hrate1gap : 1 - b < -2 * epsilon := by
    dsimp [epsilon]
    have hmin : min (b - 1) (q * t / b ^ 2 - (a + zeta)) ≤ b - 1 :=
      min_le_left _ _
    linarith
  have hrate2gap : a + zeta - q * (t / b ^ 2) < -2 * epsilon := by
    dsimp [epsilon]
    have hmin : min (b - 1) (q * t / b ^ 2 - (a + zeta)) ≤
        q * t / b ^ 2 - (a + zeta) := min_le_right _ _
    have hbpos : 0 < b := by linarith
    have hratio : q * (t / b ^ 2) = q * t / b ^ 2 := by ring
    rw [hratio]
    linarith
  have hrate1event : ∀ᶠ n : ℕ in atTop,
      (L n + 2 * Real.log (U n + 1) - B n) / L n < -2 * epsilon :=
    hrate1.eventually (Iio_mem_nhds hrate1gap)
  have hrate2event : ∀ᶠ n : ℕ in atTop,
      (a * L n + threshold n - q * (U n / B n ^ 2)) / L n < -2 * epsilon :=
    hrate2.eventually (Iio_mem_nhds hrate2gap)
  have hrate1uniform : ∀ᶠ n : ℕ in atTop,
      (L n + 2 * Real.log (U n + 1) - B n) / L n < -epsilon - epsilon := by
    filter_upwards [hrate1event] with n hn
    linarith
  have hrate2uniform : ∀ᶠ n : ℕ in atTop,
      (a * L n + threshold n - q * (U n / B n ^ 2)) / L n < -epsilon - epsilon := by
    filter_upwards [hrate2event] with n hn
    linarith
  have hsumExp : ∀ᶠ n : ℕ in atTop,
      Real.exp (L n + 2 * Real.log (U n + 1) - B n) +
        Real.exp (a * L n + threshold n - q * (U n / B n ^ 2)) ≤
          Real.exp (-epsilon * L n) := by
    have hsum := Asymptotics.eventually_sum_exp_le_exp_mul_of_uniform_gap
      (F := Finset.univ)
      (g := L)
      (e := fun (n : ℕ) (i : Fin 2) =>
        if i.val = 0 then L n + 2 * Real.log (U n + 1) - B n
        else a * L n + threshold n - q * (U n / B n ^ 2))
      (-epsilon) epsilon hepsilon hL (by
        intro i hi
        fin_cases i
        · simpa using hrate1uniform
        · simpa using hrate2uniform)
    filter_upwards [hsum] with n hn
    simpa using hn
  have hpowN : ∀ᶠ n : ℕ in atTop,
      (N n : ℝ) = Real.exp (L n) := by
    filter_upwards [hLpos] with n hn
    have hnNat : 0 < N n := by
      by_contra h
      have hz : N n = 0 := Nat.eq_zero_of_not_pos h
      simp [L, hz] at hn
    have hnReal : 0 < (N n : ℝ) := by exact_mod_cast hnNat
    simp [L, Real.exp_log hnReal]
  refine ⟨epsilon, hepsilon, ?_⟩
  filter_upwards [hraw, hm, hsumExp, hLpos, hpowN]
    with n hrawn hmn hsumExpx nLpos hpowNn
  have hNpos : 0 < (N n : ℝ) := by
    have hnNat : 0 < N n := by
      by_contra h
      have hz : N n = 0 := Nat.eq_zero_of_not_pos h
      simp [L, hz] at nLpos
    exact_mod_cast hnNat
  have hUplus : 0 < U n + 1 := by dsimp [U]; positivity
  have hNatSquareCast : ((H n : ℝ≥0∞) + 1) ^ 2 =
      ENNReal.ofReal (((H n : ℝ) + 1) ^ 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg (H n)) (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (H n : ℝ) + 1)]
  have hfirstEq : (N n : ℝ≥0∞) *
      (((H n : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (Real.exp (-B n))) =
      ENNReal.ofReal (Real.exp (L n + 2 * Real.log (U n + 1) - B n)) := by
    rw [hNatSquareCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((H n : ℝ) + 1) ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N n : ℝ))]
    rw [hpowNn]
    have hpow : (U n + 1) ^ 2 = Real.exp (2 * Real.log (U n + 1)) := by
      calc
        (U n + 1) ^ 2 = (Real.exp (Real.log (U n + 1))) ^ 2 := by
          rw [Real.exp_log hUplus]
        _ = Real.exp (2 * Real.log (U n + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
    rw [hpow]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hmENN : (m n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a * L n)) := by
    calc
      (m n : ℝ≥0∞) = ENNReal.ofReal (m n : ℝ) :=
        (ENNReal.ofReal_natCast (m n)).symm
      _ ≤ ENNReal.ofReal ((N n : ℝ) ^ a) :=
        ENNReal.ofReal_le_ofReal hmn
      _ = ENNReal.ofReal (Real.exp (a * L n)) := by
        rw [Real.rpow_def_of_pos hNpos]
        dsimp [L]
        congr 1
        ring
  have hsecondUpper : (m n : ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp (threshold n)) *
        ENNReal.ofReal (Real.exp (-q * (U n / B n ^ 2)))) ≤
      ENNReal.ofReal (Real.exp (a * L n + threshold n - q * (U n / B n ^ 2))) := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (a * L n)) *
          (ENNReal.ofReal (Real.exp (threshold n)) *
            ENNReal.ofReal (Real.exp (-q * (U n / B n ^ 2)))) :=
        mul_le_mul_of_nonneg_right hmENN (by positivity)
      _ = ENNReal.ofReal (Real.exp (a * L n + threshold n -
          q * (U n / B n ^ 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (threshold n)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (a * L n))]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hsumUpper :
      (N n : ℝ≥0∞) *
          (((H n : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (Real.exp (-B n))) +
        (m n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (threshold n)) *
            ENNReal.ofReal (Real.exp (-q * (U n / B n ^ 2)))) ≤
      ENNReal.ofReal (Real.exp (-epsilon * L n)) := by
    rw [hfirstEq]
    calc
      _ ≤ ENNReal.ofReal
            (Real.exp (L n + 2 * Real.log (U n + 1) - B n)) +
          ENNReal.ofReal
            (Real.exp (a * L n + threshold n - q * (U n / B n ^ 2))) := by
        exact add_le_add le_rfl hsecondUpper
      _ = ENNReal.ofReal
          (Real.exp (L n + 2 * Real.log (U n + 1) - B n) +
            Real.exp (a * L n + threshold n - q * (U n / B n ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      _ ≤ ENNReal.ofReal (Real.exp (-epsilon * L n)) :=
        ENNReal.ofReal_le_ofReal hsumExpx
  calc
    P n ≤ (N n : ℝ≥0∞) *
          (((H n : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (Real.exp (-B n))) +
        (m n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (threshold n)) *
            ENNReal.ofReal (Real.exp (-q * (U n / B n ^ 2)))) := hrawn
    _ ≤ ENNReal.ofReal (Real.exp (-epsilon * L n)) := hsumUpper
    _ = ENNReal.ofReal (Real.exp (-epsilon * Real.log (N n : ℝ))) := by
      rfl


/-- A selected-population endpoint bound follows from a supplied
finite-horizon estimate and the logarithmic scale assumptions.  The estimate
has the two terms produced by the branching decomposition and a one-walk
endpoint bound. -/
theorem eventually_finiteRootStepFieldLaw_firstNSelectedEndpointBelow_le_polynomial_of_finiteHorizonEstimate
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    {m N H : ℕ → ℕ} (horder : ∀ n,
      LinearOrder (RootIndexed.TreeNode (Fin (m n)) ℕ))
    {B threshold : ℕ → ℝ} {a b t zeta q : ℝ}
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3)
      atTop (𝓝 t))
    (hB : Tendsto (fun n => B n / Real.log (N n : ℝ)) atTop (𝓝 b))
    (hthreshold : Tendsto
      (fun n => threshold n / Real.log (N n : ℝ)) atTop (𝓝 zeta))
    (ht : 0 < t) (hb : 1 < b)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ (N n : ℝ) ^ a)
    (hmargin : a + zeta < q * t / b ^ 2)
    (hfinite : ∀ᶠ n : ℕ in atTop,
      (finiteRootStepFieldLaw μ (m n))
        (@firstNSelectedEndpointBelow (m n) (N n) (H n) (horder n)
          (threshold n)) ≤
      (N n : ℝ≥0∞) *
          (((H n : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (Real.exp (-B n))) +
        (m n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (threshold n)) *
            ENNReal.ofReal (Real.exp (-q * ((H n : ℝ) / B n ^ 2))))) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ᶠ n : ℕ in atTop,
      (finiteRootStepFieldLaw μ (m n))
        (@firstNSelectedEndpointBelow (m n) (N n) (H n) (horder n)
          (threshold n)) ≤
        ENNReal.ofReal (Real.exp (-epsilon * Real.log (N n : ℝ))) := by
  let P : ℕ → ℝ≥0∞ := fun n =>
    (finiteRootStepFieldLaw μ (m n))
      (@firstNSelectedEndpointBelow (m n) (N n) (H n) (horder n)
        (threshold n))
  have hfiniteP : ∀ᶠ n : ℕ in atTop,
      P n ≤ (N n : ℝ≥0∞) *
          (((H n : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (Real.exp (-B n))) +
        (m n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (threshold n)) *
            ENNReal.ofReal (Real.exp (-q * ((H n : ℝ) / B n ^ 2)))) := by
    simpa [P] using hfinite
  have hpost := eventually_probability_le_polynomial_of_raw_endpoint_bound
    (P := P) (m := m) (N := N) (H := H) (B := B)
    (threshold := threshold) (a := a) (b := b) (t := t) (zeta := zeta)
    (q := q) hN hH hB hthreshold ht hb hmargin hm hfiniteP
  simpa [P] using hpost

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
