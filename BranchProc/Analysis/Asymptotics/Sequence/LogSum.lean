/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Analysis.Asymptotics.Sequence.NegativeRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace BranchProc

/-!
# Logarithmic rates of finite sums and minima

## Public declarations

- `BranchProc.Asymptotics.tendsto_mul_log_iInf`: a nonempty finite family with one
  common normalized log limit has the same limit after taking its minimum;
  no positivity or sign restriction on the normalizer is needed.

- `eventually_one_sub_eta_sub_delta_le_log_sum_ratio`: if $F$ is finite,
  $g\to-\infty$, $q>0$ eventually,
  $0<q\le\sum_{i\in F}p_i$ eventually, each $p_i>0$ eventually, and
  $\frac{\log p_i}{g}\ge1-\eta$ eventually for every $i\in F$, then for
  every $\delta>0$ eventually
  $\frac{\log q}{g}\ge1-\eta-\delta$.
- `tendsto_log_finite_union_ratio`: if $F$ is finite, $i_0\in F$,
  $g\to-\infty$, and $p_i>0$ eventually,
  $p_{i_0}\le q\le\sum_{i\in F}p_i$ eventually, and
  $\frac{\log p_i}{g}\to r_i$ with $L\le r_i$ and $r_{i_0}=L$, then
  $\frac{\log q}{g}\to L$.

A finite sum changes a logarithmic ratio by only a vanishing additive term.
This estimate is independent of probability and path-space structure.
-/

@[expose] public section

namespace Asymptotics
open _root_.Asymptotics

open _root_.Filter
open scoped _root_.Topology _root_.ENNReal

/-- A finite minimum selects an attained term. Uniform eventual control of
all terms transfers their common logarithmic limit, even when the normalizer
changes sign or vanishes. -/
theorem tendsto_mul_log_iInf
    {I A : Type*} [Finite I] [Nonempty I] {L : Filter A}
    {p : I → A → ℝ≥0∞} {r : A → ℝ} {C : ℝ}
    (hp : ∀ i, Tendsto (fun n => r n * Real.log (p i n).toReal) L (nhds C)) :
    Tendsto (fun n => r n * Real.log (⨅ i : I, p i n).toReal) L (nhds C) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [eventually_all.2 (fun i => (hp i).eventually (Metric.ball_mem_nhds C hδ))]
    with n hn
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : I => p i n)
  have he : (⨅ j : I, p j n) = p i n := le_antisymm (iInf_le _ i) (le_iInf hi)
  rw [he]
  exact hn i

/-- If each summand has logarithmic ratio at least `1 - η`, then a finite
sum has ratio at least `1 - η - δ` eventually. The only extra cost is the
logarithm of the fixed number of summands. -/
theorem eventually_one_sub_eta_sub_delta_le_log_sum_ratio
    {ι I : Type*} [DecidableEq ι] {l : Filter I}
    (F : Finset ι)
    (g q : I → ℝ) (p : I → ι → ℝ)
    (η δ : ℝ) (hδ : 0 < δ)
    (hg : Tendsto g l atBot)
    (hqpos : ∀ᶠ x in l, 0 < q x)
    (hsum : ∀ᶠ x in l, q x ≤ ∑ i ∈ F, p x i)
    (hp : ∀ i ∈ F, ∀ᶠ x in l, 0 < p x i)
    (hlog : ∀ i ∈ F, ∀ᶠ x in l,
      1 - η ≤ Real.log (p x i) / g x) :
    ∀ᶠ x in l, 1 - η - δ ≤ Real.log (q x) / g x := by
  have hneg : ∀ᶠ x in l, g x < 0 :=
    hg.eventually (eventually_lt_atBot 0)
  have hterms : ∀ᶠ x in l, ∀ i ∈ F,
      0 < p x i ∧ 1 - η ≤ Real.log (p x i) / g x := by
    apply F.eventually_all.2
    intro i hi
    exact (hp i hi).and (hlog i hi)
  let C : ℝ := Real.log ((F.card : ℝ) + 1)
  have hC : 0 < (F.card : ℝ) + 1 := by positivity
  have herror : Tendsto (fun x => C / g x) l (𝓝 0) := by
    simpa [C, div_eq_mul_inv] using
      (tendsto_const_nhds.mul (tendsto_inv_atBot_zero.comp hg) :
        Tendsto (fun x => C * (g x)⁻¹) l (𝓝 (C * 0)))
  have hsmall : ∀ᶠ x in l, -δ < C / g x :=
    herror.eventually (lt_mem_nhds (by linarith : -δ < (0 : ℝ)))
  filter_upwards [hneg, hqpos, hsum, hterms, hsmall] with x hxneg hqx hsumx htermsx herr
  have hterm (i : ι) (hi : i ∈ F) :
      p x i ≤ Real.exp ((1 - η) * g x) := by
    have ⟨hpi, hratio⟩ := htermsx i hi
    have hlogi : Real.log (p x i) ≤ (1 - η) * g x :=
      (le_div_iff_of_neg hxneg).mp hratio
    calc
      p x i = Real.exp (Real.log (p x i)) := (Real.exp_log hpi).symm
      _ ≤ Real.exp ((1 - η) * g x) := Real.exp_le_exp.mpr hlogi
  have hsumBound :
      (∑ i ∈ F, p x i) ≤ ((F.card : ℝ) + 1) * Real.exp ((1 - η) * g x) := by
    calc
      (∑ i ∈ F, p x i) ≤ ∑ i ∈ F, Real.exp ((1 - η) * g x) :=
        Finset.sum_le_sum fun i hi => hterm i hi
      _ = (F.card : ℝ) * Real.exp ((1 - η) * g x) := by simp
      _ ≤ ((F.card : ℝ) + 1) * Real.exp ((1 - η) * g x) := by
        exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
  have hqBound : q x ≤ ((F.card : ℝ) + 1) * Real.exp ((1 - η) * g x) :=
    hsumx.trans hsumBound
  have hlogBound := Real.log_le_log hqx hqBound
  rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlogBound
  have hdiv :
      (C + (1 - η) * g x) / g x ≤
        Real.log (q x) / g x := by
    exact (div_le_div_right_of_neg hxneg).2 (by simpa [C, add_comm] using hlogBound)
  have hdivEq :
    (C + (1 - η) * g x) / g x =
        1 - η + C / g x := by
    field_simp [hxneg.ne]
    ring
  rw [hdivEq] at hdiv
  linarith

/-- A finite sum has the logarithmic rate of its slowest-decaying summand.
The rates are expressed relative to a common denominator tending to `-∞`;
the denominator's negativity reverses the order, so the relevant rate is the
minimum of the component limits. -/
theorem tendsto_log_finite_union_ratio
    {ι I : Type*} [DecidableEq ι] {l : Filter I}
    (F : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ F)
    (g q : I → ℝ) (p : I → ι → ℝ) (rate : ι → ℝ) (L : ℝ)
    (hg : Tendsto g l atBot)
    (hupper : ∀ᶠ x in l, q x ≤ ∑ i ∈ F, p x i)
    (hlower : ∀ᶠ x in l, p x i₀ ≤ q x)
    (hp : ∀ i ∈ F, ∀ᶠ x in l, 0 < p x i)
    (hlog : ∀ i ∈ F,
      Tendsto (fun x => Real.log (p x i) / g x) l (𝓝 (rate i)))
    (hL : ∀ i ∈ F, L ≤ rate i)
    (hrate : rate i₀ = L) :
    Tendsto (fun x => Real.log (q x) / g x) l (𝓝 L) := by
  have hqpos : ∀ᶠ x in l, 0 < q x := by
    filter_upwards [hp i₀ hi₀, hlower] with x hpi hqi
    exact lt_of_lt_of_le hpi hqi
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro y hy
    let δ : ℝ := (L - y) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let η : ℝ := 1 - L + δ / 2
    have hlogLower : ∀ i ∈ F, ∀ᶠ x in l,
        1 - η ≤ Real.log (p x i) / g x := by
      intro i hi
      have hnear := (hlog i hi).eventually
        (Ioi_mem_nhds (show rate i - δ / 2 < rate i by linarith))
      filter_upwards [hnear] with x hx
      have htarget : 1 - η = L - δ / 2 := by dsimp [η]; ring
      rw [htarget]
      have hrateLower : L - δ / 2 ≤ rate i - δ / 2 := by
        have := hL i hi
        linarith
      linarith
    have hsum := eventually_one_sub_eta_sub_delta_le_log_sum_ratio
      F g q p η (δ / 2) (by positivity) hg hqpos hupper
      (fun i hi => hp i hi) hlogLower
    have hsum' : ∀ᶠ x in l, L - δ ≤ Real.log (q x) / g x := by
      filter_upwards [hsum] with x hx
      have heq : 1 - η - δ / 2 = L - δ := by dsimp [η]; ring
      rw [heq] at hx
      exact hx
    have hgap : y < L - δ := by dsimp [δ]; linarith
    filter_upwards [hsum'] with x hx
    exact lt_of_lt_of_le hgap hx
  · intro y hy
    have hnear := (hlog i₀ hi₀).eventually
      (Iio_mem_nhds (by rw [hrate]; exact hy))
    have hneg : ∀ᶠ x in l, g x < 0 := hg.eventually (eventually_lt_atBot 0)
    filter_upwards [hnear, hneg, hqpos, hp i₀ hi₀,
      hlower] with x hnearx hnegx hqx hpx hlowerx
    have hlogle : Real.log (p x i₀) ≤ Real.log (q x) :=
      Real.log_le_log hpx hlowerx
    have hquot : Real.log (q x) / g x ≤
        Real.log (p x i₀) / g x :=
      (div_le_div_right_of_neg hnegx).2 hlogle
    exact lt_of_le_of_lt hquot hnearx

end Asymptotics

end
