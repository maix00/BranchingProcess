/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Backward envelope for truncated population growth

## Public declarations

* `terminalCapacity_le_of_truncatedGrowth`: If L(j+1) ≥ min(C(j+1), r L(j)) and the terminal backward envelope holds, then L(k) ≥ C(k).
* `floor_le_pow_mul_floor_of_growthSlack`: Strict multiplicative growth slack absorbs flooring errors in the backward envelope.
* `terminalFloorCapacity_le_of_truncatedGrowth`: Rounded capacity and real growth bounds imply terminal fill.
* `floor_exp_le_pow_mul_floor_exp_of_terminalSlope`: An exponential capacity with strict terminal backward slope satisfies the rounded multiplicative envelope.
* `eventually_exp_roundingSlack`: Positive profiles at diverging scales eventually have enough rounding slack uniformly.
* `measure_terminalCapacity_failure_le`: If each growth step fails with probability ≤ q when size ≥ L, terminal underfill has probability ≤ kq.
* `measure_terminalCapacity_failure_on_le`: The same kq bound on terminal underfill restricted to an event with adequate initial count.
* `terminalCapacity_le_pow_mul_of_boundedGrowth`: An upper reproduction bound yields a necessary terminal backward capacity envelope.
* `eventually_floor_exp_gt_mul_floor_exp_of_gap`: Diverging logarithmic gaps eventually exceed every fixed reproduction factor, even after flooring.

These estimates support a terminal-capacity repair to the recursive selection argument in B. Mallein,
*Branching random walk with selection at critical rate*, arXiv:1502.07390v3, Theorem 4.2,
pp. 25–26. They explicitly retain the backward capacity envelope rather than asserting terminal fill
under continuity alone.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators Classical
namespace BranchProc
open Filter
open scoped Topology

/-- Backward terminal envelope for truncated deterministic growth. The actual
capacity can fluctuate before the terminal time; only suffix growth constraints
relative to the final capacity are needed. -/
theorem terminalCapacity_le_of_truncatedGrowth
    (r : ℝ) (hr : 0 ≤ r) (C L : ℕ → ℝ) (k : ℕ)
    (hstep : ∀ j < k, min (C (j+1)) (r * L j) ≤ L (j+1))
    (hstart : C k ≤ r^k * L 0)
    (henvelope : ∀ j ≤ k, C k ≤ r^(k-j) * C j) :
    C k ≤ L k := by
  have h (j : ℕ) (hj : j ≤ k) : C k ≤ r^(k-j) * L j := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      have hj' : j < k := Nat.lt_of_succ_le hj
      have hdiff : k-j = (k-(j+1))+1 := by omega
      have hg : C k ≤ r^(k-(j+1)) * (r * L j) := by
        have hi := ih (Nat.le_of_lt hj')
        rwa [hdiff,pow_succ,mul_assoc] at hi
      have hc := henvelope (j+1) hj
      have hp : 0 ≤ r^(k-(j+1)) := pow_nonneg hr _
      have hm : C k ≤ r^(k-(j+1)) * min (C (j+1)) (r*L j) := by
        rw [mul_min_of_nonneg _ _ hp]
        exact le_min hc hg
      exact hm.trans (mul_le_mul_of_nonneg_left (hstep j hj') hp)
  simpa using h k le_rfl



/-- If a positive population eventually grows at a fixed rate up to capacity,
and the capacity grows more slowly, then every sufficiently late generation
fills the capacity. -/
theorem eventually_capacity_le_of_truncatedGrowth
    (r s : ℝ) (hs : 0 ≤ s) (hsr : s < r) (C L : ℕ → ℝ)
    (hC : ∀ n, 0 ≤ C n)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hstep : ∀ᶠ n in atTop, min (C (n+1)) (r * L n) ≤ L (n+1))
    (hgrowth : ∀ᶠ n in atTop, C (n+1) ≤ s * C n) :
    ∀ᶠ n in atTop, C n ≤ L n := by
  have hr : 0 < r := hs.trans_lt hsr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.and (hstep.and hgrowth))
  have hL0 := (hN N le_rfl).1
  have hsuf (j k : ℕ) : C (N+j+k) ≤ s^k * C (N+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ s * C (N+j+k) := (hN _ (by omega)).2.2
        _ ≤ s * (s^k*C (N+j)) := mul_le_mul_of_nonneg_left ih hs
        _ = _ := by rw [pow_succ]; ring
  have heq (j k : ℕ) (hj : j ≤ k) : C (N+k) ≤ r^(k-j) * C (N+j) := by
    have h := hsuf j (k-j)
    rw [show N+j+(k-j)=N+k by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsr.le _) (hC _))
  have hlim : Tendsto (fun k : ℕ => (s/r)^k * C N) atTop (𝓝 0) := by
    have hratio : s/r < 1 := (div_lt_one hr).mpr hsr
    have hnonneg : 0 ≤ s/r := div_nonneg hs hr.le
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hratio).mul_const (C N)
  have hstart : ∀ᶠ k in atTop, C (N+k) ≤ r^k * L N := by
    filter_upwards [(tendsto_order.1 hlim).2 _ hL0] with k hk
    have h := hsuf 0 k
    simp only [add_zero] at h
    refine h.trans ?_
    have hk' : s^k * C N ≤ r^k * L N := by
      rw [div_pow,div_mul_eq_mul_div] at hk
      exact le_of_lt ((div_lt_iff₀ (pow_pos hr _)).mp hk) |>.trans_eq (mul_comm _ _)
    exact hk'
  obtain ⟨K,hK⟩ := eventually_atTop.mp hstart
  refine eventually_atTop.mpr ⟨N+K,?_⟩
  intro n hn
  let k := n-N
  have hn' : n=N+k := by dsimp [k]; omega
  rw [hn']
  apply terminalCapacity_le_of_truncatedGrowth r hr.le (fun j => C (N+j)) (fun j => L (N+j)) k
  · intro j hj
    simpa only [Nat.add_assoc] using (hN (N+j) (by omega)).2.1
  · simpa using hK k (by dsimp [k]; omega)
  · exact fun j hj => heq j k hj


/-- A strict multiplicative envelope for real capacities survives flooring
when the earlier capacity is large enough to absorb the unit rounding error. -/
theorem floor_le_pow_mul_floor_of_growthSlack
    (r s x y : ℝ) (hxy : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hslack : r ≤ (r-s)*y)
    (l : ℕ) (hl : 0 < l) (hgrowth : x ≤ s^l*y) :
    (⌊x⌋₊ : ℝ) ≤ r^l*(⌊y⌋₊ : ℝ) := by
  have hr : 0 ≤ r := hs.trans hsr
  have hfy : y-1 ≤ (⌊y⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one y]
  have hsy : s*y ≤ r*(⌊y⌋₊ : ℝ) := by
    calc
      s*y ≤ r*(y-1) := by nlinarith
      _ ≤ r*(⌊y⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hfy hr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  calc
    (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxy
    _ ≤ s^(m+1)*y := hgrowth
    _ = s^m*(s*y) := by rw [pow_succ,mul_assoc]
    _ ≤ r^m*(s*y) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs hsr _) (mul_nonneg hs hy)
    _ ≤ r^m*(r*(⌊y⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hsy (pow_nonneg hr _)
    _ = r^(m+1)*(⌊y⌋₊ : ℝ) := by rw [pow_succ,mul_assoc]


/-- Terminal backward envelope for rounded capacities, using a strict growth slack
rather than imposing a uniform adjacent-step bound. -/
theorem terminalFloorCapacity_le_of_truncatedGrowth
    (r s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (C L : ℕ → ℝ) (k : ℕ)
    (hC : ∀ j ≤ k, 0 ≤ C j)
    (hslack : ∀ j < k, r ≤ (r-s)*C j)
    (hstep : ∀ j < k, min (⌊C (j+1)⌋₊ : ℝ) (r * L j) ≤ L (j+1))
    (hstart : (⌊C k⌋₊ : ℝ) ≤ r^k * L 0)
    (henvelope : ∀ j < k, C k ≤ s^(k-j)*C j) :
    (⌊C k⌋₊ : ℝ) ≤ L k := by
  apply terminalCapacity_le_of_truncatedGrowth r (hs.trans hsr)
    (fun j => (⌊C j⌋₊ : ℝ)) L k hstep hstart
  intro j hj
  by_cases he : j = k
  · subst j
    simp
  · have hj' := lt_of_le_of_ne hj he
    exact floor_le_pow_mul_floor_of_growthSlack r s (C k) (C j)
      (hC k le_rfl) (hC j hj) hs hsr (hslack j hj') (k-j) (Nat.sub_pos_of_lt hj') (henvelope j hj')



/-- Exponential capacity profiles with a terminal backward slope have the
rounded backward-envelope property. -/
theorem floor_exp_le_pow_mul_floor_exp_of_terminalSlope
    (a c d : ℝ) (h : ℕ → ℝ) (k j : ℕ) (hj : j < k)
    (hcd : c ≤ d)
    (hslope : a*(h k-h j) ≤ (k-j:ℕ)*c)
    (hslack : Real.exp d ≤ (Real.exp d-Real.exp c)*Real.exp (a*h j)) :
    (⌊Real.exp (a*h k)⌋₊ : ℝ) ≤ (Real.exp d)^(k-j)*(⌊Real.exp (a*h j)⌋₊ : ℝ) := by
  have hexp : Real.exp (a*h k) ≤ (Real.exp c)^(k-j)*Real.exp (a*h j) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  exact floor_le_pow_mul_floor_of_growthSlack (Real.exp d) (Real.exp c) _ _
    (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_le_exp.mpr hcd)
    hslack (k-j) (Nat.sub_pos_of_lt hj) hexp



/-- Uniform rounding slack for any positive lower bound on a divergent
exponential profile, with strict upper growth-rate margin. -/
theorem eventually_exp_roundingSlack
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (c d hmin : ℝ) (hcd : c < d) (hhmin : 0 < hmin) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, hmin ≤ x →
      Real.exp d ≤ (Real.exp d-Real.exp c)*Real.exp (a N*x) := by
  have hgap : 0 < Real.exp d-Real.exp c := sub_pos.mpr (Real.exp_lt_exp.mpr hcd)
  have hlim : Tendsto (fun N => (Real.exp d-Real.exp c)*Real.exp (a N*hmin)) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hhmin)).const_mul_atTop hgap)
  have h₁ := (tendsto_atTop.1 hlim) (Real.exp d)
  have h₂ := (tendsto_atTop.1 ha) 0
  filter_upwards [h₁,h₂] with N hN haN
  intro x hx
  exact hN.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx haN)) hgap.le)


open MeasureTheory
open scoped ENNReal

/-- Finite-horizon fill: each step fails with probability at most q whenever
the current population is at least Lmin. If all prescribed capacities are
at least Lmin and growth rate is at least one, no such failure implies the
terminal backward envelope and hence full terminal capacity. -/
theorem measure_terminalCapacity_failure_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℝ) (hr : 1 ≤ r) (C : ℕ → ℝ) (L : ℕ → Ω → ℝ)
    (k : ℕ) (Lmin : ℝ) (hmin : 0 ≤ Lmin) (q : ℝ≥0∞)
    (hcap : ∀ j ≤ k, Lmin ≤ C j)
    (hinit : ∀ ω, Lmin ≤ L 0 ω)
    (hstart : ∀ ω, C k ≤ r^k * L 0 ω)
    (henvelope : ∀ j ≤ k, C k ≤ r^(k-j)*C j)
    (hbad : ∀ j < k, μ {ω | Lmin ≤ L j ω ∧ L (j+1) ω < min (C (j+1)) (r*L j ω)} ≤ q) :
    μ {ω | L k ω < C k} ≤ (k : ℝ≥0∞) * q := by
  let bad (j : ℕ) := {ω | Lmin ≤ L j ω ∧ L (j+1) ω < min (C (j+1)) (r*L j ω)}
  have hsubset : {ω | L k ω < C k} ⊆ ⋃ j : Fin k, bad j := by
    intro ω hω
    by_contra! hn
    have hsafe : ∀ j < k, ω ∉ bad j := fun j hj h => hn (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
    have hlower (j : ℕ) (hj : j ≤ k) : Lmin ≤ L j ω := by
      induction j with
      | zero => exact hinit ω
      | succ j ih =>
        have hj' := Nat.lt_of_succ_le hj
        have hl := ih hj'.le
        have hs : min (C (j+1)) (r*L j ω) ≤ L (j+1) ω := by
          by_contra! h
          exact hsafe j hj' ⟨hl,h⟩
        apply le_trans (le_min (hcap _ hj) ?_) hs
        calc
          Lmin ≤ L j ω := hl
          _ = 1*L j ω := (one_mul _).symm
          _ ≤ r*L j ω := mul_le_mul_of_nonneg_right hr (hmin.trans hl)
    have hstep : ∀ j < k, min (C (j+1)) (r*L j ω) ≤ L (j+1) ω := by
      intro j hj
      by_contra! h
      exact hsafe j hj ⟨hlower j hj.le,h⟩
    exact (not_lt_of_ge (terminalCapacity_le_of_truncatedGrowth r (zero_le_one.trans hr) C
      (fun j => L j ω) k hstep (hstart ω) henvelope)) hω
  calc
    _ ≤ μ (⋃ j : Fin k, bad j) := measure_mono hsubset
    _ ≤ ∑' j : Fin k, μ (bad j) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin k, q := tsum_le_tsum fun j => hbad j j.isLt
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]


theorem measure_terminalCapacity_failure_on_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℝ) (hr : 1 ≤ r) (C : ℕ → ℝ) (L : ℕ → Ω → ℝ)
    (k : ℕ) (Lmin : ℝ) (hmin : 0 ≤ Lmin) (q : ℝ≥0∞)
    (hcap : ∀ j ≤ k, Lmin ≤ C j)
    (E : Set Ω)
    (hinit : ∀ ω ∈ E, Lmin ≤ L 0 ω)
    (hstart : ∀ ω ∈ E, C k ≤ r^k * L 0 ω)
    (henvelope : ∀ j ≤ k, C k ≤ r^(k-j)*C j)
    (hbad : ∀ j < k, μ {ω | Lmin ≤ L j ω ∧ L (j+1) ω < min (C (j+1)) (r*L j ω)} ≤ q) :
    μ (E ∩ {ω | L k ω < C k}) ≤ (k : ℝ≥0∞) * q := by
  let bad (j : ℕ) := {ω | Lmin ≤ L j ω ∧ L (j+1) ω < min (C (j+1)) (r*L j ω)}
  have hsubset : E ∩ {ω | L k ω < C k} ⊆ ⋃ j : Fin k, bad j := by
    intro ω hω
    by_contra! hn
    have hsafe : ∀ j < k, ω ∉ bad j := fun j hj h => hn (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
    have hlower (j : ℕ) (hj : j ≤ k) : Lmin ≤ L j ω := by
      induction j with
      | zero => exact hinit ω hω.1
      | succ j ih =>
        have hj' := Nat.lt_of_succ_le hj
        have hl := ih hj'.le
        have hs : min (C (j+1)) (r*L j ω) ≤ L (j+1) ω := by
          by_contra! h
          exact hsafe j hj' ⟨hl,h⟩
        apply le_trans (le_min (hcap _ hj) ?_) hs
        calc
          Lmin ≤ L j ω := hl
          _ = 1*L j ω := (one_mul _).symm
          _ ≤ r*L j ω := mul_le_mul_of_nonneg_right hr (hmin.trans hl)
    have hstep : ∀ j < k, min (C (j+1)) (r*L j ω) ≤ L (j+1) ω := by
      intro j hj
      by_contra! h
      exact hsafe j hj ⟨hlower j hj.le,h⟩
    exact (not_lt_of_ge (terminalCapacity_le_of_truncatedGrowth r (zero_le_one.trans hr) C
      (fun j => L j ω) k hstep (hstart ω hω.1) henvelope)) hω.2
  calc
    _ ≤ μ (⋃ j : Fin k, bad j) := measure_mono hsubset
    _ ≤ ∑' j : Fin k, μ (bad j) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin k, q := tsum_le_tsum fun j => hbad j j.isLt
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

/-- A strictly positive growth margin absorbs the initial exponential deficit and rounding. -/
theorem eventually_terminal_capacity_le_of_growth (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ζ η H c d : ℝ) (hζ : 0 < ζ) (hc : 0 < c) (hcd : c < d) (hη : η < ζ*c)
    (hH : η < H) : ∀ᶠ n in atTop,
    (⌊Real.exp (a n*H)⌋₊:ℝ) ≤ (Real.exp d)^⌊ζ*a n⌋₊*(⌊Real.exp (a n*(H-η))⌋₊:ℝ) := by
  have hs := eventually_exp_roundingSlack a ha c d (H-η) hcd (sub_pos.mpr hH)
  have hb := ha.eventually (eventually_ge_atTop (c/(ζ*c-η)))
  have hp := ha.eventually (eventually_ge_atTop (1/ζ))
  filter_upwards [hs,hb,hp] with n hsl hbn hpn
  have hk : 0 < ⌊ζ*a n⌋₊ := Nat.floor_pos.mpr (by nlinarith [(div_le_iff₀ hζ).mp hpn])
  have hf := Nat.lt_floor_add_one (ζ*a n)
  have hmargin := (div_le_iff₀ (sub_pos.mpr hη)).mp hbn
  have hg : a n*η ≤ (⌊ζ*a n⌋₊:ℝ)*c := by
    nlinarith [mul_lt_mul_of_pos_right hf hc]
  apply floor_le_pow_mul_floor_of_growthSlack (Real.exp d) (Real.exp c) _ _
    (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_le_exp.mpr hcd.le)
    (hsl _ le_rfl) _ hk
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Bounded reproduction imposes the backward capacity envelope as a necessary condition
for exact filling, regardless of the rule used to select particles. -/
theorem terminalCapacity_le_pow_mul_of_boundedGrowth
    (B : ℕ) (C L : ℕ → ℕ) (k j : ℕ) (hj : j ≤ k)
    (hcap : L j ≤ C j)
    (hstep : ∀ i < k, L (i+1) ≤ B*L i)
    (hfill : C k ≤ L k) :
    C k ≤ B^(k-j) * C j := by
  have h (m : ℕ) (hm : j+m ≤ k) : L (j+m) ≤ B^m * C j := by
    induction m with
    | zero => simpa using hcap
    | succ m ih =>
      calc
        L (j+(m+1)) ≤ B*L (j+m) := hstep (j+m) (by omega)
        _ ≤ B*(B^m*C j) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = B^(m+1)*C j := by rw [pow_succ]; ring
  have hh := h (k-j) (by omega)
  rw [show j+(k-j)=k by omega] at hh
  exact hfill.trans hh

/-- Diverging positive logarithmic capacity gaps dominate every fixed
offspring bound after flooring. -/
theorem eventually_floor_exp_gt_mul_floor_exp_of_gap
    (B : ℕ) (x y : ℕ → ℝ)
    (hy : ∀ᶠ n in atTop, 0 ≤ y n)
    (hgap : Tendsto (fun n => x n - y n) atTop atTop) :
    ∀ᶠ n in atTop, B * ⌊Real.exp (y n)⌋₊ < ⌊Real.exp (x n)⌋₊ := by
  have hlim := Real.tendsto_exp_atTop.comp hgap
  filter_upwards [hy, (tendsto_atTop.1 hlim) ((B:ℝ)+2)] with n hyn hn
  have hey : 1 ≤ Real.exp (y n) := by simpa using Real.exp_le_exp.mpr hyn
  have hx : Real.exp (x n) = Real.exp (x n-y n)*Real.exp (y n) := by rw [← Real.exp_add]; congr 1; ring
  have h₁ : (B:ℝ)*Real.exp (y n)+1 < Real.exp (x n) := by
    rw [hx]
    change (B:ℝ)+2 ≤ Real.exp (x n-y n) at hn
    calc
      (B:ℝ)*Real.exp (y n)+1 < ((B:ℝ)+2)*Real.exp (y n) := by nlinarith
      _ ≤ Real.exp (x n-y n)*Real.exp (y n) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_nonneg (y n))
  have h₂ : ((B * ⌊Real.exp (y n)⌋₊:ℕ):ℝ)+1 ≤ Real.exp (x n) := by
    push_cast
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_nonneg (y n))) (by positivity : (0:ℝ) ≤ B)
    linarith
  have hh : B*⌊Real.exp (y n)⌋₊+1 ≤ ⌊Real.exp (x n)⌋₊ := by
    apply (Nat.le_floor_iff (Real.exp_nonneg (x n))).2
    exact_mod_cast h₂
  omega

end BranchProc
