/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Analysis.Asymptotics.Scale.Block.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deadline and vertical budget for stable selection growth

## Internal proof declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.exists_growth_deadline_and_margin`:
  for a divergent clock κ_N and positive K, ε, γ, a sufficiently large fixed λ
  gives m=floor((λ/2)log(N)κ_N), q=floor(γ log(N)) with m+q≤floor(λ log(N)κ_N)
  and Rq<ε(K/κ_N)m. The same strict margin holds at every growth generation.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8, p.18. This proves the sufficient large-λ
budget; it does not assert the literal arbitrary-λ version.
-/
section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower
open BranchProc BranchProc.ProbabilityTheory _root_.Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

private lemma floor_mul_ratio {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N => (⌊c*Q N⌋₊ : ℝ)/Q N) atTop (𝓝 c) := by
  have ht := (Asymptotics.tendsto_floorBlockLength_div_argument
    (hQ.const_mul_atTop hc)).mul_const c
  convert ht.congr' ?_ using 1
  · simp
  filter_upwards [hQ.eventually_gt_atTop 0] with N hn
  dsimp [Asymptotics.floorBlockLength]
  field_simp

/-- Reserve survival time and growth time inside the same source deadline,
with a strict vertical budget. Only divergence of the clock is needed. -/
lemma exists_growth_deadline_and_margin
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    {K ε γ R : ℝ} (hK : 0 < K) (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R)
    (h₀ : ℝ) :
    ∃ lambda0 : ℝ, 0 < lambda0 ∧ ∀ lambda : ℝ, lambda0 < lambda → h₀ < lambda/2 ∧
      ∀ᶠ N : ℕ in atTop,
        let L := Real.log (N : ℝ)
        let m := ⌊(lambda/2)*(L*κ N)⌋₊
        let q := ⌊γ*L⌋₊
        0 < m ∧ 0 < q ∧ m+q ≤ ⌊lambda*(L*κ N)⌋₊ ∧
          R*(q : ℝ) < ε*(K/κ N)*m ∧
          ∀ k : ℕ, k ≤ q →
            (1+ε)*(K/κ N)*m+R*k < (1+2*ε)*(K/κ N)*(m+k) := by
  let lambda0 := max 0 (max (2*h₀) (2*(R*γ)/(ε*K)))+1
  have hlambda0 : 0 < lambda0 := by dsimp [lambda0]; positivity
  refine ⟨lambda0,hlambda0,?_⟩
  intro lambda hlambda
  have hlambdap : 0 < lambda := hlambda0.trans hlambda
  have hhalf : 0 < lambda/2 := by positivity
  have htime : h₀ < lambda/2 := by
    have := le_trans (le_max_left (2*h₀) (2*(R*γ)/(ε*K)))
      (le_max_right 0 (max (2*h₀) (2*(R*γ)/(ε*K))))
    dsimp [lambda0] at hlambda
    linarith
  have hmargin : R*γ < ε*K*(lambda/2) := by
    have hbig := le_trans (le_max_right (2*h₀) (2*(R*γ)/(ε*K)))
      (le_max_right 0 (max (2*h₀) (2*(R*γ)/(ε*K))))
    have hquot : 2*(R*γ)/(ε*K) < lambda := by dsimp [lambda0] at hlambda; linarith
    have := (div_lt_iff₀ (mul_pos hε hK)).mp hquot
    nlinarith
  refine ⟨htime,?_⟩
  let L := fun N : ℕ => Real.log (N : ℝ)
  let Q := fun N => L N*κ N
  let m := fun N => ⌊(lambda/2)*Q N⌋₊
  let q := fun N => ⌊γ*L N⌋₊
  let H := fun N => ⌊lambda*Q N⌋₊
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := hL.atTop_mul_atTop₀ hκ
  have hm := floor_mul_ratio hQ hhalf
  have hq := floor_mul_ratio hL hγ
  have hH := floor_mul_ratio hQ hlambdap
  have hqQ : Tendsto (fun N => (q N : ℝ)/Q N) atTop (𝓝 0) := by
    have ht := hq.mul (tendsto_inv_atTop_zero.comp hκ)
    convert ht using 1 <;> simp [Q,q,div_eq_mul_inv,mul_assoc,mul_comm ]
  have hdeadline : ∀ᶠ N in atTop, (m N : ℝ)/Q N+(q N : ℝ)/Q N < (H N : ℝ)/Q N := by
    filter_upwards [(hH.sub (hm.add hqQ)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < lambda-(lambda/2+0) by linarith))] with N hn
    change 0 < (H N : ℝ)/Q N-((m N : ℝ)/Q N+(q N : ℝ)/Q N) at hn
    linarith
  have hbudget : ∀ᶠ N in atTop, R*((q N : ℝ)/L N) < ε*K*((m N : ℝ)/Q N) := by
    filter_upwards [((hm.const_mul (ε*K)).sub (hq.const_mul R)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < ε*K*(lambda/2)-R*γ by linarith))] with N hn
    change 0 < ε*K*((m N : ℝ)/Q N)-R*((q N : ℝ)/L N) at hn
    linarith
  filter_upwards [hdeadline,hbudget,hL.eventually_gt_atTop 0,hκ.eventually_gt_atTop 0,
    Asymptotics.eventually_floorBlockLength_pos (hQ.const_mul_atTop hhalf),
    Asymptotics.eventually_floorBlockLength_pos (hL.const_mul_atTop hγ)]
    with N hd hb hLp hκp hmp hqp
  have hstrict : R*(q N : ℝ) < ε*(K/κ N)*m N := by
    have he : ε*K*((m N : ℝ)/Q N)*L N = ε*(K/κ N)*m N := by
      dsimp [Q]
      field_simp
    have hh := mul_lt_mul_of_pos_right hb hLp
    rw [he] at hh
    have hc : R*((q N : ℝ)/L N)*L N = R*(q N : ℝ) := by field_simp
    rw [hc] at hh
    exact hh
  refine ⟨hmp,hqp,?_,hstrict,?_⟩
  · have hQp : 0 < Q N := mul_pos hLp hκp
    rw [← add_div] at hd
    have hh := (div_lt_div_iff_of_pos_right hQp).mp hd
    exact le_of_lt (by exact_mod_cast hh)
  · intro k hk
    have hstep : R*(k : ℝ) ≤ R*(q N : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hR
    calc
      (1+ε)*(K/κ N)*m N+R*k ≤ (1+ε)*(K/κ N)*m N+R*q N :=
        by linarith
      _ < (1+ε)*(K/κ N)*m N+ε*(K/κ N)*m N := by linarith
      _ = (1+2*ε)*(K/κ N)*m N := by ring
      _ ≤ (1+2*ε)*(K/κ N)*(m N+k) := by
        apply mul_le_mul_of_nonneg_left
        · exact_mod_cast Nat.le_add_right (m N) k
        · positivity


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower
