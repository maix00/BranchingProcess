/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.Prefix
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.Calibration

/-!
# Between-grid population concentration

## Public declarations

* `measure_any_barrier_prefix_failure_of_markedCount`: Union over k+1 generations gives failure ≤(k+1)exp(−mq/4).
* `ae_eventually_notMem_of_doubleExp_probability_bound`: Summable double-exponential event bounds imply eventual nonmembership a.s.
* `ae_eventually_notMem_of_floor_probability_bound`: Floor-calibrated descendant failure implies eventual nonmembership a.s.
* `ae_eventually_barrier_prefix_family_of_marked_grid`: A large actual marked grid count yields all-generation surviving families >exp(a(B−δ−τ)).

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem measure_any_barrier_prefix_failure_of_markedCount
    {E M : Type*} [MeasurableSpace E] [MeasurableSpace M]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (mark : Step ℕ ℝ × ℕ → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ℕ ℝ => mark (ξ,i)))
    (A : Finset ℕ) (n m k : ℕ) (hm : 0 < m) (b : ℝ) (g : ℕ → ℝ)
    (F : (Fin (n+1) → ℝ) × (Fin n → M) → ℝ≥0∞)
    (hF : Measurable F) (hunit : ∀ p, F p ≤ 1)
    (hsupp : ∀ p, F p ≠ 0 →
      (∀ r : Fin (n+1), p.1 r ≤ g r) ∧
      (∀ r : Fin (k+1), p.1 ⟨n,Nat.lt_succ_self n⟩ + b ≤ g (n+r))) :
    let Ω := RootIndexed.StepField ℕ ℕ E
    let G : Set Ω := {ω | (m:ℝ≥0∞) ≤ ∑ r ∈ A, State.markedPathCount 0 mark n F
      (stateTree (fun y e => y+φ e) 0 (ω r))}
    let B := hasPathHistoryIn (ι := ℕ) φ k 0 {y | ∀ r, y r ≤ b}
    let q := (offspringFieldLaw μ B).toReal
    RootIndexed.stepFieldLaw (Root := ℕ) μ
      (G ∩ {ω | ∃ j : Fin (k+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ), (m:ℝ)*q/4 < T.card ∧
        ∀ p ∈ T, p.1 ∈ A ∧ p.2.length = n+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (n+(j:ℕ)+1), pathHistory φ (n+j) 0 (ω p.1) p.2 r ≤ g r}) ≤
      ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-((m:ℝ)*q/4))) := by
  classical
  dsimp only
  let Ω := RootIndexed.StepField ℕ ℕ E
  let G : Set Ω := {ω | (m:ℝ≥0∞) ≤ ∑ r ∈ A, State.markedPathCount 0 mark n F
      (stateTree (fun y e => y+φ e) 0 (ω r))}
  let B := hasPathHistoryIn (ι := ℕ) φ k 0 {y | ∀ r, y r ≤ b}
  let q := (offspringFieldLaw μ B).toReal
  let D : Fin (k+1) → Set Ω := fun j =>
    G ∩ {ω | ¬ ∃ T : Finset (ℕ × TreeNode ℕ), (m:ℝ)*q/4 < T.card ∧
        ∀ p ∈ T, p.1 ∈ A ∧ p.2.length = n+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (n+(j:ℕ)+1), pathHistory φ (n+j) 0 (ω p.1) p.2 r ≤ g r}
  refine le_trans (measure_mono (show G ∩ _ ⊆ ⋃ j, D j from ?_)) ?_
  · intro ω hh
    obtain ⟨j,hj⟩ := hh.2
    exact Set.mem_iUnion.mpr ⟨j,hh.1,hj⟩
  apply measure_iUnion_fin_le_card_mul
  intro j
  have hh := measure_barrier_prefix_failure_of_markedCount φ μ mark hmark A n m k j hm
    (Nat.le_of_lt_succ j.isLt) b g F hF hunit (fun p hp =>
      ⟨(hsupp p hp).1,fun r => (hsupp p hp).2 ⟨r,Nat.lt_of_lt_of_le r.isLt
          (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))⟩⟩)
  refine le_trans hh ?_
  calc
    _ ≤ 1 * ENNReal.ofReal (Real.exp (-((m:ℝ)*q/4))) :=
      mul_le_mul' (prob_le_one) le_rfl
    _ = _ := one_mul _

theorem tsum_measure_ne_top_of_doubleExp_probability_bound
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (c : ℝ) (hc : 0 < c) (Evt : ℕ → Set Ω)
    (h : ∀ᶠ n : ℕ in atTop, Q (Evt n) ≤ ENNReal.ofReal
      (((n:ℝ)+1)*Real.exp (-Real.exp (c*(n:ℝ)^(1/3:ℝ))))) :
    (∑' n, Q (Evt n)) ≠ ∞ := by
  have hsreal : Summable (fun n => Q.real (Evt n)) := by
    apply summable_of_eventually_linear_mul_doubleExp_bound c hc _ (fun _ => measureReal_nonneg)
    filter_upwards [h] with n hn
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn
    simpa only [Measure.real, ENNReal.toReal_ofReal (show 0 ≤
      ((n:ℝ)+1)*Real.exp (-Real.exp (c*(n:ℝ)^(1/3:ℝ))) by positivity)] using hh
  have hfinite : (∑' n, Q (Evt n)) ≠ ∞ := by
    convert hsreal.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := Evt n)).symm
  exact hfinite

theorem tsum_measure_ne_top_of_floor_probability_bound
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B δ τ : ℝ) (hB : 0 < B) (hτ : 0 < τ) (hc : 0 < B-δ-τ)
    (k : ℕ → ℕ) (q : ℕ → ℝ) (Evt : ℕ → Set Ω)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hq : ∀ᶠ n : ℕ in atTop, Real.exp (-((n:ℝ)^(1/3:ℝ))*δ) ≤ q n)
    (h : ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      Q (Evt n) ≤ ((k n+1:ℕ):ℝ≥0∞)*
        ENNReal.ofReal (Real.exp (-((⌊Real.exp (a*B)⌋₊:ℝ)*q n/4)))) :
    (∑' n, Q (Evt n)) ≠ ∞ := by
  apply tsum_measure_ne_top_of_doubleExp_probability_bound Q (B-δ-τ) hc Evt
  filter_upwards [hk,h,eventually_exp_floor_failure_le_doubleExp B δ τ hB hτ q hq] with n hkn hn hb
  dsimp only at hn hb
  have hcast : ((k n+1:ℕ):ℝ≥0∞) ≤ ((n+1:ℕ):ℝ≥0∞) := by
    exact_mod_cast Nat.succ_le_succ hkn
  refine hn.trans ((mul_le_mul' hcast (ENNReal.ofReal_le_ofReal hb)).trans ?_)
  rw [mul_comm (B-δ-τ), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  norm_cast

theorem tsum_measure_ne_top_of_eventually_subset_union
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A B C : ℕ → Set Ω) (hA : (∑' n, Q (A n)) ≠ ∞) (hB : (∑' n, Q (B n)) ≠ ∞)
    (h : ∀ᶠ n in atTop, C n ⊆ A n ∪ B n) : (∑' n, Q (C n)) ≠ ∞ := by
  have ha : Summable (fun n => Q.real (A n)) := ENNReal.summable_toReal hA
  have hb : Summable (fun n => Q.real (B n)) := ENNReal.summable_toReal hB
  have hc : Summable (fun n => Q.real (C n)) := by
    apply (ha.add hb).of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    calc
      Q.real (C n) ≤ Q.real (A n ∪ B n) := measureReal_mono hn
      _ ≤ Q.real (A n) + Q.real (B n) := measureReal_union_le _ _
  convert hc.tsum_ofReal_ne_top using 1
  congr 1
  ext n
  exact (ofReal_measureReal (μ := Q) (s := C n)).symm

theorem tsum_measure_barrier_prefix_family_failure_of_marked_grid_ne_top
    {E M : Type*} [MeasurableSpace E] [MeasurableSpace M]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (mark : Step ℕ ℝ × ℕ → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ℕ ℝ => mark (ξ,i)))
    (A : ℕ → Finset ℕ) (s k : ℕ → ℕ) (b : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (F : ∀ N, (Fin (s N+1) → ℝ) × (Fin (s N) → M) → ℝ≥0∞)
    (hF : ∀ N, Measurable (F N)) (hunit : ∀ N p, F N p ≤ 1)
    (hsupp : ∀ᶠ N : ℕ in atTop, ∀ p, F N p ≠ 0 →
      (∀ r : Fin (s N+1), p.1 r ≤ g N r) ∧
      (∀ r : Fin (k N+1), p.1 ⟨s N,Nat.lt_succ_self (s N)⟩ + b N ≤ g N (s N+r)))
    (B δ τ : ℝ) (hB : 0 < B) (hτ : 0 < τ) (hc : 0 < B-δ-τ)
    (hk : ∀ᶠ N : ℕ in atTop, k N ≤ N)
    (hq : ∀ᶠ N : ℕ in atTop, Real.exp (-((N:ℝ)^(1/3:ℝ))*δ) ≤
      (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0
        {y | ∀ r, y r ≤ b N})).toReal)
    (hgood : (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∑ r ∈ A N, State.markedPathCount 0 mark (s N) (F N)
          (stateTree (fun y e => y+φ e) 0 (ω r)) <
        ENNReal.ofReal (Real.exp ((N:ℝ)^(1/3:ℝ)*B))}) ≠ ∞) :
    (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ j : Fin (k N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*(B-δ-τ)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤ g N r}) ≠ ∞ := by
  classical
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let Ω := RootIndexed.StepField ℕ ℕ E
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let m := fun N : ℕ => ⌊Real.exp (a N*B)⌋₊
  let q := fun N : ℕ => (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0
    {y | ∀ r, y r ≤ b N})).toReal
  let G : ℕ → Set Ω := fun N => {ω | (m N:ℝ≥0∞) ≤
    ∑ r ∈ A N, State.markedPathCount 0 mark (s N) (F N)
      (stateTree (fun y e => y+φ e) 0 (ω r))}
  let D : ℕ → Set Ω := fun N => {ω | ∃ j : Fin (k N+1),
    ¬ ∃ T : Finset (ℕ × TreeNode ℕ), (m N:ℝ)*q N/4 < T.card ∧
      ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
        ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤ g N r}
  have hm : ∀ N, 0 < m N := by
    intro N
    apply Nat.floor_pos.mpr
    exact Real.one_le_exp (by dsimp [a]; positivity)
  have hfail : ∀ᶠ N : ℕ in atTop, Q (G N ∩ D N) ≤
      ((k N+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-((m N:ℝ)*q N/4))) :=
    by
      filter_upwards [hsupp] with N hN
      exact measure_any_barrier_prefix_failure_of_markedCount
        φ μ mark hmark (A N) (s N) (m N) (k N) (hm N) (b N) (g N) (F N) (hF N) (hunit N) hN
  have hsum := tsum_measure_ne_top_of_floor_probability_bound Q B δ τ hB hτ hc k q
    (fun N => G N ∩ D N) hk hq hfail
  let Evt : ℕ → Set Ω := fun N => {ω | ∑ r ∈ A N, State.markedPathCount 0 mark (s N) (F N)
      (stateTree (fun y e => y+φ e) 0 (ω r)) < ENNReal.ofReal (Real.exp (a N*B))}
  have hcal := eventually_exp_floor_mul_cubic_survival_ge B δ τ hB hτ q hq
  apply tsum_measure_ne_top_of_eventually_subset_union Q Evt (fun N => G N ∩ D N) _ hgood hsum
  filter_upwards [hcal] with N hNcal
  intro ω hω
  by_cases he : ω ∈ Evt N
  · exact Or.inl he
  · have hNgood : ENNReal.ofReal (Real.exp (a N*B)) ≤
          ∑ r ∈ A N, State.markedPathCount 0 mark (s N) (F N)
            (stateTree (fun y e => y+φ e) 0 (ω r)) := not_lt.mp he
    have hmem : ω ∈ G N := by
      apply le_trans _ hNgood
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_nonneg _))
    apply Or.inr
    refine ⟨hmem,?_⟩
    obtain ⟨j,hj⟩ := hω
    refine ⟨j,?_⟩
    rintro ⟨T,hT,hpath⟩
    exact hj ⟨T,lt_of_le_of_lt hNcal hT,hpath⟩

theorem tsum_measure_ne_top_of_eventually_subset_iUnion
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : J → ℕ → Set Ω) (C : ℕ → Set Ω) (hA : ∀ j, (∑' n, Q (A j n)) ≠ ∞)
    (h : ∀ᶠ n in atTop, C n ⊆ ⋃ j, A j n) : (∑' n, Q (C n)) ≠ ∞ := by
  have hsum : (∑' n, Q (⋃ j, A j n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∑' n, ∑' j, Q (A j n))
    · rw [tsum_comm, tsum_fintype]
      exact ENNReal.sum_ne_top.mpr (fun j _ => hA j)
    · exact tsum_le_tsum (fun n => measure_iUnion_le (fun j => A j n))
  apply tsum_measure_ne_top_of_eventually_subset_union Q (fun n => ⋃ j, A j n) (fun _ => ∅) C hsum (by simp)
  filter_upwards [h] with n hn
  simpa using hn

theorem ae_eventually_notMem_of_doubleExp_probability_bound
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (c : ℝ) (hc : 0 < c) (Evt : ℕ → Set Ω)
    (h : ∀ᶠ n : ℕ in atTop, Q (Evt n) ≤ ENNReal.ofReal
      (((n:ℝ)+1)*Real.exp (-Real.exp (c*(n:ℝ)^(1/3:ℝ))))) :
    ∀ᵐ ω ∂Q, ∀ᶠ n : ℕ in atTop, ω ∉ Evt n := by
  exact ae_eventually_notMem (tsum_measure_ne_top_of_doubleExp_probability_bound Q c hc Evt h)

theorem ae_eventually_notMem_of_floor_probability_bound
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B δ τ : ℝ) (hB : 0 < B) (hτ : 0 < τ) (hc : 0 < B-δ-τ)
    (k : ℕ → ℕ) (q : ℕ → ℝ) (Evt : ℕ → Set Ω)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hq : ∀ᶠ n : ℕ in atTop, Real.exp (-((n:ℝ)^(1/3:ℝ))*δ) ≤ q n)
    (h : ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      Q (Evt n) ≤ ((k n+1:ℕ):ℝ≥0∞)*
        ENNReal.ofReal (Real.exp (-((⌊Real.exp (a*B)⌋₊:ℝ)*q n/4)))) :
    ∀ᵐ ω ∂Q, ∀ᶠ n : ℕ in atTop, ω ∉ Evt n := by
  exact ae_eventually_notMem (tsum_measure_ne_top_of_floor_probability_bound Q B δ τ hB hτ hc k q Evt hk hq h)

theorem ae_eventually_barrier_prefix_family_of_marked_grid
    {E M : Type*} [MeasurableSpace E] [MeasurableSpace M]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (mark : Step ℕ ℝ × ℕ → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ℕ ℝ => mark (ξ,i)))
    (A : ℕ → Finset ℕ) (s k : ℕ → ℕ) (b : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (F : ∀ N, (Fin (s N+1) → ℝ) × (Fin (s N) → M) → ℝ≥0∞)
    (hF : ∀ N, Measurable (F N)) (hunit : ∀ N p, F N p ≤ 1)
    (hsupp : ∀ᶠ N : ℕ in atTop, ∀ p, F N p ≠ 0 →
      (∀ r : Fin (s N+1), p.1 r ≤ g N r) ∧
      (∀ r : Fin (k N+1), p.1 ⟨s N,Nat.lt_succ_self (s N)⟩ + b N ≤ g N (s N+r)))
    (B δ τ : ℝ) (hB : 0 < B) (hτ : 0 < τ) (hc : 0 < B-δ-τ)
    (hk : ∀ᶠ N : ℕ in atTop, k N ≤ N)
    (hq : ∀ᶠ N : ℕ in atTop, Real.exp (-((N:ℝ)^(1/3:ℝ))*δ) ≤
      (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0
        {y | ∀ r, y r ≤ b N})).toReal)
    (hgood : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (Real.exp ((N:ℝ)^(1/3:ℝ)*B)) ≤
        ∑ r ∈ A N, State.markedPathCount 0 mark (s N) (F N)
          (stateTree (fun y e => y+φ e) 0 (ω r))) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ j : Fin (k N+1), ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*(B-δ-τ)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤ g N r := by
  classical
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let Ω := RootIndexed.StepField ℕ ℕ E
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let m := fun N : ℕ => ⌊Real.exp (a N*B)⌋₊
  let q := fun N : ℕ => (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0
    {y | ∀ r, y r ≤ b N})).toReal
  let G : ℕ → Set Ω := fun N => {ω | (m N:ℝ≥0∞) ≤
    ∑ r ∈ A N, State.markedPathCount 0 mark (s N) (F N)
      (stateTree (fun y e => y+φ e) 0 (ω r))}
  let D : ℕ → Set Ω := fun N => {ω | ∃ j : Fin (k N+1),
    ¬ ∃ T : Finset (ℕ × TreeNode ℕ), (m N:ℝ)*q N/4 < T.card ∧
      ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
        ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤ g N r}
  have hm : ∀ N, 0 < m N := by
    intro N
    apply Nat.floor_pos.mpr
    exact Real.one_le_exp (by dsimp [a]; positivity)
  have hfail : ∀ᶠ N : ℕ in atTop, Q (G N ∩ D N) ≤
      ((k N+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-((m N:ℝ)*q N/4))) :=
    by
      filter_upwards [hsupp] with N hN
      exact measure_any_barrier_prefix_failure_of_markedCount
        φ μ mark hmark (A N) (s N) (m N) (k N) (hm N) (b N) (g N) (F N) (hF N) (hunit N) hN
  have hae := ae_eventually_notMem_of_floor_probability_bound Q B δ τ hB hτ hc k q
    (fun N => G N ∩ D N) hk hq hfail
  have hcal := eventually_exp_floor_mul_cubic_survival_ge B δ τ hB hτ q hq
  filter_upwards [hae,hgood] with ω hω hωgood
  filter_upwards [hω,hωgood,hcal] with N hN hNgood hNcal
  have hmem : ω ∈ G N := by
    apply le_trans _ hNgood
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_nonneg _))
  intro j
  have hD : ω ∉ D N := fun h => hN ⟨hmem,h⟩
  by_contra hn
  apply hD
  refine ⟨j,?_⟩
  rintro ⟨T,hT,hpath⟩
  exact hn ⟨T,lt_of_le_of_lt hNcal hT,hpath⟩

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
