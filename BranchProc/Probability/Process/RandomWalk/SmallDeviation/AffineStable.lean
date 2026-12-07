/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Prefix
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length

/-!
# Uniform stable upper bounds for all affine-corridor suffixes

## Public declarations

* `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.AffineStable.eventually_uniform_suffix_upper`:
  original scalar stable attraction and the critical raw clock give one common
  eventual threshold for every duration H≤n and starting position. The upper
  exponential cost retains the scale a_n and the full terminal generation.
  There are no marks, offspring-law assumptions or moment premises.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11. A finite mesh uses the native original-time prefix
upper bound; short suffixes are controlled by probability ≤ 1.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.AffineStable
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem fixed_mesh_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 d))
    (θ width : ℝ) (hw : 0 < width)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n*stableScaleTime α ν (scale n)/n) atTop (𝓝 1))
    (m : ℕ) (hm : 0 < m) (η : ℝ) (hη : 0 < η) :
    let c := (-d*C*2^α)*width^(-α)
    let f : C(unitInterval,ℝ) := ⟨fun t => θ*t-width, by fun_prop⟩
    let g : C(unitInterval,ℝ) := ⟨fun t => θ*t, by fun_prop⟩
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin (m+1), ∀ initial : ℝ,
      iidSequenceLaw ν {increment | ∀ i : Fin (Asymptotics.FloorPartition.cut m n j+1),
        f (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n)) ≤
          initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤
          g (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n))} ≤
        ENNReal.ofReal (Real.exp ((-c*((j : ℝ)/m)+η/2)*scale n)) := by
  intro c f g
  let κ := fun n => stableScaleTime α ν (scale n)
  have hsmall : Tendsto (fun n => κ n/(n : ℝ)) atTop (𝓝 0) := by
    have h := hbalance.div_atTop hscale
    apply h.congr'
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    change (scale n*κ n/(n : ℝ))/scale n=κ n/(n : ℝ)
    field_simp
  have hκpos : ∀ᶠ n in atTop, 0 < κ n := by
    filter_upwards [hbalance.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hscale.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb ha hn
    have hprod : 0 < scale n*κ n :=
      (div_pos_iff_of_pos_right (show (0 : ℝ) < n by exact_mod_cast hn)).mp hb
    exact (mul_pos_iff_of_pos_left ha).mp hprod
  have hall (j : Fin (m+1)) : ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment | ∀ i : Fin (Asymptotics.FloorPartition.cut m n j+1),
        f (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n)) ≤
          initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤
          g (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n))} ≤
        ENNReal.ofReal (Real.exp ((-c*((j : ℝ)/m)+η/2)*scale n)) := by
    by_cases hj : j.val=0
    · filter_upwards [hscale.eventually_gt_atTop 0] with n hn
      intro initial
      apply (prob_le_one).trans
      have h := ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity : 0 ≤ η/2) hn.le))
      simpa only [hj,Nat.cast_zero,zero_div,mul_zero,neg_zero,zero_add,
        ENNReal.ofReal_one] using h
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      let τ := (j : ℝ)/m
      have hτ : 0 < τ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) hmR
      have hτle : τ ≤ 1 := (div_le_one hmR).2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      let horizon := fun n => Asymptotics.FloorPartition.cut m n j
      have hr : Tendsto (fun n => (horizon n : ℝ)/n) atTop (𝓝 τ) :=
        Asymptotics.tendsto_floorTime_div_nat hτ.le
      let D := -c+η/4
      have he : continuousBoundaryRealEnergy α
          (⟨fun t => f (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩)
          (⟨fun t => g (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩) = width^(-α) := by
        unfold continuousBoundaryRealEnergy
        have hconst : (fun t : unitInterval => continuousBoundaryDensity α
            (⟨fun t => f (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩)
            (⟨fun t => g (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩) t) =
            fun _ => width^(-α) := by
          funext t
          unfold continuousBoundaryDensity
          change (θ*_-(θ*_-width))^(-α)=_
          congr 1
          ring
        rw [hconst]
        simp
      have hD : d*C*2^α*continuousBoundaryRealEnergy α
          (⟨fun t => f (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩)
          (⟨fun t => g (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩) < D := by
        rw [he]
        dsimp [D,c]
        nlinarith
      have hprob := BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_prefixProbability_le_exp_of_stableDomain
        ν hDOA hEscape hd hclock f g horizon hτ hr
        (by intro t; change θ*_-width<θ*_; linarith)
        scale hscale hsmall hD
      let coefficient := fun n => D*(((horizon n : ℝ)/n)/(scale n*κ n/n))
      have hcoeff : Tendsto coefficient atTop (𝓝 (D*τ)) := by
        have h := (hr.div hbalance (by norm_num : (1 : ℝ) ≠ 0)).const_mul D
        have h' := h.congr' (Eventually.of_forall fun n => by
          change D*(((horizon n : ℝ)/n)/(scale n*κ n/n))=coefficient n
          rfl)
        simpa only [div_one] using h'
      have hlimit : D*τ < -c*τ+η/2 := by
        dsimp [D]
        nlinarith
      filter_upwards [hprob,hcoeff.eventually (gt_mem_nhds hlimit),
        hscale.eventually_gt_atTop 0,hκpos,eventually_gt_atTop (0 : ℕ)]
        with n hp hc ha hk hn
      intro initial
      apply (hp initial).trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have heq : coefficient n*scale n=D*(horizon n : ℝ)/κ n := by
        dsimp [coefficient]
        field_simp [ha.ne',hk.ne',show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_right hc.le ha.le
  simpa only [Finset.mem_univ,forall_const] using Finset.univ.eventually_all.2
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (m+1)))) => hall j)

/-- Mallein v2 Lemma 3.4, p.11: one fixed finite time mesh gives the
unmarked tube upper envelope simultaneously for every remaining duration
H≤n and every starting position, at the original critical clock. -/
theorem eventually_uniform_suffix_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 d))
    (θ width : ℝ) (hw : 0 < width)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n*stableScaleTime α ν (scale n)/n) atTop (𝓝 1))
    (η : ℝ) (hη : 0 < η) :
    let c := (-d*C*2^α)*width^(-α)
    ∀ᶠ n : ℕ in atTop, ∀ H ≤ n, ∀ initial : ℝ,
      iidSequenceLaw ν {increment | ∀ j : Fin (H+1),
        θ*((j : ℝ)/n)-width ≤ initial+(scale n)⁻¹*AdditivePath.displacement j increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement j increment ≤ θ*((j : ℝ)/n)} ≤
        ENNReal.ofReal (Real.exp ((η-c*((H : ℝ)/n))*scale n)) := by
  intro c
  have hc : 0 < c := by
    dsimp [c]
    have h := mul_pos (mul_pos (mul_pos hd (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α))
      (Real.rpow_pos_of_pos hw (-α))
    simpa only [neg_mul,mul_neg] using h
  obtain ⟨m, hmLarge⟩ := exists_nat_gt (max 1 (2*c/η))
  have hmR : (0 : ℝ) < m := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hmLarge)
  have hm : 0 < m := by exact_mod_cast hmR
  have hmErr : c/(m : ℝ) < η/2 := by
    have hh := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hmLarge)
    apply (div_lt_iff₀ hmR).2
    nlinarith
  have hmesh := fixed_mesh_upper ν hDOA hEscape hd hclock θ width hw scale hscale hbalance m hm η hη
  filter_upwards [hmesh,hscale.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with n hn ha hnpos
  intro H hH initial
  have hnR : (0 : ℝ)<n := by exact_mod_cast hnpos
  have hcut (j : Fin (m+1)) (hj : Asymptotics.FloorPartition.cut m n j ≤ H) :
      iidSequenceLaw ν {increment | ∀ i : Fin (H+1),
        θ*((i : ℝ)/n)-width ≤ initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤ θ*((i : ℝ)/n)} ≤
      ENNReal.ofReal (Real.exp ((-c*((j : ℝ)/m)+η/2)*scale n)) := by
    apply (measure_mono ?_).trans (hn j initial)
    intro increment hi i
    have hip : 0 ≤ (i : ℝ)/n ∧ (i : ℝ)/n ≤ 1 :=
      ⟨by positivity, (div_le_one hnR).2 (by exact_mod_cast (show i.val ≤ n by omega))⟩
    change θ*(Set.projIcc 0 1 zero_le_one ((i : ℝ)/n) : ℝ)-width ≤
      initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
      initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤
        θ*(Set.projIcc 0 1 zero_le_one ((i : ℝ)/n) : ℝ)
    rw [Set.projIcc_of_mem zero_le_one hip]
    exact hi ⟨i.val,by omega⟩
  by_cases hfull : H=n
  · subst H
    have h := hcut (Fin.last m) (by simp [Asymptotics.FloorPartition.cut_last hm])
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmne := hmR.ne'
    simp only [Fin.val_last,div_self hmne,div_self hnR.ne',mul_one]
    nlinarith
  · obtain ⟨j,hj,_,hgap⟩ := Asymptotics.FloorPartition.exists_prefix_cut hm hnpos
      (lt_of_le_of_ne hH hfull)
    have h := hcut j.castSucc hj
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hgap' : (H : ℝ)/n-(j : ℝ)/m ≤ 1/(m : ℝ) := by
      push_cast at hgap
      rw [add_div] at hgap
      linarith
    have hh := mul_le_mul_of_nonneg_left hgap' hc.le
    have hh' : c*((H : ℝ)/n)-c*((j : ℝ)/m) ≤ c/(m : ℝ) := by
      simpa only [mul_sub,mul_one_div] using hh
    have hsum := hh'.trans hmErr.le
    apply mul_le_mul_of_nonneg_right _ ha.le
    simp only [Fin.val_castSucc]
    linarith only [hsum]

end BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.AffineStable
