/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.StablePartitionUpper
public import BranchProc.Probability.Process.RandomWalk.Path.Window.ContinuousBoundary
public import BranchProc.Topology.ContinuousMap.Corridor.Partition
public import BranchProc.MeasureTheory.Integral.Interval.UniformGrid
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.ContinuousBoundary
public import BranchProc.Analysis.Asymptotics.Scale.Block.Partition.Floor
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

namespace BranchProc

/-!
# Uniform corridor upper costs at variable horizons and varying boundaries

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_variableClosedGridProbability_le_exp_of_stableDomain`:
  for continuous separated limiting f<g, boundaries f_n,g_n admit uniform
  outer enclosures by f−ε,g+ε for every ε>0. Scalar stable attraction,
  a_n→∞, H_n>0 and κ_X(a_n)/H_n→0 give, uniformly in every initial x,
  `P(f_n(j/H_n)≤x+S_j/a_n≤g_n(j/H_n),0≤j≤H_n)≤exp(D H_n/κ_X(a_n))`
  for every D>d C 2^α∫(g−f)^(-α). No H_n/n limit, original increment moment,
  continuity of f_n,g_n, or mark-tail assumption is imposed.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Corollary 2.5 and proof of Lemmas 3.3–3.4, pp.5,9,11.
Finite outer cells, independent range blocks and their Riemann energy sum
are used directly. The actual variable horizon and endpoints are retained,
so a fixed-horizon rate is not silently evaluated along an unrelated scale.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open Combinatorics.Sequence
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators
set_option backward.isDefEq.respectTransparency false

theorem eventually_variableClosedGridProbability_le_exp_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (lowerApprox upperApprox : ℕ → unitInterval → ℝ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, lower t - ε ≤ lowerApprox n t)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, upperApprox n t ≤ upper t + ε)
    {D : ℝ} (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D)
    (scale : ℕ → ℝ) (horizon : ℕ → ℕ) (hscale : Tendsto scale atTop atTop)
    (hH : ∀ᶠ n in atTop, 0 < horizon n)
    (hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / (horizon n : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν (closedGridCorridorEvent (lowerApprox n) (upperApprox n)
        (fun _ => scale n) (horizon n) initial) ≤
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / stableScaleTime α ν (scale n))) := by
  classical
  have hStable := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable
  let κ := fun n => stableScaleTime α ν (scale n)
  let K := d * C * 2 ^ α
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hscale
  have hHtop : Tendsto horizon atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hH, hκ.eventually_ge_atTop (b : ℝ),
      hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hb hr
    have hh : 0 < (horizon n : ℝ) := by exact_mod_cast hn
    have hlt := (div_lt_one hh).1 hr
    exact_mod_cast (hb.trans_lt hlt).le
  have hc : ContinuousAt (fun ε : ℝ => K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (4 * ε))) 0 := by
    have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => 4 * ε) 0 by fun_prop) (by ring : 4 * (0 : ℝ) = 0)
    exact h.const_mul K
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (4 * ε)) < D :=
    hc.tendsto.eventually (gt_mem_nhds (by simpa [K] using hD))
  obtain ⟨ε, hε, hεD⟩ := hnear.exists_gt
  have hwidth (t : unitInterval) : 0 < upper t - lower t + 4 * ε := by linarith [hw t]
  let q : C(unitInterval, ℝ) :=
    ⟨fun t => (upper t - lower t + 4 * ε) ^ (-α),
      ((upper.continuous.sub lower.continuous).add continuous_const).rpow_const
        (fun t => Or.inl (hwidth t).ne')⟩
  have hIq : (∫ t : unitInterval, q t ∂volume) = continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (4 * ε)) := by
    unfold continuousBoundaryRealEnergy continuousBoundaryDensity
    congr 1
    funext t
    change (_ - _ + 4 * ε) ^ (-α) = (_ + 4 * ε - _) ^ (-α)
    congr 1
    ring
  have hAvg := (BranchProc.MeasureTheory.tendsto_uniformGrid_average q).const_mul K
  have hAvgNear : ∀ᶠ m : ℕ in atTop, K *
      ((∑ j ∈ Finset.range m, q (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m))) / m) < D :=
    hAvg.eventually (gt_mem_nhds (by simpa only [hIq] using hεD))
  obtain ⟨m, hmGeom, hmRate⟩ :=
    ((ContinuousMap.eventually_uniformCorridor_outer_sections lower upper hε).and hAvgNear).exists
  obtain ⟨hm, hmOuter⟩ := hmGeom
  let grid := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)
  let l := fun j : Fin m => lower (grid j) - 2 * ε
  let u := fun j : Fin m => upper (grid j) + 2 * ε
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcrit (j : Fin m) : d * (C / (((u j - l j) / 2) ^ α)) = K * q (grid j) := by
    have heq : u j - l j = upper (grid j) - lower (grid j) + 4 * ε := by dsimp [u, l]; ring
    rw [heq, Real.div_rpow (hwidth _).le (by norm_num : (0 : ℝ) ≤ 2) α]
    change d * (C / (_ / _)) = K * (_ ^ (-α))
    rw [Real.rpow_neg (hwidth _).le α]
    dsimp [K]
    field_simp [(Real.rpow_pos_of_pos (hwidth (grid j)) α).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
  let A := (∑ j ∈ Finset.range m, K * q (grid j)) / m
  have hAD : A < D := by simpa only [A, grid, ← Finset.mul_sum, mul_div_assoc] using hmRate
  let η := (D - A) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let rateNat := fun j => K * q (grid j) + η
  let rate := fun j : Fin m => rateNat j
  have hrates : ∀ j : Fin m, d * (C / (((u j - l j) / 2) ^ α)) < rate j := by
    intro j
    rw [hcrit]
    dsimp [rate, rateNat]
    linarith
  have hRateSum : (∑ j : Fin m, rate j) / m = A + η := by
    dsimp [rate, rateNat, A]
    have heq := Fin.sum_univ_eq_sum_range (fun j : ℕ => K * q (grid j) + η) m
    rw [heq, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  let length := fun n => Asymptotics.FloorPartition.length m (horizon n)
  have hcellRatio (j : Fin m) : Tendsto (fun n => (length n j : ℝ) / horizon n)
      atTop (𝓝 (1 / (m : ℝ))) :=
    (Asymptotics.FloorPartition.tendsto_length_div_nat hm j).comp hHtop
  have hpositive (j : Fin m) : ∀ᶠ n in atTop, 0 < length n j := by
    filter_upwards [(hcellRatio j).eventually (Ioi_mem_nhds (one_div_pos.mpr hmR))] with n hn
    by_contra h
    have hz : length n j = 0 := Nat.eq_zero_of_not_pos h
    change 0 < (length n j : ℝ) / (horizon n : ℝ) at hn
    rw [hz] at hn
    norm_num at hn
  have hsmallCell (j : Fin m) : Tendsto (fun n => κ n / (length n j : ℝ)) atTop (𝓝 0) := by
    have h := hsmall.div (hcellRatio j) (one_div_ne_zero hmR.ne')
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [hH, hpositive j] with n hn hlen
    have hnR : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hlR : (length n j : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    change (κ n / (horizon n : ℝ)) / ((length n j : ℝ) / horizon n) = κ n / (length n j : ℝ)
    field_simp
  have hCoef : Tendsto (fun n => ∑ j : Fin m, rate j * (length n j : ℝ) / horizon n)
      atTop (𝓝 (A + η)) := by
    have h := tendsto_finsetSum Finset.univ (fun j _ => (hcellRatio j).const_mul (rate j))
    simpa only [mul_div_assoc, mul_one_div, ← Finset.sum_div, hRateSum] using h
  have hCoefNear := hCoef.eventually (gt_mem_nhds (show A + η < D by dsimp [η]; linarith))
  have hraw := Partition.eventually_closedCellsProbability_le_exp_of_stableDomain ν hDOA
    hEscape hd hclock m l u rate (fun j => by dsimp [l, u]; linarith [hw (grid j)]) hrates
    scale length hscale hpositive hsmallCell
  filter_upwards [hraw, hCoefNear, hlower ε hε, hupper ε hε, hH,
    hHtop.eventually_ge_atTop m, hκ.eventually_gt_atTop 0,
    hscale.eventually_gt_atTop 0] with n hn hc hl hu hHN hHm hk hs
  intro initial
  have htotal : blockStart (length n) m = horizon n := by
    rw [Asymptotics.FloorPartition.blockStart_eq_cut, Asymptotics.FloorPartition.cut_last hm]
  have hcomparison : closedGridCorridorEvent (lowerApprox n) (upperApprox n)
      (fun _ => scale n) (horizon n) initial ⊆
      {increment : ℕ → ℝ | ∀ j : Fin m, ∀ i ≤ length n j,
        l j * scale n ≤ initial * scale n +
          AdditivePath.displacement (blockStart (length n) j + i) increment ∧
        initial * scale n + AdditivePath.displacement (blockStart (length n) j + i) increment ≤
          u j * scale n} := by
    intro increment h j i hi
    let t := Set.projIcc 0 1 zero_le_one (((blockStart (length n) j + i : ℕ) : ℝ) / horizon n)
    have hEnd : blockStart (length n) j + length n j ≤ horizon n := by
      rw [← blockStart_succ]
      exact (blockStart_mono (length n) (Nat.succ_le_of_lt j.isLt)).trans_eq htotal
    have hdist : dist t (grid j) ≤ 2 / (m : ℝ) := by
      by_cases hi0 : i = 0
      · subst i
        have hcut := Asymptotics.FloorPartition.dist_grid_le_of_cut m hHN j
        have hfrac : 1 / (horizon n : ℝ) ≤ 2 / (m : ℝ) := by
          apply (div_le_div_iff₀ (by exact_mod_cast hHN : (0 : ℝ) < horizon n) hmR).2
          have hh : (m : ℝ) ≤ horizon n := by exact_mod_cast hHm
          nlinarith
        apply le_trans ?_ hfrac
        simpa only [t, grid, length, Nat.add_zero,
          Asymptotics.FloorPartition.blockStart_eq_cut] using hcut
      · have hd := Asymptotics.FloorPartition.dist_grid_le_of_mem_cell hm hHN j (i - 1) (by
          change i - 1 < length n j
          omega)
        have heq : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
        have hd' : dist t (grid j) ≤ 1 / (m : ℝ) := by simpa only [heq] using hd
        exact hd'.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hmR.le)
    have hg := hmOuter j t hdist
    have hb := h (⟨blockStart (length n) j + i, by omega⟩ : Fin (horizon n + 1))
    change lowerApprox n t ≤ initial + (scale n)⁻¹ * _ ∧
      initial + (scale n)⁻¹ * _ ≤ upperApprox n t at hb
    have hlow : l j ≤ initial + (scale n)⁻¹ *
        AdditivePath.displacement (blockStart (length n) j + i) increment := by
      dsimp [l]
      linarith [hg.1, hl t, hb.1]
    have hupp : initial + (scale n)⁻¹ *
        AdditivePath.displacement (blockStart (length n) j + i) increment ≤ u j := by
      dsimp [u]
      linarith [hg.2, hu t, hb.2]
    have heq : (initial + (scale n)⁻¹ *
        AdditivePath.displacement (blockStart (length n) j + i) increment) * scale n =
        initial * scale n + AdditivePath.displacement (blockStart (length n) j + i) increment := by
      field_simp
    have hlow' := mul_le_mul_of_nonneg_right hlow hs.le
    have hupp' := mul_le_mul_of_nonneg_right hupp hs.le
    rw [heq] at hlow' hupp'
    exact ⟨hlow', hupp'⟩
  have hnR : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hHN.ne'
  have hexp : (∑ j : Fin m, rate j * (length n j : ℝ) / κ n) ≤
      D * (horizon n : ℝ) / κ n := by
    have h := mul_le_mul_of_nonneg_right hc.le (div_nonneg (Nat.cast_nonneg (horizon n)) hk.le)
    have heq : (∑ j : Fin m, rate j * (length n j : ℝ) / horizon n) *
        ((horizon n : ℝ) / κ n) = ∑ j : Fin m, rate j * (length n j : ℝ) / κ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      field_simp
    rw [heq] at h
    simpa only [mul_div_assoc] using h
  exact (measure_mono hcomparison).trans ((hn (initial * scale n)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)))

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
end
