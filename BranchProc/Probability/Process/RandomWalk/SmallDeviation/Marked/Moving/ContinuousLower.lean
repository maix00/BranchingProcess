/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.StableLower
public import BranchProc.Topology.ContinuousMap.Corridor.Partition
public import BranchProc.MeasureTheory.Integral.Interval.UniformGrid
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.ContinuousBoundary
public import BranchProc.Analysis.Asymptotics.Scale.Block.Partition.Floor
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

namespace BranchProc

/-!
# The continuous marked-corridor lower rate

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_continuousCorridorLowerRate_of_stableDomain`:
  scalar stable attraction and the vanishing joint-mark tail imply,
  uniformly over a compact initial interval inside the initial section,
  the eventual lower bound exp(D n/κ(a_n)) for every
  D<d C 2^α ∫(g−f)^(-α). The actual closed grid includes time zero and
  the nth observation. Only a_n→∞ and κ(a_n)/n→0 are required for the
  spatial scale. All 0<α≤2 and dependence inside each joint mark are retained.

This follows B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, p.7: contained horizontal cells, midpoint
endpoint cores, floor cuts, a finite Markov product, then uniform left-sum
and vanishing-margin limits. The common global cutoff is never changed
inside a cell. No increment moment or extra continuity modulus is assumed.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter _root_.BranchProc.MeasureTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open Combinatorics.Sequence
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Uniform continuous-corridor lower rate with the original joint law and
all n marks under one common threshold. -/
theorem exists_continuousCorridorLowerRate_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)) (left right D : ℝ),
          (∀ t, lower t < upper t) → lower ⊥ < left → left ≤ right → right < upper ⊥ →
          D < d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper →
          ∀ (scale threshold : ℕ → ℝ), Tendsto scale atTop atTop →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ))
            atTop (𝓝 0) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc left right,
            ENNReal.ofReal (Real.exp (D * (n : ℝ) /
              stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n x) := by
  classical
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hpartition⟩ :=
    exists_partitionLowerBound_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper left right D hw hl hlr hu hD scale threshold hscale hsmall htail
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let K := d * C * 2 ^ α
  obtain ⟨ε₀, hε₀, hwidth₀, hcores⟩ :=
    ContinuousMap.exists_uniformCorridor_partition_margin lower upper hw hl hlr hu
  have hecont : ContinuousAt (fun ε : ℝ => K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (-2 * ε))) 0 := by
    have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => -2 * ε) 0 by fun_prop) (by ring : -2 * (0 : ℝ) = 0)
    exact h.const_mul K
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0,
      ε < ε₀ ∧ D < K * continuousBoundaryRealEnergy α lower
        (upper + ContinuousMap.const unitInterval (-2 * ε)) := by
    filter_upwards [gt_mem_nhds hε₀,
      hecont.tendsto.eventually (Ioi_mem_nhds (by simpa [K] using hD))] with ε hε hrate
    exact ⟨hε, hrate⟩
  obtain ⟨ε, hε, hεsmall, hDε⟩ := hnear.exists_gt
  have hwidth (t : unitInterval) : 0 < upper t - lower t - 2 * ε := by
    have h := hwidth₀ t
    linarith
  let q : C(unitInterval, ℝ) :=
    ⟨fun t => (upper t - lower t - 2 * ε) ^ (-α),
      ((upper.continuous.sub lower.continuous).sub continuous_const).rpow_const
        (fun t => Or.inl (hwidth t).ne')⟩
  have hIq : (∫ t : unitInterval, q t ∂volume) = continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (-2 * ε)) := by
    unfold continuousBoundaryRealEnergy continuousBoundaryDensity
    congr 1
    funext t
    change (_ - _ - 2 * ε) ^ (-α) = (_ + -2 * ε - _) ^ (-α)
    congr 1
    ring
  have hAvg := (BranchProc.MeasureTheory.tendsto_uniformGrid_average q).const_mul K
  have hAvgNear : ∀ᶠ m : ℕ in atTop, D < K *
      ((∑ j ∈ Finset.range m, q (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m))) / m) := by
    exact hAvg.eventually (Ioi_mem_nhds (by simpa only [hIq] using hDε))
  obtain ⟨m, hmGeom, hmRate⟩ := ((hcores ε hε hεsmall).and hAvgNear).exists
  obtain ⟨hm, hmCore, hmCores, hmContain⟩ := hmGeom
  let grid := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)
  let center := fun j : ℕ => if j = 0 then (left + right) / 2
    else (lower (grid j) + upper (grid j)) / 2
  let radius := fun j : ℕ => if j = 0 then (right - left) / 2 else ε
  let l := fun j => lower (grid j) + ε
  let u := fun j => upper (grid j) - ε
  have hfirst : center 0 - radius 0 = left ∧ center 0 + radius 0 = right := hmCore
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcrit (j : ℕ) : d * (C / (((u j - l j) / 2) ^ α)) = K * q (grid j) := by
    have heq : u j - l j = upper (grid j) - lower (grid j) - 2 * ε := by dsimp [u, l]; ring
    rw [heq, Real.div_rpow (hwidth _).le (by norm_num : (0 : ℝ) ≤ 2) α]
    change d * (C / (_ / _)) = K * (_ ^ (-α))
    rw [Real.rpow_neg (hwidth _).le α]
    dsimp [K]
    field_simp [(Real.rpow_pos_of_pos (hwidth (grid j)) α).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
  let A := (∑ j ∈ Finset.range m, K * q (grid j)) / m
  have hDA : D < A := by
    simpa only [A, grid, ← Finset.mul_sum, mul_div_assoc] using hmRate
  let η := (A - D) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let rate := fun j => K * q (grid j) - η
  have hrates : ∀ j < m, rate j < d * (C / (((u j - l j) / 2) ^ α)) := by
    intro j hj
    rw [hcrit]
    dsimp [rate]
    linarith
  have hRateSum : (∑ j ∈ Finset.range m, rate j) / m = A - η := by
    dsimp [rate, A]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hCoef : Tendsto (fun n => ∑ j ∈ Finset.range m,
      rate j * (Asymptotics.FloorPartition.length m n j : ℝ) / n)
      atTop (𝓝 (A - η)) := by
    have h := tendsto_finsetSum (Finset.range m) (fun j _ =>
      (Asymptotics.FloorPartition.tendsto_length_div_nat hm j).const_mul (rate j))
    simpa only [mul_div_assoc, mul_one_div, ← Finset.sum_div, hRateSum] using h
  have hCoefNear : ∀ᶠ n : ℕ in atTop, D < ∑ j ∈ Finset.range m,
      rate j * (Asymptotics.FloorPartition.length m n j : ℝ) / n :=
    hCoef.eventually (Ioi_mem_nhds (by dsimp [η]; linarith))
  let length := fun n => Asymptotics.FloorPartition.length m n
  let allowed := fun (n k : ℕ) => Set.Icc
    (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) * scale n)
    (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) * scale n)
  have hpositive : ∀ j < m, ∀ᶠ n : ℕ in atTop, 0 < length n j := by
    intro j hj
    filter_upwards [(Asymptotics.FloorPartition.tendsto_length_div_nat hm j).eventually
      (Ioi_mem_nhds (one_div_pos.mpr hmR))] with n hn
    by_contra h
    have hz : length n j = 0 := Nat.eq_zero_of_not_pos h
    change 0 < (length n j : ℝ) / (n : ℝ) at hn
    rw [hz] at hn
    norm_num at hn
  have hsmallCell : ∀ j < m, Tendsto (fun n => κ n / (length n j : ℝ)) atTop (𝓝 0) := by
    intro j hj
    have h : Tendsto (fun n => (κ n / (n : ℝ)) / ((length n j : ℝ) / n))
        atTop (𝓝 0) := by
      convert hsmall.div (Asymptotics.FloorPartition.tendsto_length_div_nat hm j)
        (one_div_ne_zero hmR.ne') using 1; simp only [zero_div]
    apply (show Tendsto (fun n => (κ n / (n : ℝ)) /
      ((length n j : ℝ) / n)) atTop (𝓝 0) from h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpositive j hj] with n hn hlen
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hlenR : (length n j : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    field_simp
  have hcell : ∀ᶠ n : ℕ in atTop, ∀ j < m, ∀ i < length n j,
      Set.Icc (l j * scale n) (u j * scale n) ⊆
        allowed n (blockStart (length n) j + (i + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hscale.eventually_gt_atTop 0] with n hn hs
    intro j hj i hi z hz
    have hd := Asymptotics.FloorPartition.dist_grid_le_of_mem_cell hm hn j i hi
    have hd' : dist (Set.projIcc 0 1 zero_le_one
        (((blockStart (length n) j + (i + 1) : ℕ) : ℝ) / n)) (grid j) ≤ 2 / (m : ℝ) :=
      hd.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hmR.le)
    have hcontain := hmContain j hj _ hd'
      ⟨(le_div_iff₀ hs).2 hz.1, (div_le_iff₀ hs).2 hz.2⟩
    exact ⟨(le_div_iff₀ hs).1 hcontain.1, (div_le_iff₀ hs).1 hcontain.2⟩
  have hraw := hpartition m l u center radius rate hmCores hrates scale threshold
    length allowed (fun _ _ => measurableSet_Icc) hscale hpositive hsmallCell htail hcell
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hscale
  filter_upwards [hraw, hCoefNear, hscale.eventually_gt_atTop 0,
    hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hc hs hk hnpos
  intro x hx
  have hstart : x * scale n ∈ Set.Icc ((center 0 - radius 0) * scale n)
      ((center 0 + radius 0) * scale n) := by
    rw [hfirst.1, hfirst.2]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 hs.le, mul_le_mul_of_nonneg_right hx.2 hs.le⟩
  have hbound := hn (x * scale n) hstart
  have htotal : blockStart (length n) m = n := by
    rw [Asymptotics.FloorPartition.blockStart_eq_cut, Asymptotics.FloorPartition.cut_last hm]
  rw [htotal] at hbound
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hexp : D * (n : ℝ) / κ n ≤ ∑ j ∈ Finset.range m,
      rate j * (length n j : ℝ) / κ n := by
    have h := mul_le_mul_of_nonneg_right hc.le (div_nonneg (Nat.cast_nonneg n) hk.le)
    have heq : (∑ j ∈ Finset.range m, rate j * (length n j : ℝ) / n) *
        ((n : ℝ) / κ n) = ∑ j ∈ Finset.range m, rate j * (length n j : ℝ) / κ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      field_simp
    change D * ((n : ℝ) / κ n) ≤
      (∑ j ∈ Finset.range m, rate j * (length n j : ℝ) / n) * ((n : ℝ) / κ n) at h
    rw [heq] at h
    simpa only [mul_div_assoc] using h
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)).trans
    (hbound.trans (measure_mono
      (movingCorridorEndpointEvent_subset_continuousCorridorEvent lower upper scale threshold n
        x _ hs ⟨(hl.trans_le hx.1).le, (hx.2.trans_lt hu).le⟩)))

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
