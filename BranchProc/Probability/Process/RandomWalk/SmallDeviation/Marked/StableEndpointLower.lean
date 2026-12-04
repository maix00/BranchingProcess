/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Analysis.Asymptotics.Scale.Block.Count
import BranchProc.Analysis.Asymptotics.Scale.Block.Partition
import BranchProc.Probability.Kernel.Survival.Return.VariableBlocks
import Mathlib.Topology.Order.LeftRight

namespace BranchProc

/-!
# Stable marked endpoint lower bounds at the true terminal generation

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_endpointLowerRate_of_stableDomain`:
  for a compact initial interval strictly inside a horizontal corridor and
  any interior terminal window, every exponent below the stable corridor
  rate is eventually a uniform lower bound at the actual horizon Hₙ.

This is the horizontal general-window lower-bound part of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, (2.7)–(2.8). The original joint increment/mark law
and the common global cutoff are unchanged. Entrance and terminal blocks
have the reference length; the remaining horizon is partitioned exactly
into two adjacent integer block lengths. This reuses the finite-window
transitions and does not discard the final remainder. The horizon Hₙ need not be comparable to the sequence index n; only
eventual positivity and κν(aₙ)/Hₙ→0 are required. The mark cutoff remains
thresholdₙ, including on the final residual block. The raw clock factor
is retained. Every stable index is covered, including Gaussian domains of
infinite increment variance; moving marked boundaries are not asserted here.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.BranchProc.Combinatorics.Sequence
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- Uniform initial-window and terminal-window lower rate, with an arbitrary positive
terminal horizon and the same mark cutoff on every block. -/
theorem exists_endpointLowerRate_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ lower upper left right target radius D : ℝ,
            lower < left → left ≤ right → right < upper →
            lower < target → target < upper → 0 < radius →
            D < d * (C / (((upper - lower) / 2) ^ α)) →
            ∀ (scale threshold : ℕ → ℝ) (horizon : ℕ → ℕ),
            Tendsto scale atTop atTop → (∀ᶠ n in atTop, 0 < horizon n) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
              (horizon n : ℝ)) atTop (𝓝 0) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
            ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (left * scale n) (right * scale n),
              ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) /
                stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
                iidSequenceLaw ν
                  (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
                    (threshold n) (horizon n) x
                    (Set.Icc ((target - radius) * scale n) ((target + radius) * scale n))) := by
  classical
  obtain ⟨d, hd, htime⟩ :=
    hDOA.exists_pos_tendsto_stableScaleTime_div_of_zeroCenter hStable
  obtain ⟨P, hP, C, hEscape, htransition⟩ :=
    exists_transitionBlockLowerBound_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, htime, P, hP, C, hEscape, ?_⟩
  intro lower upper left right target radius D hl hlr hu htl htu hradius hD
    scale threshold horizon hscale hH hsmall htail
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
      (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation
      hStable.alpha_pos hStable.alpha_le_two hslow).comp hscale
  have hscalePos := hscale.eventually_gt_atTop 0
  have hκpos := hκ.eventually_gt_atTop 0
  have hlocal : ∀ s : Set.Icc left right, ∃ e : ℝ, 0 < e ∧
      ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (((s : ℝ) - 3 * e) * scale n)
          (((s : ℝ) + 3 * e) * scale n),
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / κ n)) ≤
          iidSequenceLaw ν (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
            (threshold n) (horizon n) x
            (Set.Icc ((target - radius) * scale n) ((target + radius) * scale n))) := by
    intro s
    have hls : lower < (s : ℝ) := hl.trans_le s.property.1
    have hsu : (s : ℝ) < upper := s.property.2.trans_lt hu
    have hwidth : 0 < (upper - lower) / 2 := by linarith
    have hc₀ : ContinuousAt
        (fun e : ℝ => d * (C / (((upper - lower - 8 * e) / 2) ^ α))) 0 := by
      have hw : (upper - lower - 8 * (0 : ℝ)) / 2 ≠ 0 := by simpa using hwidth.ne'
      have hp : ((upper - lower - 8 * (0 : ℝ)) / 2) ^ α ≠ 0 := by
        simpa using (Real.rpow_pos_of_pos hwidth α).ne'
      fun_prop (disch := first | assumption | exact Or.inr hStable.alpha_pos.le)
    have hnear : ∀ᶠ e : ℝ in 𝓝 0,
        lower - (s : ℝ) + 8 * e < 0 ∧ 0 < upper - (s : ℝ) - 8 * e ∧
        lower - target + 8 * e < 0 ∧ 0 < upper - target - 8 * e ∧
        3 * e < radius ∧ D < d * (C / (((upper - lower - 8 * e) / 2) ^ α)) := by
      filter_upwards [hc₀.tendsto.eventually (Ioi_mem_nhds (by simpa using hD)),
        ((show ContinuousAt (fun e : ℝ => lower - (s : ℝ) + 8 * e) 0 by fun_prop).tendsto).eventually
          (gt_mem_nhds (by linarith : lower - (s : ℝ) + 8 * 0 < 0)),
        ((show ContinuousAt (fun e : ℝ => upper - (s : ℝ) - 8 * e) 0 by fun_prop).tendsto).eventually
          (Ioi_mem_nhds (by linarith : 0 < upper - (s : ℝ) - 8 * 0)),
        ((show ContinuousAt (fun e : ℝ => lower - target + 8 * e) 0 by fun_prop).tendsto).eventually
          (gt_mem_nhds (by linarith : lower - target + 8 * 0 < 0)),
        ((show ContinuousAt (fun e : ℝ => upper - target - 8 * e) 0 by fun_prop).tendsto).eventually
          (Ioi_mem_nhds (by linarith : 0 < upper - target - 8 * 0)),
        ((show ContinuousAt (fun e : ℝ => 3 * e) 0 by fun_prop).tendsto).eventually
          (gt_mem_nhds (by simpa using hradius))] with e hD he₁ he₂ he₃ he₄ he₅
      exact ⟨he₁, he₂, he₃, he₄, he₅, hD⟩
    obtain ⟨e, he, hlsE, hsuE, hltE, htuE, heRadius, hDE⟩ := hnear.exists_gt
    refine ⟨e, he, ?_⟩
    have hwindows (t : ℝ) (hlt : lower - t + 8 * e < 0)
        (htu : 0 < upper - t - 8 * e) : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
        lower - (s : ℝ) + 4 * e < t - (s : ℝ) + ((i : ℝ) - 1) * e ∧
          t - (s : ℝ) + ((i : ℝ) + 1) * e < upper - (s : ℝ) - 4 * e := by
      intro i hi
      have hi' : (-3 : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) ≤ 3 := by
        exact_mod_cast Finset.mem_Icc.mp hi
      constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ (i : ℝ) + 3) he.le,
        mul_nonneg (by linarith : 0 ≤ 3 - (i : ℝ)) he.le]
    let c₀ := C / (((upper - lower - 8 * e) / 2) ^ α)
    obtain ⟨v, hDv, hv⟩ := exists_between hDE
    let δ := (d * c₀ - v) / d
    have hδ : 0 < δ := div_pos (sub_pos.mpr hv) hd
    have hvEq : d * (c₀ - δ) = v := by dsimp [δ]; field_simp; ring
    obtain ⟨r₀, hr₀, hreturn⟩ := htransition lower upper s s e he
      (by linarith) (by linarith) (hwindows s hlsE hsuE) δ hδ
    obtain ⟨r₁, hr₁, hend⟩ := htransition lower upper s target e he
      (by linarith) (by linarith) (hwindows target hltE htuE) δ hδ
    let A := max (max (r₀ ^ α / d) (r₁ ^ α / d))
      (max 1 (Real.log 2 / (v - D))) + 1
    have hA : 0 < A := by
      have h₁ := le_max_right (max (r₀ ^ α / d) (r₁ ^ α / d))
        (max 1 (Real.log 2 / (v - D)))
      have h₂ := le_max_left 1 (Real.log 2 / (v - D))
      dsimp [A]
      linarith
    let r := (d * A) ^ (1 / α)
    have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hd hA) _
    have hrpow : r ^ α = d * A := by
      dsimp [r]
      rw [← Real.rpow_mul (mul_pos hd hA).le, one_div_mul_cancel hStable.alpha_pos.ne', Real.rpow_one]
    have hrlarge (R : ℝ) (hR : 0 < R) (hR' : R ^ α / d < A) : R < r := by
      apply (Real.rpow_lt_rpow_iff hR.le hr.le hStable.alpha_pos).mp
      rw [hrpow]
      simpa only [mul_comm] using (div_lt_iff₀ hd).1 hR'
    have hr₀' : r₀ < r := hrlarge r₀ hr₀ (by
      dsimp [A]; linarith [le_max_left (r₀ ^ α / d) (r₁ ^ α / d),
        le_max_left (max (r₀ ^ α / d) (r₁ ^ α / d)) (max 1 (Real.log 2 / (v - D)))])
    have hr₁' : r₁ < r := hrlarge r₁ hr₁ (by
      dsimp [A]; linarith [le_max_right (r₀ ^ α / d) (r₁ ^ α / d),
        le_max_left (max (r₀ ^ α / d) (r₁ ^ α / d)) (max 1 (Real.log 2 / (v - D)))])
    let q := v * A - Real.log 2
    have hcost : D < q / A := by
      have hlarge : Real.log 2 / (v - D) < A := by
        dsimp [A]; linarith [le_max_right 1 (Real.log 2 / (v - D)),
          le_max_right (max (r₀ ^ α / d) (r₁ ^ α / d)) (max 1 (Real.log 2 / (v - D)))]
      have h := (div_lt_iff₀ (sub_pos.mpr hDv)).1 hlarge
      apply (lt_div_iff₀ hA).2
      dsimp [q]; nlinarith
    have hbase : Real.exp q = Real.exp ((c₀ - δ) * r ^ α) / 2 := by
      dsimp [q]
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), hrpow]
      congr 2
      rw [show (c₀ - δ) * (d * A) = (d * (c₀ - δ)) * A by ring, hvEq]
    let block := fun n => ⌊A * κ n⌋₊
    have hblock : Tendsto block atTop atTop :=
      tendsto_nat_floor_atTop.comp (hκ.const_mul_atTop hA)
    have hbpos := hblock.eventually_gt_atTop 0
    have hbκ : Tendsto (fun n => (block n : ℝ) / κ n) atTop (𝓝 A) := by
      have h := (Asymptotics.tendsto_floorBlockLength_div_argument
        (hκ.const_mul_atTop hA)).mul_const A
      simp only [one_mul] at h
      apply h.congr'
      filter_upwards [hκpos] with n hn
      change ((block n : ℝ) / (A * κ n)) * A = _
      field_simp [hn.ne', hA.ne']
    have hbdensity : Tendsto (fun n => (block n : ℝ) / (horizon n : ℝ)) atTop (𝓝 0) := by
      have h := hbκ.mul hsmall
      simp only [mul_zero] at h
      apply h.congr'
      filter_upwards [hκpos] with n hn
      change ((block n : ℝ) / κ n) * (κ n / (horizon n : ℝ)) = _
      field_simp [hn.ne']
    let middle := fun n => horizon n - 2 * block n
    have htwoDensity : Tendsto (fun n => ((2 * block n : ℕ) : ℝ) / (horizon n : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_zero] using hbdensity.const_mul 2
    have htwo : ∀ᶠ n in atTop, 2 * block n ≤ horizon n := by
      filter_upwards [hH, htwoDensity.eventually (Iio_mem_nhds zero_lt_one)] with n hh ht
      have hhR : (0 : ℝ) < horizon n := by exact_mod_cast hh
      have ht' := (div_lt_one hhR).mp ht
      exact (show 2 * block n < horizon n by exact_mod_cast ht').le
    have hmiddle : Tendsto (fun n => (middle n : ℝ) / (horizon n : ℝ))
        atTop (𝓝 1) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub htwoDensity
      simp only [sub_zero] at h
      apply h.congr'
      filter_upwards [htwo, hH] with n ht hh
      have hhR : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      simp only [middle, Nat.cast_sub ht, sub_div, div_self hhR]
    have hmiddlePos : ∀ᶠ n in atTop, 0 < middle n := by
      filter_upwards [hmiddle.eventually (Ioi_mem_nhds zero_lt_one)] with n hh
      by_contra hnot
      have hz := Nat.eq_zero_of_not_pos hnot
      simp only [hz, Nat.cast_zero, zero_div] at hh
      exact (lt_irrefl 0) hh
    have hrelative : Tendsto (fun n => (block n : ℝ) / (middle n : ℝ))
        atTop (𝓝 0) := by
      have h := hbdensity.div hmiddle one_ne_zero
      simp only [zero_div] at h
      apply h.congr'
      filter_upwards [hH] with n hh
      have hhR : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      change ((block n : ℝ) / (horizon n : ℝ)) /
        ((middle n : ℝ) / (horizon n : ℝ)) = (block n : ℝ) / (middle n : ℝ)
      field_simp [hhR]
    obtain ⟨hcount, hshort, hlong, hshortκ, hlongκ⟩ :=
      Asymptotics.tendsto_balancedBlockPartition_of_vanishingReference
        hmiddlePos hblock hrelative hκpos hbκ
    let short := fun n => balancedBlockShortLength (middle n) (block n)
    let long := fun n => short n + 1
    have hratio (length : ℕ → ℕ) (htop : Tendsto length atTop atTop)
        (hclock : Tendsto (fun n => (length n : ℝ) / κ n) atTop (𝓝 A)) :
        Tendsto (fun n => B (length n) / scale n) atTop (𝓝 r) :=
      tendsto_normalization_div_scale_of_blockLengthRatio_and_timeConstant
        (hDOA.tendsto_scale_atTop hStable) htime hd hStable.alpha_pos
        hStable.alpha_le_two hslow hscale hA htop hclock
    have herror (length : ℕ → ℕ)
        (hclock : Tendsto (fun n => (length n : ℝ) / κ n) atTop (𝓝 A)) :
        Tendsto (fun n => (length n : ℝ) * ν.real {z | threshold n < z.2}) atTop (𝓝 0) := by
      have h := hclock.mul htail
      simp only [mul_zero] at h
      apply h.congr'
      filter_upwards [hκpos] with n hn
      change ((length n : ℝ) / κ n) * (κ n * ν.real {z | threshold n < z.2}) = _
      field_simp [hn.ne']
    have hret (length : ℕ → ℕ) (htop : Tendsto length atTop atTop)
        (hclock : Tendsto (fun n => (length n : ℝ) / κ n) atTop (𝓝 A)) :=
      hreturn r hr₀' scale length hscalePos htop (hratio length htop hclock)
        threshold (herror length hclock)
    have hi := hret block hblock hbκ
    have hs := hret short hshort hshortκ
    have hl := hret long hlong hlongκ
    have hf := hend r hr₁' scale block hscalePos hblock (hratio block hblock hbκ)
      threshold (herror block hbκ)
    rw [← hbase] at hi hs hl hf
    have hκmiddle : Tendsto (fun n => κ n / (middle n : ℝ)) atTop (𝓝 0) := by
      have h := hsmall.div hmiddle one_ne_zero
      simp only [zero_div] at h
      apply h.congr'
      filter_upwards [hH] with n hh
      have hhR : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      change (κ n / (horizon n : ℝ)) /
        ((middle n : ℝ) / (horizon n : ℝ)) = κ n / (middle n : ℝ)
      field_simp [hhR]
    have hcountRate := Asymptotics.tendsto_succ_quotientBlockCount_mul_scale_div
      (hκpos.mono fun _ hh => hh.le) hbpos hmiddlePos hbκ hA hκmiddle
    have hnormalized : Tendsto (fun n =>
        q * ((balancedBlockCount (middle n) (block n) + 2 : ℕ) : ℝ) * κ n /
          (horizon n : ℝ)) atTop (𝓝 (q / A)) := by
      have h := ((hcountRate.mul hmiddle).const_mul q).add (hsmall.const_mul q)
      simp only [mul_one, mul_zero, add_zero, mul_one_div] at h
      apply h.congr'
      filter_upwards [hH, hmiddlePos] with n hh hm
      have hhR : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      have hmR : (middle n : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      simp only [balancedBlockCount, Nat.cast_add, Nat.cast_ofNat]
      field_simp [hhR, hmR]
      ring
    let core n := Set.Icc (((s : ℝ) - 3 * e) * scale n) (((s : ℝ) + 3 * e) * scale n)
    let final n := Set.Icc ((target - 3 * e) * scale n) ((target + 3 * e) * scale n)
    let step n := Kernel.restrictNoise (killedMarkedStep (lower * scale n) (upper * scale n) 0)
      {z | z.2 ≤ threshold n}
    let K n := Kernel.ofPartialStep ν (step n)
      (Kernel.measurable_restrictNoise _ (killedMarkedStep_measurable _ _ _)
        (measurableSet_le measurable_snd measurable_const))
    have hkernel n length x targetSet (ht : MeasurableSet targetSet) :
        (K n ^ length) x targetSet = iidSequenceLaw ν
          (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
            (threshold n) length x targetSet) := by
      rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw ν _ _ ht]
      congr 1
      ext ω
      exact endsInPrefix_restrictNoise_killedMarkedStep_iff _ _ _ _ _ _ _ _
    filter_upwards [hi, hs, hl, hf, hcount.eventually_gt_atTop 0,
      htwo,
      hnormalized.eventually (Ioi_mem_nhds hcost), hκpos, hscalePos,
      hH] with n hi hs hl hf hcountN htwo hcostN hκN hscaleN hn
    intro x hx
    let lengths := balancedBlockLengths (middle n) (block n)
    have hcountPos : 0 < balancedBlockCount (middle n) (block n) := by exact_mod_cast hcountN
    have hsum : block n + lengths.sum + block n = horizon n := by
      rw [balancedBlockLengths_sum hcountPos]
      dsimp [middle]
      omega
    have hreturns : ∀ length ∈ lengths, ∀ y ∈ core n,
        ENNReal.ofReal (Real.exp q) ≤ (K n ^ length) y (core n) := by
      intro length hmem y hy
      rcases mem_balancedBlockLengths hmem with h | h
      · rw [h, hkernel _ _ _ _ measurableSet_Icc]
        exact hs y hy
      · rw [h, hkernel _ _ _ _ measurableSet_Icc]
        exact hl y hy
    have hprod := Kernel.mul_pow_mul_le_pow_of_returnKernelSequence (K n) (core n) (final n)
      measurableSet_Icc measurableSet_Icc (block n) (block n) lengths x
      (ENNReal.ofReal (Real.exp q)) (ENNReal.ofReal (Real.exp q)) (ENNReal.ofReal (Real.exp q))
      (by rw [hkernel _ _ _ _ measurableSet_Icc]; exact hi x hx) hreturns
      (by intro y hy; rw [hkernel _ _ _ _ measurableSet_Icc]; exact hf y hy)
    rw [hsum, balancedBlockLengths_length hcountPos] at hprod
    have hpow : ENNReal.ofReal (Real.exp
          (q * ((balancedBlockCount (middle n) (block n) + 2 : ℕ) : ℝ))) =
        ENNReal.ofReal (Real.exp q) *
          ENNReal.ofReal (Real.exp q) ^ balancedBlockCount (middle n) (block n) *
            ENNReal.ofReal (Real.exp q) := by
      rw [mul_comm q, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg q)]
      ring
    have hDcost : D * (horizon n : ℝ) / κ n ≤
        q * ((balancedBlockCount (middle n) (block n) + 2 : ℕ) : ℝ) := by
      apply (div_le_iff₀ hκN).2
      have h := (lt_div_iff₀ (show (0 : ℝ) < horizon n by exact_mod_cast hn)).1 hcostN
      exact h.le
    refine ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hDcost)).trans
      (hpow.le.trans hprod)).trans ?_
    have htarget : final n ⊆
        Set.Icc ((target - radius) * scale n) ((target + radius) * scale n) := by
      intro y hy
      constructor <;> nlinarith [hy.1, hy.2, mul_pos (sub_pos.mpr heRadius) hscaleN]
    exact (measure_mono htarget).trans_eq (hkernel _ _ _ _ measurableSet_Icc)
  choose e he hlocalBound using hlocal
  let U (s : Set.Icc left right) := Set.Ioo ((s : ℝ) - 3 * e s) ((s : ℝ) + 3 * e s)
  obtain ⟨centers, hcover⟩ := isCompact_Icc.elim_finite_subcover U
    (fun _ => isOpen_Ioo) (by
      intro y hy
      apply Set.mem_iUnion.mpr
      refine ⟨⟨y, hy⟩, ?_⟩
      constructor <;> dsimp [U] <;> linarith [he ⟨y, hy⟩])
  have hcommon := centers.eventually_all.2 (fun s _ => hlocalBound s)
  filter_upwards [hcommon, hscalePos] with n hn hs
  intro x hx
  have hnorm : x / scale n ∈ Set.Icc left right :=
    ⟨(le_div_iff₀ hs).2 hx.1, (div_le_iff₀ hs).2 hx.2⟩
  obtain ⟨s, hsmem, hsx⟩ := Set.mem_iUnion₂.mp (hcover hnorm)
  apply hn s hsmem x
  exact ⟨le_of_lt ((lt_div_iff₀ hs).1 hsx.1), le_of_lt ((div_lt_iff₀ hs).1 hsx.2)⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
