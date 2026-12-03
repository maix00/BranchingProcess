/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity
import BranchProc.Analysis.Asymptotics.Scale.Block.Count
import Mathlib.Topology.Order.LeftRight

namespace BranchProc

/-!
# Sharp horizontal marked-corridor lower rate

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorLowerRate_of_stableDomain`:
  uncentered scalar attraction to a stable law with α<2, the explicit
  index-one centering and two-sided mass give a source clock d>0 and the
  original stable law's negative escape constant C. For lower<0<upper,
  every D<dC/((upper−lower)/2)^α eventually satisfies
  `exp(D Hₙ/κν(aₙ))≤Pν(marked corridor through Hₙ)`, provided aₙ→∞,
  κν(aₙ)/Hₙ→0 and κν(aₙ)ν(mark>thresholdₙ)→0.

The same d and C work for all horizontal corridors. First fix the block
parameter A and let n tend to infinity; the fixed loss is log(2)/A.
Then enlarge A and shrink the interior margin. Neither a varying diagonal
nor a new moment or independence condition is used. The corridor includes
the true terminal generation. This is the horizontal survival lower-bound
part of B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp. 6–7, (2.7)–(2.8).
General initial/terminal windows, moving boundaries, unrestricted index-one
drift and the discrete Gaussian functional limit remain separate obligations.
C is the native negative half-width-one range constant; its clock factor d
is retained, not silently identified with source (1.8).
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- Sharp horizontal survival lower bound, using the actual source clock and
original limiting stable law. Follows the fixed-block and margin limits in
Mallein, arXiv:1503.03762v2, Lemma 2.6, pp. 6–7. -/
theorem exists_corridorLowerRate_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ lower upper D : ℝ, lower < 0 → 0 < upper →
            D < d * (C / (((upper - lower) / 2) ^ α)) →
            ∀ (scale threshold : ℕ → ℝ) (horizon : ℕ → ℕ),
            Tendsto scale atTop atTop → (∀ᶠ n in atTop, 0 < horizon n) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
              (horizon n : ℝ)) atTop (𝓝 0) →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
            ∀ᶠ n in atTop,
              ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) /
                stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν
                (corridorEvent (lower * scale n) (upper * scale n) 0
                  (threshold n) (horizon n) 0) := by
  have hwindows : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      (-1 : ℝ) + 4 * (1 / 100) < (((i : ℝ) - 1) * (1 / 100)) ∧
        ((i : ℝ) + 1) * (1 / 100) < 1 - 4 * (1 / 100) := by
    intro i hi
    have hi' : (-3 : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) ≤ 3 := by
      exact_mod_cast Finset.mem_Icc.mp hi
    constructor <;> linarith
  obtain ⟨d, hd, htime, P, hP, C, hEscape, _⟩ :=
    exists_corridorClockBlockLowerBound_of_stableDomain ν hDOA hStable hα₂ hcenter hcdf
      (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num : (-1 : ℝ) + 4 * (1 / 100) < 0)
      (by norm_num : (0 : ℝ) < 1 - 4 * (1 / 100)) hwindows
  refine ⟨d, hd, htime, P, hP, C, hEscape, ?_⟩
  intro lower upper D hlower hupper hD scale threshold horizon hscale hH hsmall htail
  have hwidth : 0 < (upper - lower) / 2 := by linarith
  have hc : ContinuousAt
      (fun e : ℝ => d * (C / (((upper - lower - 8 * e) / 2) ^ α))) 0 := by
    have harg : (upper - lower - 8 * (0 : ℝ)) / 2 ≠ 0 := by
      simpa only [mul_zero, sub_zero] using hwidth.ne'
    have hpow : ((upper - lower - 8 * (0 : ℝ)) / 2) ^ α ≠ 0 := by
      simpa only [mul_zero, sub_zero] using (Real.rpow_pos_of_pos hwidth α).ne'
    fun_prop (disch := first | assumption | exact Or.inr hStable.alpha_pos.le)
  have hnear : ∀ᶠ e : ℝ in 𝓝 0,
      lower + 8 * e < 0 ∧ 0 < upper - 8 * e ∧
        D < d * (C / (((upper - lower - 8 * e) / 2) ^ α)) := by
    filter_upwards [((show ContinuousAt (fun e : ℝ => lower + 8 * e) 0 by fun_prop).tendsto).eventually
        (gt_mem_nhds (by simpa using hlower)),
      ((show ContinuousAt (fun e : ℝ => upper - 8 * e) 0 by fun_prop).tendsto).eventually
        (Ioi_mem_nhds (by simpa using hupper)),
      hc.tendsto.eventually (Ioi_mem_nhds (by simpa using hD))]
      with e he₁ he₂ he₃
    exact ⟨he₁, he₂, he₃⟩
  obtain ⟨e, he, hlow, hup, hD'⟩ := hnear.exists_gt
  have hwindows' : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lower + 4 * e < (((i : ℝ) - 1) * e) ∧
        ((i : ℝ) + 1) * e < upper - 4 * e := by
    intro i hi
    have hi' : (-3 : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) ≤ 3 := by
      exact_mod_cast Finset.mem_Icc.mp hi
    have h₁ := mul_nonneg (show 0 ≤ (i : ℝ) + 3 by linarith) he.le
    have h₂ := mul_nonneg (show 0 ≤ 3 - (i : ℝ) by linarith) he.le
    constructor <;> nlinarith
  obtain ⟨d', hd', htime', P', hP', C', hEscape', hblocks⟩ :=
    exists_corridorClockBlockLowerBound_of_stableDomain ν hDOA hStable hα₂ hcenter hcdf he
      (by linarith : lower + 4 * e < 0) (by linarith : 0 < upper - 4 * e) hwindows'
  have hdeq : d' = d := tendsto_nhds_unique htime' htime
  have hPeq : (P' : Measure (CadlagPath unitInterval ℝ)) = (P : Measure _) := hP'.unitInterval_measure_eq hP
  have hCeq : C' = C := by
    have ht := hEscape'.tendsto
    rw [hPeq] at ht
    exact tendsto_nhds_unique ht hEscape.tendsto
  rw [hdeq, hCeq] at hblocks
  let c₀ := C / (((upper - lower - 8 * e) / 2) ^ α)
  obtain ⟨v, hDv, hv⟩ := exists_between hD'
  let δ := (d * c₀ - v) / d
  have hδ : 0 < δ := div_pos (sub_pos.mpr hv) hd
  have hvEq : d * (c₀ - δ) = v := by dsimp [δ]; field_simp; ring
  obtain ⟨A₀, hA₀, hreturn⟩ := hblocks δ hδ
  let A := max A₀ (max 1 (Real.log 2 / (v - D))) + 1
  have hA : A₀ < A := by dsimp [A]; linarith [le_max_left A₀ (max 1 (Real.log 2 / (v - D)))]
  have hApos : 0 < A := lt_trans hA₀ hA
  have hlarge : Real.log 2 / (v - D) < A := by
    have h := le_trans (le_max_right 1 (Real.log 2 / (v - D)))
      (le_max_right A₀ (max 1 (Real.log 2 / (v - D))))
    dsimp [A]; linarith
  let q := v * A - Real.log 2
  have hcost : D < q / A := by
    have h := (div_lt_iff₀ (sub_pos.mpr hDv)).1 hlarge
    apply (lt_div_iff₀ hApos).2
    dsimp [q]; nlinarith
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let block := fun n => ⌊A * κ n⌋₊
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation hStable hStable.alpha_pos hα₂
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation
      hStable.alpha_pos hStable.alpha_le_two hslow).comp hscale
  have hblock : Tendsto block atTop atTop :=
    tendsto_nat_floor_atTop.comp (hκ.const_mul_atTop hApos)
  have hblockRatio : Tendsto (fun n => (block n : ℝ) / κ n) atTop (𝓝 A) := by
    have hfloor := Asymptotics.tendsto_floorBlockLength_div_argument (hκ.const_mul_atTop hApos)
    have hm := hfloor.mul_const A
    simp only [one_mul] at hm
    apply hm.congr'
    filter_upwards [hκ.eventually_gt_atTop 0] with n hn
    change ((block n : ℝ) / (A * κ n)) * A = (block n : ℝ) / κ n
    field_simp [hn.ne', hApos.ne']
  have hcount := Asymptotics.tendsto_succ_quotientBlockCount_mul_scale_div
    (hκ.eventually_ge_atTop 0) (hblock.eventually_gt_atTop 0) hH hblockRatio hApos hsmall
  have hnormalized : Tendsto (fun n =>
      (q * ((horizon n / block n + 1 : ℕ) : ℝ)) * κ n / (horizon n : ℝ))
      atTop (𝓝 (q / A)) := by
    simpa only [mul_div_assoc, mul_assoc, div_eq_mul_inv, one_mul] using hcount.const_mul q
  have hbound := hreturn A hA scale threshold hscale htail
  have hbase : Real.exp q = Real.exp ((c₀ - δ) * (d * A)) / 2 := by
    dsimp [q]
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    congr 2
    rw [show (c₀ - δ) * (d * A) = (d * (c₀ - δ)) * A by ring, hvEq]
  filter_upwards [hbound, hnormalized.eventually (Ioi_mem_nhds hcost), hH,
    hκ.eventually_gt_atTop 0, hscale.eventually_gt_atTop 0] with n hn hcostN hHn hκn hsn
  have hz : (0 : ℝ) ∈ Set.Icc (-3 * (e * scale n)) (3 * (e * scale n)) := by
    constructor <;> nlinarith [mul_pos he hsn]
  have hp := hn (horizon n) ⟨0, hz⟩
  change ENNReal.ofReal (Real.exp ((c₀ - δ) * (d * A)) / 2) ^
    (horizon n / block n + 1) ≤ _ at hp
  rw [← hbase] at hp
  have hDCost : D * (horizon n : ℝ) / κ n ≤
      q * ((horizon n / block n + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hκn).2
    have h := (lt_div_iff₀ (show (0 : ℝ) < horizon n by exact_mod_cast hHn)).1 hcostN
    exact h.le
  have hpow : ENNReal.ofReal (Real.exp (q * ((horizon n / block n + 1 : ℕ) : ℝ))) =
      ENNReal.ofReal (Real.exp q) ^ (horizon n / block n + 1) := by
    rw [mul_comm q, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg q)]
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hDCost)).trans (hpow.le.trans hp)

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
