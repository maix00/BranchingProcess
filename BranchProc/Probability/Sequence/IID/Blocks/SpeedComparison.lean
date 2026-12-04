/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.StrongLaw

namespace BranchProc

/-!
# IID block bounds for an asymptotic slope

Let $P_n$ be a real-valued random position with $P_n/n\to v$ almost surely,
and let $(X_k)_{k\ge0}$ be pairwise independent, identically distributed,
integrable increments. If at block boundaries $kL$ the position is bounded
by the partial sums of these increments, the strong law compares $v$ with
$\mathbb E[X_0]/L$. The position process need not itself be a random walk. Fixed-length entries
are derived from the random-clock comparison, with no parallel strong-law proof.
For IID cycle lengths the clock hypothesis follows from Mathlib's strong law.
This is the comparison step in B. Mallein, *N-branching random walk with
α-stable spine*, arXiv:1503.03762v2, §4.4 pp.18–19; construction of actual
regenerative cycles and their IID law are separate model obligations.

## Public declarations

- `expectedCycleMean_le_limit_of_cycleLowerBound` and
  `limit_le_expectedCycleMean_of_cycleUpperBound` permit random cycle boundaries
  with an almost surely positive limiting mean duration. The clock and rewards
  may be dependent; only the reward marginals need pairwise independence.
- `expectedCycleReward_div_meanDuration_le_limit` and
  `limit_le_expectedCycleReward_div_meanDuration` derive the clock limit
  from separately IID integrable cycle durations, without independence
  between durations and rewards.
- `limit_le_expectedBlockMean_of_blockUpperBound` proves
  $v\le\mathbb E[X_0]/L$ when $P_{kL}\le\sum_{i<k}X_i$ almost surely.
- `expectedBlockMean_le_limit_of_blockLowerBound` proves the reverse bound
  when $\sum_{i<k}X_i\le P_{kL}$ almost surely.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- An almost surely asymptotically linear random clock suffices for the
cycle lower comparison. No independence between the clock and rewards is needed. -/
theorem expectedCycleMean_le_limit_of_cycleLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (clock : Ω → ℕ → ℕ) (durationMean : ℝ) (hmean : 0 < durationMean)
    (position : Ω → ℕ → ℝ) (v : ℝ) (increment : ℕ → Ω → ℝ)
    (hint : Integrable (increment 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (increment i) (increment j) μ))
    (hident : ∀ i, IdentDistrib (increment i) (increment 0) μ μ)
    (hposition : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • position ω n) atTop (𝓝 v))
    (hclock : ∀ᵐ ω ∂μ, Tendsto
      (fun k : ℕ => (k : ℝ)⁻¹*(clock ω k : ℝ)) atTop (𝓝 durationMean))
    (hcycle : ∀ᵐ ω ∂μ, ∀ k,
      ∑ i ∈ Finset.range k, increment i ω ≤ position ω (clock ω k)) :
    (∫ ω, increment 0 ω ∂μ) / durationMean ≤ v := by
  have hsum := ProbabilityTheory.strong_law_ae increment hint hindep hident
  obtain ⟨ω,hp,ht,hs,hc⟩ := (hposition.and (hclock.and (hsum.and hcycle))).exists
  have hreal : Tendsto (fun k : ℕ => (clock ω k : ℝ)) atTop atTop := by
    apply (Tendsto.pos_mul_atTop hmean ht tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    change (k : ℝ)⁻¹*(clock ω k : ℝ)*k=(clock ω k : ℝ)
    field_simp
  have hindex : Tendsto (clock ω) atTop atTop := tendsto_natCast_atTop_iff.mp hreal
  have hscaled : Tendsto (fun k : ℕ => (k : ℝ)⁻¹*position ω (clock ω k))
      atTop (𝓝 (v*durationMean)) := by
    apply ((hp.comp hindex).mul ht).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ),hindex.eventually_gt_atTop 0] with k hk hcpos
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hcR : (clock ω k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hcpos
    change (clock ω k : ℝ)⁻¹*position ω (clock ω k)*
      ((k : ℝ)⁻¹*(clock ω k : ℝ)) = (k : ℝ)⁻¹*position ω (clock ω k)
    field_simp
  apply (div_le_iff₀ hmean).mpr
  apply le_of_tendsto_of_tendsto (by simpa only [smul_eq_mul] using hs) hscaled
  exact Eventually.of_forall fun k => mul_le_mul_of_nonneg_left (hc k) (by positivity)

/-- Upper comparison at an asymptotically linear random cycle clock. -/
theorem limit_le_expectedCycleMean_of_cycleUpperBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (clock : Ω → ℕ → ℕ) (durationMean : ℝ) (hmean : 0 < durationMean)
    (position : Ω → ℕ → ℝ) (v : ℝ) (increment : ℕ → Ω → ℝ)
    (hint : Integrable (increment 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (increment i) (increment j) μ))
    (hident : ∀ i, IdentDistrib (increment i) (increment 0) μ μ)
    (hposition : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • position ω n) atTop (𝓝 v))
    (hclock : ∀ᵐ ω ∂μ, Tendsto
      (fun k : ℕ => (k : ℝ)⁻¹*(clock ω k : ℝ)) atTop (𝓝 durationMean))
    (hcycle : ∀ᵐ ω ∂μ, ∀ k,
      position ω (clock ω k) ≤ ∑ i ∈ Finset.range k, increment i ω) :
    v ≤ (∫ ω, increment 0 ω ∂μ) / durationMean := by
  have hneg := expectedCycleMean_le_limit_of_cycleLowerBound μ clock durationMean hmean
    (fun ω n => -position ω n) (-v) (fun i ω => -increment i ω) hint.neg
    (fun i j hij => (hindep hij).comp measurable_neg measurable_neg)
    (fun i => (hident i).neg)
    (hposition.mono fun ω h => by simpa only [smul_neg] using h.neg) hclock
    (hcycle.mono fun ω h k => by simpa only [Finset.sum_neg_distrib] using neg_le_neg (h k))
  simpa only [integral_neg,neg_div,neg_le_neg_iff] using hneg

/-- For separately IID durations and rewards, the clock hypothesis follows
from the strong law. Durations and rewards may be dependent. -/
theorem expectedCycleReward_div_meanDuration_le_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (duration : ℕ → Ω → ℕ) (increment : ℕ → Ω → ℝ)
    (htimeInt : Integrable (fun ω => (duration 0 ω : ℝ)) μ)
    (htimeIndep : Pairwise (fun i j => IndepFun
      (fun ω => (duration i ω : ℝ)) (fun ω => (duration j ω : ℝ)) μ))
    (htimeIdent : ∀ i, IdentDistrib (fun ω => (duration i ω : ℝ))
      (fun ω => (duration 0 ω : ℝ)) μ μ)
    (hmean : 0 < ∫ ω, (duration 0 ω : ℝ) ∂μ)
    (hint : Integrable (increment 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (increment i) (increment j) μ))
    (hident : ∀ i, IdentDistrib (increment i) (increment 0) μ μ)
    (position : Ω → ℕ → ℝ) (v : ℝ)
    (hposition : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • position ω n) atTop (𝓝 v))
    (hcycle : ∀ᵐ ω ∂μ, ∀ k, ∑ i ∈ Finset.range k, increment i ω ≤
      position ω (∑ i ∈ Finset.range k, duration i ω)) :
    (∫ ω, increment 0 ω ∂μ)/(∫ ω, (duration 0 ω : ℝ) ∂μ) ≤ v := by
  apply expectedCycleMean_le_limit_of_cycleLowerBound μ
    (fun ω k => ∑ i ∈ Finset.range k, duration i ω)
    (∫ ω, (duration 0 ω : ℝ) ∂μ) hmean position v increment hint hindep hident hposition
    (hcycle := hcycle)
  simpa only [Nat.cast_sum,smul_eq_mul] using
    (ProbabilityTheory.strong_law_ae (fun i ω => (duration i ω : ℝ))
      htimeInt htimeIndep htimeIdent)

/-- The upper comparison for separately IID durations and rewards. -/
theorem limit_le_expectedCycleReward_div_meanDuration
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (duration : ℕ → Ω → ℕ) (increment : ℕ → Ω → ℝ)
    (htimeInt : Integrable (fun ω => (duration 0 ω : ℝ)) μ)
    (htimeIndep : Pairwise (fun i j => IndepFun
      (fun ω => (duration i ω : ℝ)) (fun ω => (duration j ω : ℝ)) μ))
    (htimeIdent : ∀ i, IdentDistrib (fun ω => (duration i ω : ℝ))
      (fun ω => (duration 0 ω : ℝ)) μ μ)
    (hmean : 0 < ∫ ω, (duration 0 ω : ℝ) ∂μ)
    (hint : Integrable (increment 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (increment i) (increment j) μ))
    (hident : ∀ i, IdentDistrib (increment i) (increment 0) μ μ)
    (position : Ω → ℕ → ℝ) (v : ℝ)
    (hposition : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • position ω n) atTop (𝓝 v))
    (hcycle : ∀ᵐ ω ∂μ, ∀ k, position ω (∑ i ∈ Finset.range k, duration i ω) ≤
      ∑ i ∈ Finset.range k, increment i ω) :
    v ≤ (∫ ω, increment 0 ω ∂μ)/(∫ ω, (duration 0 ω : ℝ) ∂μ) := by
  apply limit_le_expectedCycleMean_of_cycleUpperBound μ
    (fun ω k => ∑ i ∈ Finset.range k, duration i ω)
    (∫ ω, (duration 0 ω : ℝ) ∂μ) hmean position v increment hint hindep hident hposition
    (hcycle := hcycle)
  simpa only [Nat.cast_sum,smul_eq_mul] using
    (ProbabilityTheory.strong_law_ae (fun i ω => (duration i ω : ℝ))
      htimeInt htimeIndep htimeIdent)

private theorem constant_block_clock (L : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹*((k*L : ℕ) : ℝ)) atTop (𝓝 (L : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  simp [Nat.cast_mul,hkR]

/-- Fixed block lengths are a special case of the random-clock comparison. -/
theorem limit_le_expectedBlockMean_of_blockUpperBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : ℕ) (hL : 0 < L)
    (position : Ω → ℕ → ℝ) (v : ℝ)
    (increment : ℕ → Ω → ℝ)
    (hint : Integrable (increment 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (increment i) (increment j) μ))
    (hident : ∀ i, IdentDistrib (increment i) (increment 0) μ μ)
    (hposition : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • position ω n) atTop (𝓝 v))
    (hblock : ∀ᵐ ω ∂μ, ∀ k,
      position ω (k * L) ≤ ∑ i ∈ Finset.range k, increment i ω) :
    v ≤ (∫ ω, increment 0 ω ∂μ) / (L : ℝ) :=
  limit_le_expectedCycleMean_of_cycleUpperBound μ (fun _ k => k*L) L
    (by exact_mod_cast hL) position v increment hint hindep hident hposition
    (Eventually.of_forall fun _ => constant_block_clock L) hblock

/-- Fixed block lengths are a special case of the random-clock comparison. -/
theorem expectedBlockMean_le_limit_of_blockLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : ℕ) (hL : 0 < L)
    (position : Ω → ℕ → ℝ) (v : ℝ)
    (increment : ℕ → Ω → ℝ)
    (hint : Integrable (increment 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (increment i) (increment j) μ))
    (hident : ∀ i, IdentDistrib (increment i) (increment 0) μ μ)
    (hposition : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • position ω n) atTop (𝓝 v))
    (hblock : ∀ᵐ ω ∂μ, ∀ k,
      ∑ i ∈ Finset.range k, increment i ω ≤ position ω (k * L)) :
    (∫ ω, increment 0 ω ∂μ) / (L : ℝ) ≤ v :=
  expectedCycleMean_le_limit_of_cycleLowerBound μ (fun _ k => k*L) L
    (by exact_mod_cast hL) position v increment hint hindep hident hposition
    (Eventually.of_forall fun _ => constant_block_clock L) hblock

end ProbabilityTheory

end
