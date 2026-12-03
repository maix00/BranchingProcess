/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Basic
import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Index
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.FiniteDimensional.IndependentBlocks
import BranchProc.Analysis.Asymptotics.Scale.Block.Length

namespace BranchProc

/-!
# Strict stability of an uncentered attraction limit

## Public declarations

- `BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isStrictlyAlphaStable_of_zeroCenter`:
  uncentered scalar attraction `Sₙ/Bₙ⇒μ` to a nondegenerate α-stable law
  implies strict α-stability of μ. No moment, sine-centering or reference
  process is assumed; includes α=1 and α=2.

Independent consecutive blocks with lengths asymptotic to `a^α n` and
`b^α n` give the weighted-copy limit. Their sum has the same source as the
single block of their combined length. Uniqueness of limits and the native
norming-ratio theorem give the strict scaling identity.
This discharges the strict-versus-general stable-law distinction in the
functional-limit input of Mallein, *N-branching random walk with α-stable
spine*, arXiv:1503.03762v2, Theorem 2.4, p. 5. It does not by itself prove
functional tightness.
-/

@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.FiniteDimensional
open scoped _root_.Topology _root_.BigOperators

set_option backward.isDefEq.respectTransparency false

/-- The stable limit of normalized IID sums with zero centering is strictly
stable: the translation in the weighted-copy identity vanishes. -/
theorem IsInDomainOfAttractionAlong.isStrictlyAlphaStable_of_zeroCenter
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hstable : IsAlphaStable α μ) : IsStrictlyAlphaStable α μ := by
  refine ⟨hstable.alpha_pos, hstable.alpha_le_two, inferInstance,
    hstable.nondegenerate, ?_⟩
  intro a b ha hb
  let len : ℕ → ℕ → ℕ := fun n j =>
    if j = 0 then ⌊(n : ℝ) * a ^ α⌋₊ else ⌊(n : ℝ) * b ^ α⌋₊
  let ratio : Fin 2 → ℝ := fun j => if j = 0 then a else b
  have hpos (x : ℝ) (hx : 0 < x) : 0 < x ^ α := Real.rpow_pos_of_pos hx _
  have hfloorTop (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ => ⌊(n : ℝ) * x ^ α⌋₊) atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    simpa [mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop (hpos x hx)
  have hfloorRatio (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ => (⌊(n : ℝ) * x ^ α⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 (x ^ α)) := by
    simpa [Asymptotics.floorBlockLength] using
      Asymptotics.tendsto_floorTime_div_nat (hpos x hx).le
  have hcancel (x : ℝ) (hx : 0 < x) : (x ^ α) ^ α⁻¹ = x := by
    rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hstable.alpha_pos.ne', Real.rpow_one]
  have hblock (j : Fin 2) : Tendsto (fun n => len n j.val) atTop atTop := by
    fin_cases j
    · simpa [len] using hfloorTop a ha
    · simpa [len] using hfloorTop b hb
  have hratio (j : Fin 2) : Tendsto (fun n => B (len n j.val) / B n)
      atTop (𝓝 (ratio j)) := by
    fin_cases j
    · simpa [len, ratio, hcancel a ha] using
        h.tendsto_norming_ratio hstable _ _ (hpos a ha) (hfloorRatio a ha)
    · simpa [len, ratio, hcancel b hb] using
        h.tendsto_norming_ratio hstable _ _ (hpos b hb) (hfloorRatio b hb)
  have hspatial := h.eventually_scale_pos.mono fun _ hn => hn.ne'
  have hjoint := tendstoInDistribution_consecutiveBlockEndpoints h 2 len B ratio
    (fun _ => 0) hblock hspatial hratio (by intro; simp)
  have hsum := hjoint.continuous_comp (continuous_apply (Fin.last 2))
  let total : ℕ → ℕ := fun n => Combinatorics.Sequence.blockStart (len n) 2
  have htotal (n : ℕ) : total n = ⌊(n : ℝ) * a ^ α⌋₊ + ⌊(n : ℝ) * b ^ α⌋₊ := by
    simp [total, Combinatorics.Sequence.blockStart, Finset.sum_range_succ, len]
  have htTop : Tendsto total atTop atTop := by
    apply tendsto_atTop_mono _ (hfloorTop a ha)
    intro n
    rw [htotal]
    exact Nat.le_add_right _ _
  have htRatio : Tendsto (fun n => (total n : ℝ) / (n : ℝ))
      atTop (𝓝 (a ^ α + b ^ α)) := by
    simpa only [htotal, Nat.cast_add, add_div] using
      (hfloorRatio a ha).add (hfloorRatio b hb)
  have htNorm := h.tendsto_norming_ratio hstable total (a ^ α + b ^ α)
    (add_pos (hpos a ha) (hpos b hb)) htRatio
  have hwhole := h.tendstoInDistribution_partialSum_div total B (c := 0) htTop hspatial
    htNorm (by simp)
  have hsum' : TendstoInDistribution
      (fun n ω => AdditivePath.displacement (total n) ω / B n) atTop
      (fun z : Fin 2 → ℝ => a * z 0 + b * z 1)
      (fun _ => iidSequenceLaw ν) (Measure.pi fun _ : Fin 2 => μ) := by
    simpa [Function.comp_def, total, ratio, Fin.partialSum] using hsum
  have hwhole' : TendstoInDistribution
      (fun n ω => AdditivePath.displacement (total n) ω / B n) atTop
      (fun z : ℝ => alphaStableScale α a b * z)
      (fun _ => iidSequenceLaw ν) μ := by
    simpa [AdditivePath.displacement, alphaStableScale, one_div] using hwhole
  have heq := tendstoInDistribution_unique _ hsum' hwhole'
  have hprod := (measurePreserving_finTwoArrow μ).map_eq
  calc
    (μ.prod μ).map (weightedSum a b) =
        (Measure.pi fun _ : Fin 2 => μ).map
          (fun z : Fin 2 → ℝ => a * z 0 + b * z 1) := by
      rw [← hprod, Measure.map_map (measurable_weightedSum a b)
        MeasurableEquiv.finTwoArrow.measurable]
      rfl
    _ = μ.map (fun z => alphaStableScale α a b * z) := heq

end ProbabilityTheory
end
