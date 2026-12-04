/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.ConvergenceInDistribution.Portmanteau

namespace BranchProc
/-!
# Negative support under uncentered attraction

## Public declarations

* `ProbabilityTheory.IsInDomainOfAttractionAlong.measure_Iio_pos_of_limit`:
  if uncentered IID sums with eventually positive normalization converge to
  a law charging (−∞,0), the original increment law also charges (−∞,0).

No stability, moment or growth assumption on the normalizing sequence is
needed. Nonnegative increments have nonnegative sums; the open-set
Portmanteau bound excludes a negative limiting mass. This supplies the
support step in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.10.
-/
@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter

/-- Positive negative-half-line mass of an uncentered attraction limit
forces the original law to have negative increments. -/
theorem IsInDomainOfAttractionAlong.measure_Iio_pos_of_limit
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {scale : ℕ → ℝ} (h : IsInDomainOfAttractionAlong ν μ scale (fun _ => 0))
    (hneg : 0 < μ (Set.Iio 0)) : 0 < ν (Set.Iio 0) := by
  by_contra hnot
  have hzero : ν (Set.Iio 0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ x := by
    simpa only [ae_iff, not_le, Set.Iio_def] using hzero
  have hseq : ∀ᵐ s ∂iidSequenceLaw ν, ∀ j, 0 ≤ s j := by
    rw [ae_all_iff]
    intro j
    have hj := hnonneg
    rw [← iidSequenceLaw_map_apply ν j] at hj
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hj
  obtain ⟨q, hq, hmass⟩ :=
    BranchProc.MeasureTheory.TendstoInDistribution.exists_eventually_measure_map_ge_pos_of_isOpen
      h.tendstoInDistribution isOpen_Iio (by simpa only [Measure.map_id] using hneg)
  obtain ⟨n, hn, hp⟩ := (h.eventually_scale_pos.and hmass).exists
  have hs : ∀ᵐ s ∂iidSequenceLaw ν, 0 ≤ normalizedIidSum scale (fun _ => 0) n s := by
    filter_upwards [hseq] with s hs
    exact mul_nonneg (inv_nonneg.mpr hn.le)
      (by simpa only [sub_zero] using Finset.sum_nonneg (fun j _ => hs j))
  have hz : (iidSequenceLaw ν).map (normalizedIidSum scale (fun _ => 0) n)
      (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (normalizedIidSum_measurable _ _ _) measurableSet_Iio]
    have hset : normalizedIidSum scale (fun _ => 0) n ⁻¹' Set.Iio 0 =
        {s | ¬ 0 ≤ normalizedIidSum scale (fun _ => 0) n s} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, not_le]
    rw [hset]
    exact ae_iff.mp hs
  rw [hz] at hp
  exact hq.not_ge hp
end ProbabilityTheory
end
