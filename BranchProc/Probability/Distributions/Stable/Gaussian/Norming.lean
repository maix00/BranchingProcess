/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic
public import BranchProc.Probability.Distributions.Stable.Domain.Attraction
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.SmallCutoff
import BranchProc.Analysis.Asymptotics.Scale.Inverse.ExactRoots
import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Index

/-!
# Gaussian clocks and the infimum of all positive exact roots

## Public declarations

- `BranchProc.ProbabilityTheory.gaussianReal_sInf_scaleTime_fiber_tendsto_zero`:
  for every nondegenerate Gaussian law and every exponent parameter, the
  infimum of {x > 0 : κ(x) = y} tends to zero as y tends to infinity.
- `BranchProc.ProbabilityTheory.not_gaussianReal_attraction_along_sInf_scaleTime_fiber`:
  no probability increment law has a centered Gaussian attraction limit along
  that sequence of infima at integer levels.

B. Mallein, N-Branching random walk with α-stable spine,
arXiv:1503.03762v2, (1.6)–(1.7), p.2, uses all positive exact solutions.
The result isolates this literal normalization issue: it does not refute a
speed theorem with an independently justified large asymptotic inverse.
All positive Gaussian variances are covered, so rescaling the limiting law
cannot remove the small-root obstruction.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set
open scoped _root_.Topology _root_.NNReal
@[expose] public section
namespace BranchProc.ProbabilityTheory

private theorem gaussianReal_truncatedSecondMoment_pos (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (r : ℝ) (hr : 0 < r) :
    0 < truncatedSecondMoment (_root_.ProbabilityTheory.gaussianReal m v) r := by
  apply (truncatedSecondMoment_pos_iff r).2
  have habs := _root_.ProbabilityTheory.gaussianReal_absolutelyContinuous' m hv
  have hp : 0 < (volume : Measure ℝ) (Ioo (0 : ℝ) r) := by
    simpa using ENNReal.ofReal_pos.mpr hr
  have hg : 0 < _root_.ProbabilityTheory.gaussianReal m v (Ioo (0 : ℝ) r) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    exact hp.ne' (habs hz)
  apply hg.trans_le (measure_mono ?_)
  intro x hx
  exact ⟨⟨by linarith [hx.1],hx.2.le⟩,by simpa using hx.1.ne'⟩


theorem gaussianReal_sInf_scaleTime_fiber_tendsto_zero
    {α : ℝ} (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Tendsto (fun y : ℝ => sInf {x : ℝ | 0 < x ∧ stableScaleTime α (gaussianReal m v) x = y})
      atTop (𝓝 0) := by
  let _ := _root_.ProbabilityTheory.nullSingletonClass_gaussianReal (μ := m) hv
  have hpos := gaussianReal_truncatedSecondMoment_pos m v hv
  exact Asymptotics.tendsto_sInf_pos_fiber_zero_of_tendsto_zero_right
    (continuousOn_stableScaleTime_pos hpos)
    (stableScaleTime_tendsto_atTop_zero_right hpos)

theorem not_gaussianReal_attraction_along_sInf_scaleTime_fiber
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (v : ℝ≥0) (hv : v ≠ 0) :
    ¬ IsInDomainOfAttractionAlong ν (gaussianReal 0 v)
      (fun n : ℕ => sInf {x : ℝ | 0 < x ∧ stableScaleTime 2 (gaussianReal 0 v) x = (n : ℝ)})
      (fun _ => 0) := by
  intro h
  have ht := h.tendsto_scale_atTop (isStrictlyAlphaStable_gaussianReal_zero hv).isAlphaStable
  have hz := (gaussianReal_sInf_scaleTime_fiber_tendsto_zero (α := 2) 0 v hv).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,h'n⟩ := ((ht.eventually_gt_atTop 1).and
    (hz.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  exact (not_lt_of_ge hn.le) h'n

end BranchProc.ProbabilityTheory
