/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.StableRangeUpper
public import BranchProc.Probability.Process.RandomWalk.Path.Window.Basic
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.BlockLimit
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Corridor
import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Analysis.Asymptotics.Scale.Block.Count
import Mathlib.Topology.Order.LeftRight

namespace BranchProc

/-!
# Sharp stable horizontal upper rate at the original clock

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.eventually_closedIntervalProbability_le_exp_of_stableDomain`:
  uncentered scalar attraction and 0<α≤2, including general index-one drift,
  a reference escape rate C and its actual source clock d>0 give, for
  every D>dC/((upper−lower)/2)^α, eventually uniformly over initial x,
  `P(lower aₙ≤x+Sⱼ≤upper aₙ, 0≤j≤Hₙ)≤exp(D Hₙ/κν(aₙ))`.
  Only aₙ→∞, Hₙ>0 and κν(aₙ)/Hₙ→0 are needed for the horizon/space scales.

The path limit is derived from scalar attraction and identified with the
reference by uniqueness, not assumed. Existing Mogul'skii complete-block
bounds and the closed-set path comparison are reused. A fixed widened
range and fixed block amplitude are chosen before n→∞; no boundary-zero
assumption or varying diagonal is introduced. This is the horizontal upper
argument behind Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Theorem 2.3, Corollary 2.5 and the upper direction of
Lemma 2.6, pp. 5–7. The source normalization caveat is not suppressed: d is
lim κν(Bₙ)/n for the actual increment-based truncated-moment clock.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- The source-clock horizontal upper rate, uniform over all initial states.
The reference law and clock identify its constant; functional convergence
and block ratios are derived from the original scalar attraction. Follows
the Mogul'skii upper argument cited in Mallein v2, Corollary 2.5 and Lemma 2.6. -/
theorem eventually_closedIntervalProbability_le_exp_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C)
    (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    {lower upper D : ℝ} (hwidth : lower < upper)
    (hD : d * (C / (((upper - lower) / 2) ^ α)) < D)
    (scale : ℕ → ℝ) (horizon : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop) (hH : ∀ᶠ n in atTop, 0 < horizon n)
    (hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / (horizon n : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment |
        InClosedInterval (lower * scale n) (upper * scale n) (horizon n) initial increment} ≤
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / stableScaleTime α ν (scale n))) := by
  have hStable := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable
  let w := upper - lower
  have hw : 0 < w := sub_pos.mpr hwidth
  have hc : ContinuousAt (fun ε : ℝ => d * (C / (((w + ε) / 2) ^ α))) 0 := by
    fun_prop (disch := first | positivity | exact Or.inr hStable.alpha_pos.le)
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, d * (C / (((w + ε) / 2) ^ α)) < D :=
    hc.tendsto.eventually (gt_mem_nhds (by simpa [w] using hD))
  obtain ⟨ε, hε, hεD⟩ := hnear.exists_gt
  have h := Range.eventually_rangeProbability_le_exp_of_stableDomain ν hDOA hEscape hd hclock
    (by positivity : 0 < w + ε) hεD scale horizon hscale hH hsmall
  filter_upwards [h, hscale.eventually_gt_atTop 0] with n hn hs
  intro initial
  refine (measure_mono ?_).trans hn
  intro increment hi i j
  have hi' := hi i
  have hj' := hi j
  simp only [history_eq_fromIncrements, AdditivePath.fromIncrements] at hi' hj'
  apply abs_lt.mpr
  constructor <;> dsimp only [w] <;>
    nlinarith only [hi'.1, hi'.2, hj'.1, hj'.2, mul_pos hε hs]

end ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
end
