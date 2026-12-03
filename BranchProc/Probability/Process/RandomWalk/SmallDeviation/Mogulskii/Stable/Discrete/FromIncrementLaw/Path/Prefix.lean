/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.VariableUpper

namespace BranchProc

/-!
# Uniform original-time corridor prefixes

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_prefixProbability_le_exp_of_stableDomain`:
  for H_n/n→τ>0 and κ_X(a_n)/n→0, the actual constraints at times j/n
  through H_n have upper cost `exp(D H_n/κ_X(a_n))`, uniformly in initial x,
  whenever `D>d C 2^α∫₀¹(g(τt)−f(τt))^(−α)dt`. Boundary separation is
  required only on the restricted interval; no source moment or cdf premise
  is added. The spatial scale is a_n, not a_(H_n).

This is the fixed-prefix use of Corollary 2.5 in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.3, pp.8–9. Compact uniform continuity and the exact grid
identity `(H_n/n)(j/H_n)=j/n` reduce to the shared variable-boundary upper.
The original reference reassembly remains independent in Research's BarrierPrefix.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private lemma uniform_time_restriction (f : C(unitInterval, ℝ))
    {ratio : ℕ → ℝ} {τ : ℝ} (hr : Tendsto ratio atTop (𝓝 τ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval,
      |f (Set.projIcc 0 1 zero_le_one (ratio n * t)) -
        f (Set.projIcc 0 1 zero_le_one (τ * t))| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  filter_upwards [hr.eventually (Metric.ball_mem_nhds τ hδ)] with n hn
  intro t
  apply hf
  rw [Subtype.dist_eq, Real.dist_eq]
  apply lt_of_le_of_lt (Set.abs_projIcc_sub_projIcc zero_le_one) ?_
  have ht : |(t : ℝ)| ≤ 1 := by simpa only [abs_of_nonneg t.property.1] using t.property.2
  calc
    |ratio n * (t : ℝ) - τ * t| = |ratio n - τ| * |(t : ℝ)| := by rw [← sub_mul, abs_mul]
    _ ≤ |ratio n - τ| := mul_le_of_le_one_right (abs_nonneg _) ht
    _ < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hn

/-- The actual prefix in the proof of Mallein v2 Lemma 3.3: time j/n,
not j/H_n, and a_n, not a_(H_n). Separation is needed only on [0,τ]. -/
theorem eventually_prefixProbability_le_exp_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) (horizon : ℕ → ℕ)
    {τ : ℝ} (hτ : 0 < τ)
    (hratio : Tendsto (fun n => (horizon n : ℝ) / n) atTop (𝓝 τ))
    (hw : ∀ t : unitInterval,
      lower (Set.projIcc 0 1 zero_le_one (τ * t)) <
        upper (Set.projIcc 0 1 zero_le_one (τ * t)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / n) atTop (𝓝 0))
    {D : ℝ}
    (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α
      ⟨fun t => lower (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
      ⟨fun t => upper (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩ < D) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin (horizon n + 1),
        lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
          initial + (scale n)⁻¹ * AdditivePath.displacement j increment ∧
        initial + (scale n)⁻¹ * AdditivePath.displacement j increment ≤
          upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / stableScaleTime α ν (scale n))) := by
  let l : C(unitInterval, ℝ) :=
    ⟨fun t => lower (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
  let u : C(unitInterval, ℝ) :=
    ⟨fun t => upper (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
  let ratio := fun n => (horizon n : ℝ) / n
  let ln := fun n (t : unitInterval) => lower (Set.projIcc 0 1 zero_le_one (ratio n * t))
  let un := fun n (t : unitInterval) => upper (Set.projIcc 0 1 zero_le_one (ratio n * t))
  have hpos : ∀ᶠ n in atTop, 0 < horizon n := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds hτ)] with n hn
    by_contra h
    have hz : horizon n = 0 := Nat.eq_zero_of_not_pos h
    simp only [hz, Nat.cast_zero, zero_div] at hn
    exact (lt_irrefl _ hn)
  have hsmallH : Tendsto (fun n => stableScaleTime α ν (scale n) / (horizon n : ℝ))
      atTop (𝓝 0) := by
    have h := hsmall.div hratio hτ.ne'
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [hpos, eventually_gt_atTop (0 : ℕ)] with n hn hnn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hnn.ne'
    have hHne : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (stableScaleTime α ν (scale n) / (n : ℝ)) /
      ((horizon n : ℝ) / n) = stableScaleTime α ν (scale n) / (horizon n : ℝ)
    field_simp
  have hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, l t - ε ≤ ln n t := by
    intro ε hε
    filter_upwards [uniform_time_restriction lower hratio ε hε] with n hn
    intro t
    have h := (abs_lt.mp (hn t)).1
    dsimp [l, ln, ratio]
    linarith
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, un n t ≤ u t + ε := by
    intro ε hε
    filter_upwards [uniform_time_restriction upper hratio ε hε] with n hn
    intro t
    have h := (abs_lt.mp (hn t)).2
    dsimp [u, un, ratio]
    linarith
  have hp := eventually_variableClosedGridProbability_le_exp_of_stableDomain ν hDOA
    hEscape hd hclock l u hw ln un hl hu hD scale horizon hscale hpos hsmallH
  filter_upwards [hp, hpos, eventually_gt_atTop (0 : ℕ)] with n hn hH hnn
  intro initial
  refine (measure_mono ?_).trans (hn initial)
  intro increment hi j
  have hj : 0 ≤ (j : ℝ) / horizon n ∧ (j : ℝ) / horizon n ≤ 1 := by
    have hHpos : (0 : ℝ) < horizon n := by exact_mod_cast hH
    constructor
    · positivity
    · apply (div_le_one hHpos).2
      exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have htime : ratio n * (Set.projIcc 0 1 zero_le_one ((j : ℝ) / horizon n) : ℝ) =
      (j : ℝ) / n := by
    rw [Set.projIcc_of_mem zero_le_one hj]
    dsimp [ratio]
    have hHne : (horizon n : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
    field_simp
  change ln n _ ≤ _ ∧ _ ≤ un n _
  simpa only [ln, un, htime] using hi j


end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
end
