module

import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.BlockCount
import BranchProc.Analysis.Asymptotics.Scale.Block.Count
import BranchProc.Analysis.Asymptotics.Power.TailIntegral
import BranchProc.Analysis.Asymptotics.RegularVariation.Integral.Basic
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Tail
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.Rate
import BranchProc.Probability.Distributions.Moments.Truncated.TailAsymptotics

open BranchProc

/-!
# Axiom and consequence checks for stable norming scales

This test module declares no public API. Its examples verify scale-time,
block-count, truncated-moment, and norming consequences under slow or regular
variation assumptions.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii
open scoped _root_.Topology

example {α : ℝ} {ν : Measure ℝ} {τ K : ℝ} {a : ℕ → ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (hK : 0 < K)
    (ha : Tendsto a atTop atTop)
    (hL : ∀ᶠ n in atTop,
      0 < stableSlowVariation α ν (a n) ∧ stableSlowVariation α ν (a n) ≤ K)
    (hrate : Tendsto (stableSmallDeviationRate α ν a) atTop (nhds 0)) :
    Tendsto
      (fun n => stableScaleTime α ν (a n) / (n : ℝ) *
        (stableBlockCount α ν τ a n : ℝ))
      atTop (nhds τ⁻¹) :=
  tendsto_stableScaleTime_div_nat_mul_stableBlockCount
    hα hτ hK ha hL hrate

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.tendsto_stableBlockLength_div_stableScaleTime
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.tendsto_stableScaleTime_div_nat_mul_stableBlockCount
#print axioms
  BranchProc.ProbabilityTheory.tendsto_stableSmallDeviationRate_zero_of_slowVariation

example {α : ℝ} {ν : Measure ℝ}
    (hL : Asymptotics.IsSlowlyVaryingAtTop
      (stableSlowVariation α ν)) :
    Asymptotics.IsRegularlyVaryingAtTop (stableScaleTime α ν) α :=
  stableScaleTime_isRegularlyVaryingAtTop hL

#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.mul
#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.inv
#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.exists_potter_upper_bound
#print axioms BranchProc.Asymptotics.isRegularlyVaryingAtTop_rpow_div_of_slowlyVarying
#print axioms BranchProc.ProbabilityTheory.stableScaleTime_isRegularlyVaryingAtTop
#print axioms BranchProc.Asymptotics.IsSlowlyVaryingAtTop.of_tendsto_pos
#print axioms BranchProc.Asymptotics.IsRegularlyVaryingAtTop.tendsto_intervalIntegral_div_mul_of_antitone

example {g : ℝ → ℝ} {β : ℝ}
    (hreg : Asymptotics.IsRegularlyVaryingAtTop g (-β))
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hanti : Antitone g)
    (hg_nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ g t)
    (hg_le_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → g t ≤ 1) :
    Tendsto (fun U : ℝ => (∫ t in (0:ℝ)..U, g t) / (U * g U))
      atTop (nhds (1 / (1 - β))) :=
  hreg.tendsto_intervalIntegral_div_mul_of_antitone hβ₀ hβ₁ hanti
    hg_nonneg hg_le_one

example {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ ⦃x y : ℝ⦄, R ≤ x → x ≤ y →
      y ^ ρ / x ^ ρ ≤ 2 ^ (ρ + ε) * (y / x) ^ (ρ + ε) := by
  apply Asymptotics.IsRegularlyVaryingAtTop.exists_potter_upper_bound
      (Asymptotics.IsRegularlyVaryingAtTop.rpow ρ)
  · refine ⟨0, ?_⟩
    intro x y hx hxy
    exact Real.rpow_le_rpow hx hxy hρ
  · exact hρ
  · exact hε

example {α : ℝ} {ν : Measure ℝ} {b a : ℕ → ℝ} {τ ell : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (hell : 0 < ell)
    (ha : Tendsto a atTop atTop)
    (hL : Tendsto (stableSlowVariation α ν) atTop (nhds ell))
    (hb : IsStableNorming α ν b) :
    Tendsto (fun n => b (stableBlockLength α ν τ a n) / a n)
      atTop (nhds (τ ^ (1 / α))) :=
  tendsto_stableBlockNorming_div_scale_of_slowVariation_limit
    hα hτ hell ha hL hb

#print axioms
  BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.tendsto_stableBlockNorming_div_scale_of_slowVariation_limit

example {α ell : ℝ} {ν : Measure ℝ} {b a : ℕ → ℝ}
    (hα : 0 < α) (hell : 0 < ell)
    (hscale : IsStableMogulskiiScale α ν b a)
    (hL : Tendsto (stableSlowVariation α ν) atTop (nhds ell)) :
    Tendsto (stableSmallDeviationRate α ν a) atTop (nhds 0) :=
  IsStableMogulskiiScale.tendsto_stableSmallDeviationRate_zero_of_slowVariation_limit
    hα hell hscale hL

example {α ell : ℝ} {ν : Measure ℝ} {b a : ℕ → ℝ} {τ : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (hell : 0 < ell)
    (hscale : IsStableMogulskiiScale α ν b a)
    (hL : Tendsto (stableSlowVariation α ν) atTop (nhds ell)) :
    Tendsto (fun n => stableScaleTime α ν (a n) / (n : ℝ) *
      (stableBlockCount α ν τ a n : ℝ)) atTop (nhds τ⁻¹) :=
  tendsto_stableScaleTime_div_nat_mul_stableBlockCount_of_slowVariation_limit
    hα hτ hell hscale hL

#print axioms
  _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.IsStableMogulskiiScale.tendsto_stableSmallDeviationRate_zero_of_slowVariation_limit
#print axioms
  BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.tendsto_stableScaleTime_div_nat_mul_stableBlockCount_of_slowVariation_limit

example (ν : Measure ℝ) [IsProbabilityMeasure ν] {α A B : ℝ}
    (hA : Tendsto
      (fun u : ℝ => u ^ (α - 2) * truncatedSquareTailIntegral ν u)
      atTop (nhds A))
    (hB : Tendsto
      (fun u : ℝ => u ^ α * ν.real {x : ℝ | u < |x|})
      atTop (nhds B)) :
    Tendsto (stableSlowVariation α ν) atTop (nhds (A - B)) :=
  tendsto_stableSlowVariation_of_layercake_and_tail ν hA hB

#print axioms BranchProc.ProbabilityTheory.tendsto_stableSlowVariation_of_layercake_and_tail


example (ν : Measure ℝ) [IsProbabilityMeasure ν] {α B : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hB : 0 < B)
    (hTail : Tendsto
      (fun u : ℝ => u ^ α * ν.real {x : ℝ | u < |x|})
      atTop (nhds B)) :
    Tendsto (fun u : ℝ => u ^ (α - 2) * truncatedSecondMoment ν u) atTop
      (nhds (α * B / (2 - α))) :=
  tendsto_truncatedSecondMoment_scale_of_twoSidedTail ν hα₀ hα₂ hB hTail

example (ν : Measure ℝ) [IsProbabilityMeasure ν] {α B : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hB : 0 < B)
    (hTail : Tendsto
      (fun u : ℝ => u ^ α * ν.real {x : ℝ | u < |x|})
      atTop (nhds B)) :
    Tendsto (stableSlowVariation α ν) atTop (nhds (α * B / (2 - α))) :=
  tendsto_stableSlowVariation_of_twoSidedTail ν hα₀ hα₂ hB hTail

#print axioms BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_scale_of_layercake_and_tail
#print axioms BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_scale_of_twoSidedTail
#print axioms BranchProc.ProbabilityTheory.tendsto_stableSlowVariation_of_twoSidedTail
#print axioms BranchProc.Asymptotics.tendsto_rpow_mul_intervalIntegral_of_tendsto_rpow_mul

example (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hTail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α)) :
    Tendsto (fun u : ℝ => truncatedSecondMoment ν u /
      (u ^ 2 * ν.real {x : ℝ | u < |x|})) atTop (nhds (α / (2 - α))) :=
  tendsto_truncatedSecondMoment_div_tail_of_regularlyVarying ν hα₀ hα₂ hTail

example (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hTail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α)) :
    Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν) :=
  stableSlowVariation_isSlowlyVarying_of_regularlyVaryingTail hα₀ hα₂ hTail

#print axioms BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_div_tail_of_regularlyVarying
#print axioms BranchProc.ProbabilityTheory.stableSlowVariation_isSlowlyVarying_of_regularlyVaryingTail

example {blockLength : ℕ → ℕ}
    (hpos : ∀ᶠ n in atTop, 0 < blockLength n)
    (hscale : Tendsto (fun n => (blockLength n : ℝ) / n)
      atTop (nhds 0)) :
    Tendsto
      (fun n =>
        ((Asymptotics.blockCount blockLength n * blockLength n : ℕ) : ℝ) / n)
      atTop (nhds 1) :=
  Asymptotics.tendsto_blockCount_mul_blockLength_div_nat hpos hscale

#print axioms BranchProc.Asymptotics.tendsto_blockCount_mul_blockLength_div_nat
