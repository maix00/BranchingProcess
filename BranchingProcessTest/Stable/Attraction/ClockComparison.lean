module
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Comparison
import BranchProc.Probability.Distributions.Stable.Domain.SelfAttraction
import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.SlowVariation
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped Topology

/-!
These checks distinguish a tail asymptotic inverse from an infimum of all exact
positive roots. The piecewise clock below equals x above 1, but its smallest
positive roots tend to zero. It is a counterexample to inferring divergence
from tail regular variation alone, not a claim about a stable law or a BRW.
-/

namespace BranchingProcessTest
private noncomputable def twoBranchClock (x : ℝ) : ℝ := if x ≤ 1 then x⁻¹ else x

-- Even a clock equal to x on the entire tail can have small exact roots.
example : BranchProc.Asymptotics.IsRegularlyVaryingAtTop twoBranchClock 1 := by
  apply (BranchProc.Asymptotics.IsRegularlyVaryingAtTop.rpow 1).congr
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [twoBranchClock, not_le.mpr hx]

private theorem small_root (n : ℕ) :
    0 < ((n : ℝ) + 2)⁻¹ ∧ twoBranchClock (((n : ℝ) + 2)⁻¹) = (n : ℝ) + 2 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp : 0 < (n : ℝ) + 2 := by positivity
  refine ⟨inv_pos.mpr hp, ?_⟩
  rw [twoBranchClock, ite_eq_left (inv_le_one_of_one_le₀ hn), inv_inv]

example : Tendsto (fun n : ℕ => sInf {x : ℝ | 0 < x ∧ twoBranchClock x = (n : ℝ) + 2})
    atTop (𝓝 0) := by
  have hbound (n : ℕ) : BddBelow {x : ℝ | 0 < x ∧ twoBranchClock x = (n : ℝ) + 2} :=
    ⟨0, fun x hx => hx.1.le⟩
  have hnon (n : ℕ) : ({x : ℝ | 0 < x ∧ twoBranchClock x = (n : ℝ) + 2}).Nonempty :=
    ⟨_, small_root n⟩
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  apply squeeze_zero (fun n => le_csInf (hnon n) (fun x hx => hx.1.le))
    (fun n => csInf_le (hbound n) (small_root n)) hu
end BranchingProcessTest

-- Neither common clock constant is silently set to one.
#check BranchProc.ProbabilityTheory.clock_ratio_of_common_norming (α := 1) (b := 3) (c := 2)

#print axioms BranchProc.ProbabilityTheory.strictStable_normalized_sum_law
#print axioms BranchProc.ProbabilityTheory.strictStable_self_attraction
#print axioms BranchProc.ProbabilityTheory.clock_ratio_of_scale_ratio
#print axioms BranchProc.ProbabilityTheory.clock_ratio_of_common_norming

#print axioms BranchProc.ProbabilityTheory.stableClock_exists_asymptotic_normalizer

-- A strictly stable limiting law has its own diverging unit-clock norming;
-- this does not assert attraction of a different increment law along it.
example {α : ℝ} {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (h : BranchProc.ProbabilityTheory.IsStrictlyAlphaStable α μ) :
    ∃ B : ℕ → ℝ, Tendsto B atTop atTop ∧
      Tendsto (fun n => BranchProc.ProbabilityTheory.stableScaleTime α μ (B n)/(n : ℝ))
        atTop (𝓝 1) := by
  have hself := BranchProc.ProbabilityTheory.strictStable_self_attraction h
  have hs := hself.isSlowlyVarying_stableSlowVariation_of_strictStable h
  obtain ⟨B,hB,hclock,_⟩ :=
    BranchProc.ProbabilityTheory.stableClock_exists_asymptotic_normalizer h.1 h.2.1 hs
  exact ⟨B,hB,hclock⟩
