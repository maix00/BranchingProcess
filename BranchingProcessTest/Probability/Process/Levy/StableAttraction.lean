/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

import Probability.Process.Levy.DomainOfAttraction.PathLaw
import Probability.Process.Levy.DomainOfAttraction.ShortTime

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

/-!
The bounded-gap result also applies to random affine paths with a nonzero
random initial state and perfectly correlated increments. No moment assumption
on their common slope, and no independent-increment hypothesis, is available.
The real-time attraction entry and its conditional path-law corollary have
separate axiom reports; the latter keeps actual J₁ tightness explicit.
The open/closed boundary counterexample is retained in
`BranchingProcessTest/Skorokhod/Convergence/Corridor.lean`.
-/

example (P : Measure ℝ) [IsFiniteMeasure P]
    (starts durations : ℕ → ℝ≥0) (hgap : ∀ n, durations n ≤ 1)
    {factors : ℕ → ℝ} (hfactors : Tendsto factors atTop (nhds 0)) :
    TendstoInMeasure P (fun n ω => factors n *
      ((ω + ((starts n + durations n : ℝ≥0) : ℝ) * ω) -
        (ω + (starts n : ℝ) * ω))) atTop (fun _ => 0) := by
  let X : ℝ≥0 → ℝ → ℝ := fun t ω => ω + (t : ℝ) * ω
  have hstationary : HasStationaryIncrements X P := by
    intro s t
    apply IdentDistrib.of_ae_eq (by dsimp [X]; fun_prop)
    filter_upwards [] with ω
    simp only [X, NNReal.coe_add, NNReal.coe_zero]
    ring
  have hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
    filter_upwards [] with ω
    exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).isCadlag
  exact hstationary.tendstoInMeasure_smul_increment_of_bounded_duration hcadlag
    (fun t => by dsimp [X]; fun_prop) starts durations
    (Eventually.of_forall hgap) hfactors

#print axioms ProbabilityTheory.Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_times
#print axioms ProbabilityTheory.HasStationaryIncrements.tendstoInMeasure_smul_increment_of_bounded_duration
#print axioms ProbabilityTheory.HasStationaryIncrements.tendstoInDistribution_smul_eval_add_of_bounded_duration
#print axioms ProbabilityTheory.IsLevyProcess.tendstoInDistribution_normalized_eval_mul_nat_of_stable_attraction
#print axioms ProbabilityTheory.IsLevyProcess.tendsto_normalizedPathLaw_of_stable_attraction_of_tight

#print axioms ProbabilityTheory.HasStationaryIncrements.eventually_uniform_measure_smul_increment_le
#print axioms ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_eventually_shortBlock_bound_of_attraction
#print axioms ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortIncrement_bound_of_attraction
#print axioms ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortMaximum_bound_of_attraction
