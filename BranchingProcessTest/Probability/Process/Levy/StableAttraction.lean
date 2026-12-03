/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.PathLaw
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.ShortTime

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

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

-- This is the algebra needed for the window union: O(1/δ) windows times
-- (Cδ)² tends to zero. It does not replace δ by δₙ inside an eventual
-- probability estimate whose horizon cutoff depends on the fixed δ.
example {C K : ℝ} (hC : 0 ≤ C) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hlim : Tendsto δ atTop (nhds 0)) (count : ℕ → ℕ)
    (hcount : ∀ᶠ k in atTop, (count k : ℝ) ≤ K / δ k) :
    Tendsto (fun k => (count k : ℝ≥0∞) * ENNReal.ofReal (C * δ k) ^ 2)
      atTop (nhds 0) := by
  have hbound : ∀ᶠ k in atTop,
      (count k : ℝ) * (C * δ k) ^ 2 ≤ K * C ^ 2 * δ k := by
    filter_upwards [hcount] with k hk
    have hh : (count k : ℝ) * δ k ≤ K := (le_div_iff₀ (hδ k)).mp hk
    calc
      _ = ((count k : ℝ) * δ k) * C ^ 2 * δ k := by ring
      _ ≤ K * C ^ 2 * δ k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (sq_nonneg C)) (hδ k).le
  have hr : Tendsto (fun k => (count k : ℝ) * (C * δ k) ^ 2) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound
    simpa only [mul_zero] using hlim.const_mul (K * C ^ 2)
  have heq (k : ℕ) :
      (count k : ℝ≥0∞) * ENNReal.ofReal (C * δ k) ^ 2 =
        ENNReal.ofReal ((count k : ℝ) * (C * δ k) ^ 2) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (mul_nonneg hC (hδ k).le)]
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  simpa only [Function.comp_def, heq, ENNReal.ofReal_zero] using hh

-- Index one is covered with the original sine condition on the original
-- normalization, and no moment or extra regular-variation premise.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    (hμ : IsAlphaStable 1 (μ : Measure ℝ)) {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hcenter : RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered (ν : Measure ℝ) B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
        (d : ℝ) ≤ δ * n →
          P {ω | ∃ t ∈ Set.Icc s (s + d), ε * B n < ‖X t ω - X s ω‖} ≤
            ENNReal.ofReal (C * δ) :=
  h.exists_shortMaximum_constants_of_attraction ν μ hν hμ hDOA (by norm_num)
    (fun _ => hcenter) hε

#print axioms BranchProc.ProbabilityTheory.Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_times
#print axioms BranchProc.ProbabilityTheory.HasStationaryIncrements.tendstoInMeasure_smul_increment_of_bounded_duration
#print axioms BranchProc.ProbabilityTheory.HasStationaryIncrements.tendstoInDistribution_smul_eval_add_of_bounded_duration
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.tendstoInDistribution_normalized_eval_mul_nat_of_stable_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_normalizedPathLaw_of_stable_attraction_of_tight

#print axioms BranchProc.ProbabilityTheory.HasStationaryIncrements.eventually_uniform_measure_smul_increment_le
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_eventually_shortBlock_bound_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortIncrement_bound_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortMaximum_bound_of_attraction

#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_shortBlock_constants_of_attraction
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_localOscillation_constants_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortIncrement_constants_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortMaximum_constants_of_attraction
