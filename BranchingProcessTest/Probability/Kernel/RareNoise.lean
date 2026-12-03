module

public import BranchProc.Probability.Kernel.Survival.Return.NoiseRestriction

open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel _root_.MeasureTheory
open _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal

@[expose] public section

-- The observations may have different marginals and arbitrary dependence.
example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → E} {ν : ℕ → Measure E}
    (I : Finset ℕ) (hX : ∀ i ∈ I, HasLaw (X i) (ν i) P)
    (bad : ℕ → Set E) (hb : ∀ i ∈ I, MeasurableSet (bad i)) (A : Set Ω) :
    P.real A - ∑ i ∈ I, (ν i).real (bad i) ≤
      P.real (A ∩ {ω | ∀ i ∈ I, X i ω ∉ bad i}) :=
  measureReal_sub_sum_le_inter_all_of_hasLaw I hX bad hb A

-- No measurable-singleton instance on S: target measurability suffices.
-- Rejection can depend on exactly the same noise that drives the state.
example {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : S → E → Option S) (hs : Measurable (Function.uncurry step))
    (accepted : Set E) (ha : MeasurableSet accepted)
    (m : ℕ) (x : S) (target : Set S) (ht : MeasurableSet target) :
    ((ofPartialStep ν step hs ^ m) x target).toReal - m * ν.real acceptedᶜ ≤
      ((ofPartialStep ν (restrictNoise step accepted)
        (measurable_restrictNoise step hs ha) ^ m) x target).toReal :=
  pow_apply_restrictNoise_ge_sub_error ν step hs accepted ha m x target ht

-- The full-horizon statement has no square scale or moment hypothesis.
-- accepted n is unchanged across every shorter block and every total horizon.
example {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : ℕ → S → E → Option S) (hs : ∀ n, Measurable (Function.uncurry (step n)))
    (core : ℕ → Set S) (hc : ∀ n, MeasurableSet (core n))
    (accepted : ℕ → Set E) (ha : ∀ n, MeasurableSet (accepted n))
    {length : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (he : Tendsto (fun n => (length n : ℝ) * ν.real (accepted n)ᶜ) atTop (𝓝 0))
    (hlen : ∀ᶠ n in atTop, 0 < length n)
    (hr : ∀ᶠ n in atTop, ∀ x : core n,
      p ≤ (returnKernel (ofPartialStep ν (step n) (hs n))
        (core n) (hc n) (length n) x Set.univ).toReal) :
    ∀ᶠ n in atTop, ∀ total : ℕ, ∀ x : core n,
      ENNReal.ofReal (p / 2) ^ (total / length n + 1) ≤
        iidSequenceLaw ν {ω | SurvivesPrefix (step n) total (x : S) ω ∧
          ∀ j < total, ω j ∈ accepted n} :=
  eventually_pow_le_survival_restrictNoise_of_error_tendsto ν step hs core hc
    accepted ha hp he hlen hr

-- Zero horizon remains valid even when every noise value is rejected.
example {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : S → E → Option S) (hs : Measurable (Function.uncurry step))
    (x : S) (target : Set S) (ht : MeasurableSet target) :
    ((ofPartialStep ν step hs ^ 0) x target).toReal ≤
      ((ofPartialStep ν (restrictNoise step ∅)
        (measurable_restrictNoise step hs MeasurableSet.empty) ^ 0) x target).toReal := by
  simpa using pow_apply_restrictNoise_ge_sub_error ν step hs ∅ MeasurableSet.empty
    0 x target ht

#print axioms BranchProc.ProbabilityTheory.measureReal_exists_mem_finset_le_of_hasLaw
#print axioms BranchProc.ProbabilityTheory.measureReal_sub_sum_le_inter_all_of_hasLaw
#print axioms BranchProc.MeasureTheory.HasVanishingQuadraticTail.tendsto_nat_mul_tail
#print axioms BranchProc.ProbabilityTheory.Kernel.pow_apply_restrictNoise_ge_sub_error
#print axioms BranchProc.ProbabilityTheory.Kernel.eventually_pow_restrictNoise_ge_sub
#print axioms BranchProc.ProbabilityTheory.Kernel.eventually_pow_le_survival_restrictNoise_of_error_tendsto
#print axioms BranchProc.ProbabilityTheory.Kernel.ofPartialStep_apply
#print axioms BranchProc.ProbabilityTheory.Kernel.lintegral_ofPartialStep
#print axioms BranchProc.ProbabilityTheory.Kernel.pow_apply_univ_ofPartialStep
#print axioms BranchProc.ProbabilityTheory.Kernel.pow_apply_univ_ofPartialStep_eq_iidSequenceLaw
#print axioms BranchProc.ProbabilityTheory.Kernel.pow_apply_ofPartialStep
#print axioms BranchProc.ProbabilityTheory.Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw
