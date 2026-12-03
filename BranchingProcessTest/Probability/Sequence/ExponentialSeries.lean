module

public import BranchProc.Probability.Sequence.ExponentialSeries

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Filter
open scoped _root_.Topology
namespace ExponentialSeriesExamples

-- All amplitudes may be the very same random variable. Independence of
-- amplitudes is deliberately absent, and no first moment of Z is assumed.
lemma repeated_amplitude_summable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hlog : Integrable (fun ω => max (Real.log |Z ω|) 0) μ) :
    ∀ᵐ ω ∂μ, Summable (fun n : ℕ => Real.exp (-(n : ℝ)) * Z ω) := by
  apply ae_summable_exp_mul_of_negative_slope_of_integrable_logPlus
    (a := -1) (by norm_num) (Y := fun _ => Z) (S := fun n _ => -(n : ℝ)) _
    (fun _ => IdentDistrib.refl hZ) hlog
  exact ae_of_all _ (fun _ => tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [hnR]))

-- Zero drift does not suffice for the total-family-weight series bound.
lemma zero_drift_series_not_summable :
    ¬Summable (fun n : ℕ => Real.exp ((0 : ℝ) * n) * 1) := by
  simpa [mul_comm] using (Real.summable_exp_nat_mul_iff (a := 0)).not.mpr (by norm_num)

-- But conserved unit density is UI with zero selected log weight. This is
-- the scalar degeneracy witness, not an asserted construction of a BRW law.
lemma conserved_density_ui_zero_log
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    UniformIntegrable (fun _n : ℕ => fun _ω : Ω => (1 : ℝ)) 1 μ ∧
      (∫ _ω : Ω, Real.log 1 ∂μ) = 0 := by
  refine ⟨uniformIntegrable_const (by norm_num) (by norm_num)
    (memLp_one_iff_integrable.mpr (integrable_const _)), ?_⟩
  simp

end ExponentialSeriesExamples

#print axioms BranchProc.Asymptotics.summable_exp_mul_of_slope_gap
#print axioms BranchProc.ProbabilityTheory.ae_eventually_abs_le_mul_nat_of_identDistrib
#print axioms BranchProc.ProbabilityTheory.ae_eventually_abs_le_exp_mul_nat_of_integrable_logPlus
#print axioms BranchProc.ProbabilityTheory.ae_summable_exp_mul_of_negative_slope_of_integrable_logPlus
#print axioms BranchProc.ProbabilityTheory.ae_summable_exp_sum_mul_of_negative_mean
#print axioms ExponentialSeriesExamples.repeated_amplitude_summable
#print axioms ExponentialSeriesExamples.zero_drift_series_not_summable
#print axioms ExponentialSeriesExamples.conserved_density_ui_zero_log
