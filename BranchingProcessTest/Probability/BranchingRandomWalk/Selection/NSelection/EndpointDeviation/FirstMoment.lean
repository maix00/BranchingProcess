module

public import BranchProc.MeasureTheory.Integral.Convergence.ExceptionalEvent
public import BranchProc.Probability.MeasureTheory.Convergence.FirstMoment.FromTails

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Basic
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.L2Limit
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Speed

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Filter _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open scoped _root_.Topology _root_.ENNReal

-- Full-capacity contract: the polynomial bound takes no leftmost-child
-- moment, supercriticality, finite cross weight or logarithmic square moment.
example (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1) (htail : HasSpinalWeightTail realPotential μ)
    {σ t ζ : ℝ} (hσ : 0 < σ)
    (hc : IsCenteredSecondMoment (tiltedPotentialLaw realPotential (-1) μ) (σ ^ 2))
    (ht : 0 < t) (hgap : -1 + (Real.pi ^ 2 / 2) * σ ^ 2 * t < ζ)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    let I n := RootIndexed.addressLinearOrder (Fin (N n)) ℕ
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n in atTop,
      (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field | ζ * Real.log (N n : ℝ) ≤
        @countableRootEndpointMinimum (N n) (N n) (H n) (I n) field} ≤
        ENNReal.ofReal (Real.exp (-p * Real.log (N n : ℝ))) :=
  eventually_countableRootEndpointMinimum_ge_le_polynomial_of_fullCapacity
    hN μ hb hne htail hσ hc ht hH hgap

-- Boundary exponent a=1 is included in the first-moment theorem; only
-- the positive first moment of the ordered leftmost child is supplied.
example (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hne : L.raw nonemptySupport = 1)
    (hb : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw) (hfirst : HasLeftmostFirstMoment L)
    {σ t : ℝ} (hσ : 0 < σ)
    (hc : IsCenteredSecondMoment (tiltedPotentialLaw realPotential (-1)
      L.sortedPotentialImage) (σ ^ 2)) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
    let m n := ⌊(N n : ℝ) ^ (1 : ℝ)⌋₊
    Tendsto (fun n => eLpNorm (fun field =>
      @countableRootEndpointMinimum (m n) (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin (m n)) ℕ) field / Real.log (N n : ℝ) -
        (-1 + (Real.pi ^ 2 / 2) * σ ^ 2 * t)) 1 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail
    L hne hb htail hfirst hσ hc (a := 1) zero_le_one le_rfl ht hN hH

-- The unified public entry includes a=0, without supercriticality supplied
-- separately, positive exponential leftmost moments, cross weights or a
-- fourth moment. This is an endpoint L1 limit, not a uniform path limit.
example (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hne : L.raw nonemptySupport = 1)
    (hb : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw) (hfirst : HasLeftmostFirstMoment L)
    {σ t : ℝ} (hσ : 0 < σ)
    (hc : IsCenteredSecondMoment (tiltedPotentialLaw realPotential (-1)
      L.sortedPotentialImage) (σ ^ 2)) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
    let m n := ⌊(N n : ℝ) ^ (0 : ℝ)⌋₊
    Tendsto (fun n => eLpNorm (fun field =>
      @countableRootEndpointMinimum (m n) (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin (m n)) ℕ) field / Real.log (N n : ℝ) -
        (-0 + (Real.pi ^ 2 / 2) * σ ^ 2 * t)) 1 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail
    L hne hb htail hfirst hσ hc (a := 0) le_rfl zero_le_one ht hN hH

#print axioms BranchProc.ProbabilityTheory.tendsto_eLpNorm_one_div_sub_of_lower_tails_and_upper_mean
#print axioms BranchProc.MeasureTheory.tendsto_setIntegral_div_of_polynomial_second_moment_and_exponential_probability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.eventually_countableRootEndpointMinimum_ge_le_polynomial_of_fullCapacity
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_integral_countableRootEndpointMinimum_div_of_spinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_two_countableRootEndpointMinimum_div_sub_of_fullCapacity
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_logSq_limit

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.eventually_countableRootEndpointMinimum_ge_le_polynomial_of_positiveExponent
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.eventually_countableRootEndpointMinimum_abs_div_sub_le_polynomial_of_spinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendstoInMeasure_countableRootEndpointMinimum_div_of_spinalWeightTail

#print axioms BranchProc.ProbabilityTheory.one_lt_lintegral_exp_of_centered_not_ae_zero
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.isSupercritical_of_centered_nonzero_spine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.eventually_countableRootEndpointMean_sub_horizon_le_of_spinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_one_singleRootEndpointMinimum_div_sub_of_spinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_integral_singleRootEndpointMinimum_div_of_spinalWeightTail

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.isSupercritical_of_centered_positive_spineSecondMoment

-- Only a.e. measurability and the first exponential budget are used here;
-- no second or fourth moment of X is a premise.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ) {N : ℕ} (hN : 1 ≤ N)
    (he : (∫⁻ ω, ENNReal.ofReal (Real.exp (-X ω)) ∂μ) ≤ N) :
    Integrable (fun ω => max (-X ω) 0) μ ∧
      (∫ ω, max (-X ω) 0 ∂μ) ≤ Real.log N+1 := by
  apply integrable_max_neg_and_integral_le_log_of_lintegral_exp_neg_le μ X hX
    (by exact_mod_cast hN)
  simpa using he

#print axioms BranchProc.ProbabilityTheory.integrable_max_neg_and_integral_le_log_of_lintegral_exp_neg_le
#print axioms BranchProc.ProbabilityTheory.integrable_pow_four_max_neg_of_lintegral_exp_neg_le
