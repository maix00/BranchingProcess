module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.PositiveInitialExponent

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Speed
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Spine

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Filter _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open scoped _root_.Topology

-- Public contract regression: the speed formula accepts the original weak
-- reproductive tail and leftmost first moment. No finite cross weight or
-- logarithmic square moment or separate supercriticality assumption is supplied,
-- including after offspring ordering.
example (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {σ : ℝ} (hσ : 0 < σ)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (σ ^ 2)) :
    ∃ speed : ℕ → ℝ,
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * speed N) atTop
        (𝓝 ((Real.pi ^ 2 / 2) * σ ^ 2)) := by
  obtain ⟨speed, _, hlimit⟩ := exists_speed_with_logSq_limit L
    hnonempty hboundary htail hfirst hσ hspine
  exact ⟨speed, hlimit⟩

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_tiltedFamilyChildLaw_otherWeight
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.HasFiniteCrossWeight.hasSpinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.tiltedMarkedPotentialLaw_totalWeight_sortedPotentialImage
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.tiltedPotentialLaw_sortedPotentialImage
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.sortedPotentialImage_hasSpinalWeightTail_iff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.eventually_countableRootEndpointMinimum_ge_le_polynomial_of_spinalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.eventually_countableRootEndpointMinimum_ge_le_polynomial_of_initialExponent
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.eventually_logSq_mul_speed_lt_of_firstMoment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_logSq_limit
