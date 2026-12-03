module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Affine
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Affine
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Normalization
public import BranchProc.Combinatorics.UlamHarris.Order
public import Mathlib.Tactic.NormNum

open BranchProc

@[expose] public section

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk _root_.MeasureTheory
open scoped _root_.ENNReal

namespace BranchingProcessTest.AffineSelectedProcess

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

private def absentField : RootIndexed.StepField (Fin 1) ℕ ℝ := fun _ _ _ => none

-- Empty populations retain the zero endpoint convention. The missing indicator
-- cannot be discarded: with b = 3 the putative affine endpoint would be 3.
example : RootIndexed.selectedPopulationEndpointWithParameter 1 1 1
    ((fun _ => (0 : ℝ)), absentField) = 0 := by
  have hpop : RootIndexed.selectedPopulationWithParameter 1 1 1
      ((fun _ => (0 : ℝ)), absentField) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hc := RootIndexed.selectedPopulationTotalized_succ_subset 1 Finset.univ
      (fun _ : Fin 1 => (0 : ℝ)) id id 0 absentField hp
    simp only [Population.childrenAtGeneration, Set.mem_ofPred_eq] at hc
    cases hlast : p.2.getLast? <;> simp [hlast, absentField, survive] at hc
  simp [RootIndexed.selectedPopulationEndpointWithParameter, hpop]


-- The affine displacement identity requires a surviving path: absent edges
-- are zero-defaulted and do not acquire the constant increment 3.
example : displaceWith (fun x : ℝ => 2 * x + 3)
    (absentField ⟨0, by decide⟩) [] [0] = 0 := by
  simp [displaceWith_cons, displaceWith_nil, absentField, Step.map, value']

-- No moment or normalization hypotheses are needed for the actual full
-- trajectory-law connection, including the initial-generation root scaling.
example (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] :
    (finiteRootStepFieldLaw (μ.map (Step.map (fun x => 2 * x - 6))) 1).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun _ => (8 : ℝ)), field)) =
      (finiteRootStepFieldLaw μ 1).map (fun field n =>
        if (RootIndexed.selectedPopulationWithParameter 1 3 n ((fun _ => (4 : ℝ)), field)).Nonempty
        then 2 * RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun _ => (4 : ℝ)), field) + (n : ℝ) * (-6)
        else 0) := by
  simpa only [sub_eq_add_neg, show (2 : ℝ) * 4 = 8 by norm_num] using
    RootIndexed.endpointTrajectoryLaw_affine 1 3 μ (fun _ => 4) 2 (-6) (by norm_num)

-- The only present child need not occupy slot zero. This law is not
-- boundary-normalized: the general affine transport requires no such condition.
private def secondSlotStep : Step ℕ ℝ := fun i => if i = 1 then some (-2) else none

private theorem secondSlot_leftFinite : secondSlotStep.IsLeftLocallyFinite := by
  intro a
  apply (Set.finite_singleton (1 : ℕ)).subset
  intro i hi
  have hs : i = 1 := by simpa [secondSlotStep, survive] using hi.1
  exact Set.mem_singleton_iff.mpr hs

private theorem secondSlot_ae_leftFinite :
    ∀ᵐ ξ ∂Measure.dirac secondSlotStep, ξ.IsLeftLocallyFinite := by
  filter_upwards [ae_eq_dirac (id : Step ℕ ℝ → Step ℕ ℝ)] with ξ hξ
  change ξ = secondSlotStep at hξ
  simpa only [hξ] using secondSlot_leftFinite

private theorem secondSlot_nonempty : (Measure.dirac secondSlotStep) nonemptySupport = 1 :=
  Measure.dirac_apply_of_mem ⟨1, -2, by simp [secondSlotStep]⟩

-- The same probability-one event supports every initial vector, at every
-- generation; in particular the initial size may exceed selection capacity.
example : ∀ᵐ field ∂finiteRootStepFieldLaw (Measure.dirac secondSlotStep) 3,
    ∀ (initial : Fin 3 → ℝ) n,
      (RootIndexed.selectedPopulationTotalized 1 Finset.univ initial id id n field).Nonempty :=
  RootIndexed.selectedPopulationTotalized_ae_nonempty
    (Measure.dirac secondSlotStep) secondSlot_ae_leftFinite secondSlot_nonempty
    1 (by decide) Finset.univ (by simp)

-- Linear drift is retained without an extinction indicator on this genuine
-- nonempty process, despite missing slot zero and an under-capacity initial state.
example :
    (finiteRootStepFieldLaw ((Measure.dirac secondSlotStep).map
        (Step.map (fun x => 2 * x - 6))) 1).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun _ => (8 : ℝ)), field)) =
      (finiteRootStepFieldLaw (Measure.dirac secondSlotStep) 1).map
        (fun field n => 2 * RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun _ => (4 : ℝ)), field) + (n : ℝ) * (-6)) := by
  simpa only [sub_eq_add_neg, show (2 : ℝ) * 4 = 8 by norm_num] using
    RootIndexed.endpointTrajectoryLaw_affine_of_nonempty 1 3 (by decide) (by decide)
      (Measure.dirac secondSlotStep) secondSlot_ae_leftFinite secondSlot_nonempty
      (fun _ => 4) 2 (-6) (by norm_num)

example : ∀ᵐ field ∂finiteRootStepFieldLaw (Measure.dirac secondSlotStep) 1,
    ∀ (initial : Fin 1 → ℝ) (a b : ℝ), 0 < a → ∀ n,
      RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun r => a * initial r), fun r => (field r).map (fun x => a * x + b)) =
        a * RootIndexed.selectedPopulationEndpointWithParameter 1 3 n (initial, field) + (n : ℝ) * b :=
  RootIndexed.selectedPopulationEndpointWithParameter_ae_affine 1 3 (by decide) (by decide)
    (Measure.dirac secondSlotStep) secondSlot_ae_leftFinite secondSlot_nonempty

-- Re-observation retains the raw law and the complete ordering, even for a
-- zero slope; no probability normalization or reproduction hypothesis is used.
example (L : StepLaw ℕ ℕ ℝ) : (L.affine 0 7 (by norm_num)).sorted = L.sorted :=
  L.affine_sorted 0 7 (by norm_num)

example (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hfirst : HasLeftmostFirstMoment L) (a b : ℝ) (ha : 0 ≤ a) :
    HasLeftmostFirstMoment (L.affine a b ha) :=
  L.affine_hasLeftmostFirstMoment hfirst a b ha

-- An absent slot remains zero; it must not be replaced by the shift 7.
example (L : StepLaw ℕ ℕ ℝ) (ξ : Step ℕ ℝ) (h : L.ordering ξ 0 = none) :
    (L.affine 2 7 (by norm_num)).displacement 0 ξ = 0 := by
  simp [StepLaw.displacement, StepLaw.affine, Step.potentialValue', Step.potentialAt?, h]

-- The normalized complete path really comes from the original raw law, not
-- from the first N unsorted slots or an assumed samplewise address permutation.
example (m N : ℕ) (hm : 0 < m) (hcapacity : m ≤ N)
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite)
    (hnonempty : L.raw nonemptySupport = 1) (initial : Fin m → ℝ)
    (beta v : ℝ) (hbeta : 0 < beta) :
    (finiteRootStepFieldLaw (L.sorted.map (Step.map (fun x => beta * x + (-beta * v)))) m).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter m N n
          ((fun r => beta * initial r), field)) =
      (finiteRootStepFieldLaw L.raw m).map (fun field n =>
        beta * RootIndexed.selectedPopulationEndpointWithParameter m N n
          (initial, field) + (n : ℝ) * (-beta * v)) :=
  RootIndexed.endpointTrajectoryLaw_affine_sorted m N hm hcapacity L hfinite hnonempty
    initial beta (-beta * v) hbeta

-- A single finite positive Laplace quantity normalizes the increment law;
-- there is no input ψ(beta) = 0, differentiation or neighboring moment.
example (μ : Measure (Step ℕ ℝ)) (beta : ℝ)
    (hpos : 0 < ∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ)
    (hfinite : (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ) ≠ ∞) :
    HasBoundaryNormalization (realPotential.affine beta
      (Real.log (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ).toReal)) μ :=
  hasBoundaryNormalization_affine_logLaplace realPotential μ beta hpos hfinite

#print axioms BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr_key
#print axioms BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr_value
#print axioms BranchProc.Combinatorics.Branching.displaceWith_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.position_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_map
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationEndpointWithParameter_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.endpointTrajectoryLaw_affine

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_ae_nonempty
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationEndpointWithParameter_ae_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.endpointTrajectoryLaw_affine_of_nonempty

#print axioms BranchProc.Combinatorics.Branching.Potential.affine
#print axioms BranchProc.Combinatorics.Branching.Potential.affine_apply
#print axioms BranchProc.Combinatorics.Branching.Step.IsOrderedBy.affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_sorted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_sortedPotentialImage
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_leftmostPositivePart_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_hasLeftmostFirstMoment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.sorted_ae_isLeftLocallyFinite
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.endpointTrajectoryLaw_affine_sorted

#print axioms BranchProc.Combinatorics.Branching.realizedPotentialWeight_affine
#print axioms BranchProc.Combinatorics.Branching.totalPotentialWeight_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.hasBoundaryNormalization_affine_logLaplace

end BranchingProcessTest.AffineSelectedProcess
