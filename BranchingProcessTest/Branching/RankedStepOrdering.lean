module

public import BranchProc.MeasureTheory.Selection.NSelection.Enumeration

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Law
public import Mathlib.Tactic.Linarith

open BranchProc

@[expose] public section

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.MeasureTheory

namespace BranchingProcessTest.RankedStepOrdering

-- Infinite coincident marks: the key uses the old natural slot to break ties.
-- This valid domain is strictly more general than finite exponential weight.
private def constantStep : Step ℕ ℝ := fun _ => some 7

private theorem constantStep_lowerFinite :
    IsLowerFiniteBy (constantStep.potentialValue' realPotential) (support constantStep) := by
  intro p _
  have heq : {q | q ∈ support constantStep ∧
      valueKey (constantStep.potentialValue' realPotential) q ≤
        valueKey (constantStep.potentialValue' realPotential) p} = Set.Iic p := by
    ext q
    simp [constantStep, support, survive, Step.potentialValue', Step.potentialAt?,
      realPotential, valueKey, Prod.Lex.le_iff]
  rw [heq]
  exact Set.finite_Iic p

example (n : ℕ) : constantStep.ranked realPotential n = some 7 := by
  apply (Step.ranked_eq_some_iff _ _ _ _).2
  refine ⟨n, constantStep_lowerFinite, rfl, ?_⟩
  have heq : {q | q ∈ support constantStep ∧
      valueKey (constantStep.potentialValue' realPotential) q <
        valueKey (constantStep.potentialValue' realPotential) n} =
        (↑(Finset.range n) : Set ℕ) := by
    ext q
    simp [constantStep, support, survive, Step.potentialValue', Step.potentialAt?,
      realPotential, valueKey, Prod.Lex.lt_iff]
  rw [heq, Set.ncard_coe_finset, Finset.card_range]

-- The formerly impossible decreasing configuration is sent to the empty step.
private def descendingStep : Step ℕ ℝ := fun n => some (-(n : ℝ))

private theorem descendingStep_not_lowerFinite :
    ¬IsLowerFiniteBy (descendingStep.potentialValue' realPotential) (support descendingStep) := by
  intro hg
  let a : ℝ := value' ((descendingStep.ranked realPotential).map realPotential) 0
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  obtain ⟨j, hj, _⟩ := Step.ranked_covers realPotential descendingStep hg
    (show descendingStep n = some (-(n : ℝ)) from rfl)
  have hs : survive ((descendingStep.ranked realPotential).map realPotential) j := by
    simp [Step.map, hj.2, survive]
  have hm := orderedSteps_value_mono _ (Step.ranked_isOrderedBy realPotential descendingStep)
    (Nat.zero_le j) hs
  have hr : value' ((descendingStep.ranked realPotential).map realPotential) j = -(n : ℝ) := by
    change ((descendingStep.ranked realPotential j).map realPotential).getD 0 = _
    rw [hj.2]
    rfl
  rw [hr] at hm
  have ha : a ≤ -(n : ℝ) := hm
  linarith

example (n : ℕ) : descendingStep.ranked realPotential n = none :=
  Step.ranked_eq_none_of_not_lowerFinite _ _ descendingStep_not_lowerFinite n

-- Finite coincident marks retain their multiplicity and terminate after two slots.
private def twoChildren : Step ℕ ℝ := fun n => if n < 2 then some 7 else none

private theorem twoChildren_support : support twoChildren = (↑(Finset.range 2) : Set ℕ) := by
  ext n
  by_cases h : n < 2 <;> simp [support, survive, twoChildren, h] <;> omega

example : twoChildren.ranked realPotential 2 = none := by
  have hf : (support twoChildren).Finite := by rw [twoChildren_support]; exact Finset.finite_toSet _
  apply (Step.ranked_eq_none_iff_of_finite _ _ hf _).2
  simpa only [twoChildren_support, Set.ncard_coe_finset, Finset.card_range] using (le_rfl : 2 ≤ 2)

example : stepPointMeasure (twoChildren.ranked realPotential) = stepPointMeasure twoChildren := by
  apply Step.ranked_pointMeasure
  intro p _
  have hf : (support twoChildren).Finite := by rw [twoChildren_support]; exact Finset.finite_toSet _
  exact hf.subset fun q hq => hq.1

-- No global sorting axiom is assumed for measurability or the empty fallback.
example {X : Type*} [MeasurableSpace X] (φ : Potential X) :
    Measurable (Step.ranked φ : Step ℕ X → Step ℕ X) := Step.ranked_measurable φ

example {X : Type*} [MeasurableSpace X] (φ : Potential X) (ξ : Step ℕ X)
    (hbad : ¬ IsLowerFiniteBy (ξ.potentialValue' φ) (support ξ)) :
    ξ.ranked φ = fun _ => none := funext (Step.ranked_eq_none_of_not_lowerFinite φ ξ hbad)

-- A nonempty probability-law instance for the physical identity potential.
-- This infinite repeated-mark family does not have finite exponential weight.
private noncomputable def constantLaw :
    ProbabilityTheory.BranchingRandomWalk.StepLaw ℕ ℕ ℝ :=
  ProbabilityTheory.BranchingRandomWalk.StepLaw.ranked realPotential
    (Measure.dirac constantStep)
    ((ae_dirac_iff
      (ProbabilityTheory.BranchingRandomWalk.MeasurableStepOrdering.ranked
        realPotential).measurableSet_domain).2 constantStep_lowerFinite)

example : IsProbabilityMeasure constantLaw.raw := by
  change IsProbabilityMeasure (Measure.dirac constantStep)
  infer_instance

example (n : ℕ) : constantLaw.ordering descendingStep n = none :=
  Step.ranked_eq_none_of_not_lowerFinite realPotential descendingStep
    descendingStep_not_lowerFinite n

example (n : ℕ) : constantLaw.ordering constantStep n = some 7 := by
  change constantStep.ranked realPotential n = some 7
  -- Read the constant mark at whichever old slot has this output rank.
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp
    (enumerateBy_ne_none_of_infinite _ constantStep_lowerFinite
      (by simpa [constantStep, support, survive] using Set.infinite_univ) n)
  simp [Step.ranked, hj, constantStep]

end BranchingProcessTest.RankedStepOrdering

#print axioms BranchProc.Combinatorics.Selection.NSelection.IsFirstNBy.rankBy_eq_ncard
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_eq_some_iff
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_eq_none_of_not_lowerFinite
#print axioms BranchProc.Combinatorics.Selection.NSelection.mem_prefix_iff_enumerateBy
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_covers
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_index_unique
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_key_lt
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_eq_none_iff_of_finite
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_ne_none_of_infinite
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_ne_none_of_le
#print axioms BranchProc.Combinatorics.Selection.NSelection.enumerateBy_tsum
#print axioms BranchProc.Combinatorics.Selection.NSelection.measurable_enumerateBy
#print axioms BranchProc.Combinatorics.Branching.Step.ranked
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_eq_some_iff
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_eq_none_of_not_lowerFinite
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_covers
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_siblingClosed
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_isOrderedBy
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_measurable
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_eq_none_iff
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_eq_none_iff_of_finite
#print axioms BranchProc.Combinatorics.Branching.Step.ranked_pointMeasure

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.MeasurableStepOrdering.ranked
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.ranked
