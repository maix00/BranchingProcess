module

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Law
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open BranchProc

@[expose] public section

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk

namespace BranchingProcessTest.StepOrderingDomain

/-- A globally covering monotone enumeration cannot sort every countable
configuration when its potential is unbounded below. The raw law is irrelevant:
the offending configuration need not have positive probability. -/
theorem no_global_ordering_of_unbounded_potential
    {X : Type*} [MeasurableSpace X] (φ : Potential X)
    (hbelow : ∀ a : ℝ, ∃ x : X, φ x < a) :
    ¬∃ R : MeasurableStepOrdering ℕ ℕ X φ, R.domain = Set.univ := by
  classical
  rintro ⟨R, hdomain⟩
  let mark : ℕ → X := fun n => Classical.choose (hbelow (-(n : ℝ)))
  have hmark (n : ℕ) : φ (mark n) < -(n : ℝ) :=
    Classical.choose_spec (hbelow (-(n : ℝ)))
  let ξ : Step ℕ X := fun n => some (mark n)
  let a : ℝ := value' ((R ξ).map φ) 0
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  obtain ⟨j, hj⟩ := R.covers ξ (by rw [hdomain]; trivial) n (mark n) rfl
  have hs : survive ((R ξ).map φ) j := by
    simp [Step.map, hj, survive]
  have hm := orderedSteps_value_mono ((R ξ).map φ) (R.isOrderedBy ξ (by rw [hdomain]; trivial)) (Nat.zero_le j) hs
  have ha : a ≤ φ (mark n) := by
    simpa [a, Step.map, hj, value'] using hm
  have := hmark n
  linarith

/-- The identity potential used for physical real displacements has this obstruction. -/
theorem no_real_ordering :
    ¬∃ R : MeasurableStepOrdering ℕ ℕ ℝ realPotential, R.domain = Set.univ := by
  apply no_global_ordering_of_unbounded_potential
  intro a
  exact ⟨a - 1, by simp only [realPotential, id_eq]; linarith⟩

/-- Every positive affine normalization has the same domain obstruction. -/
theorem no_affine_ordering (θ v : ℝ) (hθ : 0 < θ) :
    let φ : Potential ℝ := ⟨fun x => θ * (x - v),
      measurable_const.mul (measurable_id.sub_const v)⟩
    ¬∃ R : MeasurableStepOrdering ℕ ℕ ℝ φ, R.domain = Set.univ := by
  apply no_global_ordering_of_unbounded_potential
  intro a
  refine ⟨(a - 1) / θ + v, ?_⟩
  change θ * ((a - 1) / θ + v - v) < a
  have he : θ * ((a - 1) / θ + v - v) = a - 1 := by
    calc
      _ = ((a - 1) / θ) * θ := by ring
      _ = a - 1 := div_mul_cancel₀ _ hθ.ne'
  rw [he]
  linarith

end BranchingProcessTest.StepOrderingDomain

#print axioms BranchingProcessTest.StepOrderingDomain.no_global_ordering_of_unbounded_potential
#print axioms BranchingProcessTest.StepOrderingDomain.no_real_ordering
#print axioms BranchingProcessTest.StepOrderingDomain.no_affine_ordering
