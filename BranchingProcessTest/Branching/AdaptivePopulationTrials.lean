module
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.FinitePopulation

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.PathWindow

open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open _root_.MeasureTheory
open scoped _root_.ENNReal

-- Random size, possibly nested roots, and only an a.e. depth constraint:
-- no independent-trials or antichain premise is needed.
example {Root α X : Type*} [MeasurableSpace X]
    [Countable (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (n : ℕ) (S : RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (hS : Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n] S)
    (hd : ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ p ∈ S ω, n ≤ p.2.length)
    (A : Set (TreeNode α → Step α X)) (hA : MeasurableSet A) :
    RootIndexed.stepFieldLaw (Root := Root) μ
      {ω | ∃ p ∈ S ω, (fun v => ω p.1 (p.2++v)) ∈ A} ≤
      BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw μ A *
        ∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂RootIndexed.stepFieldLaw (Root := Root) μ :=
  RootIndexed.measure_exists_mem_subtree_le_lintegral_card μ n S hS hd A hA

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.measure_exists_mem_subtree_le_lintegral_card

-- Ancestor membership is deterministic and does not require a measurable
-- space or a valid-domain premise, even for a non-full initial cloud.
example {Root α Mark Position Value : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (ω : RootIndexed.StepField Root α Mark) {n : ℕ} {p : RootIndexed.TreeNode Root α}
    (hp : p ∈ RootIndexed.selectedPopulationTotalized N roots initial d φ n ω) :
    (p.1,[]) ∈ RootIndexed.selectedPopulationTotalized N roots initial d φ 0 ω := by
  simpa using RootIndexed.selectedPopulationTotalized_prefix_mem
    N roots initial d φ ω hp 0 (Nat.zero_le n)

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_prefix_mem

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_subtree_window_of_endpoint
