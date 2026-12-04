module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Continuation
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SelectedPath

open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.MeasureTheory

-- Additive states need not commute and child slots need not be countable
-- for the fixed-path observation. No offspring distribution is involved.
example {α E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    [AddMonoid Y] [MeasurableAdd₂ Y] (d : E → Y) (hd : Measurable d)
    (n : ℕ) (v p : TreeNode α) (hn : v.length+p.length≤n) :
    Measurable[generationFiltration (M := Step α E) n]
      (fun ω : StepField α E => displaceWith d ω v p) :=
  displaceWith_measurable d hd n v p hn

-- Histories truncate at n, even for addresses longer than n.
example {α E : Type*} [MeasurableSpace E] (φ : Potential E)
    (n : ℕ) (u : TreeNode α) (x : ℝ) :
    Measurable[generationFiltration (M := Step α E) n]
      (fun ω : StepField α E => Spine.pathHistory φ n x ω u) :=
  Spine.pathHistory_measurable_generation φ n x u

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.displaceWith_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory_measurable_generation
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measure_hasPathHistoryIn_mul_subtree_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.selectedAlong_surviveAlong

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.population_take_mem
