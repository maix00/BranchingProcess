/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Measurability
public import BranchProc.Probability.Process.HittingTime.Declarations
public import BranchProc.Probability.BranchingRandomWalk.Timing.Splits.Declared

namespace BranchProc

/-!
# First declared bifurcation time

`BranchProc.ProbabilityTheory.BranchingRandomWalk.first_bifurcation_isStoppingTime`
states that the first generation at which the selected lineage declares a
bifurcation is a stopping time for the generation domain flow. If `τ` is
that first-declaration time and `\mathcal F_n` is the generation domain
flow, the conclusion is
$\{\omega \mid \tau(\omega) \le n\} \in \mathcal F_n$ for every $n$.
## Public declarations

- `first_bifurcation_isStoppingTime` states that for an adapted full-depth lineage, the first
  generation at which its mark lies in `nontrivialSupport` is a stopping time for the
  generation domain flow. Equivalently, $\{\omega\mid\tau(\omega)\le n\}$ is observable
  at generation $n$.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory



theorem first_bifurcation_isStoppingTime
    (path : ℕ → Mark ℕ (Step ℕ ℝ) → 𝕍)
    (hpath : ∀ n,
      Measurable[generationFiltration (M := Step ℕ ℝ) n] (path n))
    (hdepth : ∀ n ω, (path n ω).length = n) :
    IsStoppingTime (generationFiltration (M := Step ℕ ℝ))
      (firstDeclaredSuccess (splitDeclaration path nontrivialSupport)) :=
  first_split_isStoppingTime_of path nontrivialSupport nontrivialSupport_measurable
    hpath hdepth

end ProbabilityTheory.BranchingRandomWalk
