/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.ConvergenceInDistribution.ContinuousMap.FiniteDimensional
public import Mathlib.Probability.Independence.Basic

namespace BranchProc

/-!
# Independence of continuous paths from dense evaluations

## Public declarations

The public theorem in this file is:

- `BranchProc.ProbabilityTheory.IndepFun.of_indep_finiteEvaluation`:
  two continuous-path-valued random variables are independent whenever
  their coordinate families on countable dense time sets are independent.

The theorem uses that dense evaluation is a measurable embedding of
continuous path space. It supplies the path-level independence needed
for the rational-interval step in Lemma 2.3 of Erwin Bolthausen,
*On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Ann. Probab. 4(3) (1976), 480--485,
DOI 10.1214/aop/1176996098.

For dense sequences `\(s:I\to S\)` and `\(t:J\to T\)`, the implication is
`\((ContinuousMap.finiteEvaluation(s)\circ F)\perp_P
(ContinuousMap.finiteEvaluation(t)\circ G)\Rightarrow F\perp_P G\)`,
where `\(F:Ω\to C(S,\mathbb R)\)` and `\(G:Ω\to C(T,\mathbb R)\)`.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- Independence of path-valued variables follows from independence of
their evaluations on countable dense subsets of their time domains. -/
theorem IndepFun.of_indep_finiteEvaluation
    {Ω S T I J : Type*} [MeasurableSpace Ω]
    [Countable I] [Countable J]
    [TopologicalSpace S] [MeasurableSpace S]
    [SecondCountableTopology S] [LocallyCompactSpace S]
    [StandardBorelSpace C(S, ℝ)]
    [TopologicalSpace T] [MeasurableSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T]
    [StandardBorelSpace C(T, ℝ)]
    {P : Measure Ω} {F : Ω → C(S, ℝ)} {G : Ω → C(T, ℝ)}
    (s : I → S) (hs : DenseRange s)
    (t : J → T) (ht : DenseRange t)
    (h : (ContinuousMap.finiteEvaluation s ∘ F) ⟂ᵢ[P]
      (ContinuousMap.finiteEvaluation t ∘ G)) : F ⟂ᵢ[P] G := by
  have heS := ContinuousMap.measurableEmbedding_finiteEvaluation_of_denseRange
    (State := ℝ) s hs
  have heT := ContinuousMap.measurableEmbedding_finiteEvaluation_of_denseRange
    (State := ℝ) t ht
  change Kernel.Indep
    (MeasurableSpace.comap (ContinuousMap.finiteEvaluation s ∘ F) inferInstance)
    (MeasurableSpace.comap (ContinuousMap.finiteEvaluation t ∘ G) inferInstance)
    (Kernel.const Unit P) (Measure.dirac ()) at h
  rw [← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp,
    heS.comap_eq, heT.comap_eq] at h
  exact h

end ProbabilityTheory

end
