/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import BranchProc.MeasureTheory.Function.FinPartialSum

namespace BranchProc

/-!
# Measurability of increment blocks

The block operations are deterministic; this file records their measurability
when the increment sequence is regarded as the canonical sample space. It
uses `BranchProc.Fin.measurable_partialSum` from
`MeasureTheory.Function.FinPartialSum` for coordinates of a finite partial-sum
map.

## Public declarations

`measurableSet_exists_block_exists_abs_blockSum_ge`: for
  $blocks,length\in\mathbb N$, $threshold\in\mathbb R$, and
  $x : \mathbb N \to \mathbb R$, the event
  $\{x\mid \exists j<blocks,\ \exists k\le length,\ threshold\le
  |\operatorname{blockSum}_x(j\cdot length,k+1)|\}$ is measurable.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk

/-- A large oscillation in one of finitely many equal blocks is a measurable
event on the infinite increment path space. -/
theorem measurableSet_exists_block_exists_abs_blockSum_ge
    (blocks length : ℕ) (threshold : ℝ) :
    MeasurableSet {path : ℕ → ℝ |
      ∃ j < blocks, ∃ k ∈ Finset.range (length + 1),
        threshold ≤ |AdditivePath.blockSum (j * length) (k + 1) path|} := by
  rw [show {path : ℕ → ℝ |
      ∃ j < blocks, ∃ k ∈ Finset.range (length + 1),
        threshold ≤ |AdditivePath.blockSum (j * length) (k + 1) path|} =
      ⋃ j ∈ Finset.range blocks, ⋃ k ∈ Finset.range (length + 1),
        {path | threshold ≤ |AdditivePath.blockSum (j * length) (k + 1) path|} by
    ext path
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    aesop]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          (blockSum_measurable (E := ℝ) (j * length) (k + 1)))

end ProbabilityTheory.RandomWalk
