/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Filtration.ConditionalBlocks
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.Blocks.EventBridge

import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.Blocks.Lemmas.ConditionalProduct

namespace BranchProc
/-!
# Endpoint-window product bounds for consecutive horizontal tubes

## Public declarations

The public theorem in this file is:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.measureReal_tubeBlockIntersection_ge_prod_of_endpointWindows`:
  write \(\mathbb P_\nu(E)=((\operatorname{iidSequenceLaw}(\nu)).real E)\),
  let \(I\) be the initial event, and let \(T_j\) be the horizontal tube
  event on block \(j\). Under the displayed endpoint-window and one-block
  bounds, for every finite block count \(q\),
  \[
    \mathbb P_\nu(I)\prod_{j=0}^{q-1}b_j\le
    \mathbb P_\nu\!\left(I\cap\bigcap_{j=0}^{q-1}T_j\right).
  \]
  Here \(b_j\) is the lower bound for the endpoint-window transition
  probability on block \(j\).

The statement allows arbitrary finite block schedules, tube parameters,
initial events, and admissible sets. It gives a complete horizontal-tube
product estimate; the generic conditional-block multiplication remains in
`Probability.Process.Filtration.ConditionalBlocks`. The window-containment
instance used in Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk
with Infinite Offspring*, Chapter 3, proof of Lemma 3.5 is one application.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube
open _root_.ProbabilityTheory


/-- The endpoint window of the preceding horizontal block supplies the
starting-point hypothesis for the next block. -/
private lemma tubeBlockIntersection_enters_next
    (start length : ℕ → ℕ)
    (hnext : ∀ j, start (j + 1) = start j + length j)
    (initial : Set (ℕ → ℝ))
    (lower width v₁ v₂ : ℕ → ℝ)
    (good : ℕ → Set ℝ)
    (q : ℕ)
    (hfirst : ∀ increment ∈ initial,
      AdditivePath.displacement (start 0) increment ∈ good 0)
    (hwindow : ∀ j, j + 1 < q →
      Set.Icc (lower j + v₁ j * width j)
        (lower j + v₂ j * width j) ⊆ good (j + 1)) :
    ∀ j, j < q → ∀ increment : ℕ → ℝ,
      increment ∈ initial ∩ conditionalBlockIntersection
        (fun i => tubeBlockEvent (start i) (length i)
          (lower i) (width i) (v₁ i) (v₂ i)) j →
      (∑ k : Fin (start j),
        Combinatorics.Sequence.blockCoordinates 0
          (start j) increment k) ∈ good j := by
  intro j hjq increment hj
  have hprefix :
      (∑ k : Fin (start j),
        Combinatorics.Sequence.blockCoordinates 0
          (start j) increment k) =
      AdditivePath.displacement (start j) increment := by
    simp [Combinatorics.Sequence.blockCoordinates,
      AdditivePath.displacement, Fin.sum_univ_eq_sum_range]
  rw [hprefix]
  cases j with
  | zero => exact hfirst increment hj.1
  | succ k =>
      have hprevious : increment ∈
          tubeBlockEvent (start k) (length k)
            (lower k) (width k) (v₁ k) (v₂ k) := hj.2.2
      have hend := tubeBlockEvent_end_mem hprevious
      rw [hnext k]
      exact hwindow k hjq hend

/-- The reverse Markov multiplication in Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.5, for
successive horizontal tubes, including the entrance event and unequal block
lengths. -/
theorem measureReal_tubeBlockIntersection_ge_prod_of_endpointWindows
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (start length : ℕ → ℕ)
    (hnext : ∀ j, start (j + 1) = start j + length j)
    (initial : Set (ℕ → ℝ))
    (hinitial : MeasurableSet[sequencePrefixFiltration (E := ℝ) (start 0)]
      initial)
    (lower width v₁ v₂ bounds : ℕ → ℝ)
    (good : ℕ → Set ℝ)
    (q : ℕ)
    (hgoodTube : ∀ j, j < q → good j ⊆
      Set.Icc (lower j) (lower j + width j))
    (hfirst : ∀ increment ∈ initial,
      AdditivePath.displacement (start 0) increment ∈ good 0)
    (hwindow : ∀ j, j + 1 < q →
      Set.Icc (lower j + v₁ j * width j)
        (lower j + v₂ j * width j) ⊆ good (j + 1))
    (hboundNonneg : ∀ j, 0 ≤ bounds j)
    (hblockBound : ∀ j, j < q → ∀ initial,
      initial ∈ good j →
        bounds j ≤ (iidSequenceLaw ν).real
          (relativeHorizontalTubeEndpointWindowEvent
          (lower j - initial) (width j) (length j) (v₁ j) (v₂ j))) :
    (iidSequenceLaw ν).real initial *
      (∏ j ∈ Finset.range q, bounds j) ≤
      (iidSequenceLaw ν).real
        (initial ∩ conditionalBlockIntersection
          (fun j => tubeBlockEvent (start j) (length j)
            (lower j) (width j) (v₁ j) (v₂ j)) q) := by
  exact measureReal_tubeBlockIntersection_ge_prod ν start length hnext
    initial hinitial lower width v₁ v₂ bounds good q hgoodTube
      hboundNonneg hblockBound
    (tubeBlockIntersection_enters_next start length hnext initial
      lower width v₁ v₂ good q hfirst hwindow)

end ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube

end
