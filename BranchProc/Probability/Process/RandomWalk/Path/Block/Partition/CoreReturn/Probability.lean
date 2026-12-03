/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Corridor.CoreReturn
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.StepCorridor
import all BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.CoreReturn.Geometry
import BranchProc.Probability.Sequence.IID.Blocks.Consecutive

namespace BranchProc
/-!
# IID lower bounds from partitioned endpoint-core events

This module combines the generic variable-length IID block factorization
with deterministic endpoint-core corridor gluing. The results apply to any
finite step-boundary partition and positive spatial scale; they impose no
Mogul'skii scale, moment, or stability assumptions.

## Public declarations

- `iidSequenceLaw_partitionCellCoreReturnBlocks_ge_of_subset`: for IID
  increments and any finite family of consecutive blocks with lengths
  $\ell_i$, if the intersection of their translated local core-return events
  is contained in an event $A$, then
  $\prod_{i<m}\mathbb P_\nu(E_i)\le\mathbb P_\nu(A)$.
- `iidSequenceLaw_normalizedStepCorridor_ge_prod_partitionCellCoreReturnProbability`:
  for a positive scale, knot cores starting at center and radius zero,
  strictly increasing core radii contained in the selected corridor, and
  local corridors strictly inside each cell, the probability that the
  normalized step path lies in the strict global corridor is at least the
  product of the local core-return probabilities:
  $\prod_{i<m}\mathbb P_\nu(E_i)\le
  \mathbb P_\nu(Y_n\in\operatorname{corridorSet}(U,L))$.
- `eventually_iidSequenceLaw_normalizedStepCorridor_ge_prod_of_partitionCellCoreReturnBounds`:
  under the same finite-partition geometry and eventually positive scale, if
  each local event has an eventual lower bound $p_{i,n}$, then eventually
  $\prod_{i<m}p_{i,n}\le
  \mathbb P_\nu(Y_n\in\operatorname{corridorSet}(U,L))$.

Here $\mathbb P_\nu$ is the IID increment law and
$Y_n(t)=s_n^{-1}\sum_{j<\lfloor nt\rfloor}\xi_j$. The deterministic
core-to-corridor implication is in `CoreReturn/Geometry.lean`; block
independence uses the general variable-length IID factorization theorem.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.RandomWalk.Path.Block.Partition.CoreReturn
open _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.Path.Block.Partition.StepCorridor

open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- Independent endpoint-core events on any finite family of consecutive
variable-length blocks give their product probability. The explicit `lengths`
sequence lets path-convention adapters choose their own cumulative cell
indices while sharing the same IID factorization proof. -/
theorem iidSequenceLaw_partitionCellCoreReturnBlocks_ge_of_subset
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (lengths : ℕ → ℕ) (blocks : ℕ)
    (innerLower innerUpper startCenter startRadius endCenter endRadius :
      Fin blocks → ℝ)
    (target : Set (ℕ → ℝ))
    (hsubset : {increment : ℕ → ℝ |
      ∀ i : Fin blocks,
        Combinatorics.Sequence.blockCoordinates
          (Combinatorics.Sequence.blockStart lengths i.val) (lengths i.val) increment ∈
          {block | InOpenPartialSumCoreReturn
            (innerLower i) (innerUpper i) (startCenter i) (startRadius i)
            (endCenter i) (endRadius i) block}} ⊆ target) :
    (∏ i : Fin blocks, iidSequenceLaw ν {increment : ℕ → ℝ |
      Combinatorics.Sequence.blockCoordinates 0 (lengths i.val) increment ∈
        {block | InOpenPartialSumCoreReturn
          (innerLower i) (innerUpper i) (startCenter i) (startRadius i)
          (endCenter i) (endRadius i) block}}) ≤ iidSequenceLaw ν target := by
  have hfactor := ProbabilityTheory.iidSequenceLaw_measure_forall_variableConsecutiveBlockEvent
    ν lengths blocks
    (fun i => {block | InOpenPartialSumCoreReturn
      (innerLower i) (innerUpper i) (startCenter i) (startRadius i)
      (endCenter i) (endRadius i) block})
    (fun i => measurableSet_inOpenPartialSumCoreReturn
      (innerLower i) (innerUpper i) (startCenter i) (startRadius i)
      (endCenter i) (endRadius i))
  calc
    (∏ i : Fin blocks, iidSequenceLaw ν {increment : ℕ → ℝ |
      Combinatorics.Sequence.blockCoordinates 0 (lengths i.val) increment ∈
        {block | InOpenPartialSumCoreReturn
          (innerLower i) (innerUpper i) (startCenter i) (startRadius i)
          (endCenter i) (endRadius i) block}}) =
        iidSequenceLaw ν {increment : ℕ → ℝ |
          ∀ i : Fin blocks,
            Combinatorics.Sequence.blockCoordinates
              (Combinatorics.Sequence.blockStart lengths i.val) (lengths i.val) increment ∈
              {block | InOpenPartialSumCoreReturn
                (innerLower i) (innerUpper i) (startCenter i) (startRadius i)
                (endCenter i) (endRadius i) block}} := hfactor.symm
    _ ≤ iidSequenceLaw ν target := measure_mono hsubset

/-- The product of the local endpoint-core probabilities is a lower bound
for the full floor-partitioned strict corridor probability. Each factor is
the one-cell event under the original IID increment law; the bridge event
uses the incoming core contracted as in its definition and its outgoing
endpoint band. -/
theorem iidSequenceLaw_normalizedStepCorridor_ge_prod_partitionCellCoreReturnProbability
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {n : ℕ} {scale : ℕ → ℝ} (hscale : 0 < scale n)
    (upper lower : StepBoundary)
    (center radius : Fin (StepBoundary.commonKnots upper lower).card → ℝ)
    (innerLower innerUpper :
      Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (hcenter0 : ∀ j, j.val = 0 → center j = 0)
    (hradius0 : ∀ j, j.val = 0 → radius j = 0)
    (hradiusStep : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      radius (commonPartitionCellLeftKnotIndex upper lower i) <
        radius (commonPartitionCellRightKnotIndex upper lower i))
    (hcores : ∀ j : Fin (StepBoundary.commonKnots upper lower).card,
      center j - radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val) ∧
      center j + radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val))
    (hgeometry : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) <
          (innerLower i : EReal) ∧
        (innerUpper i : EReal) <
          upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val)) :
    (∏ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      iidSequenceLaw ν {increment : ℕ → ℝ |
        Combinatorics.Sequence.blockCoordinates 0
            (commonPartitionCellStepLengths n upper lower i.val) increment ∈
          {block | InOpenPartialSumCoreReturn
            (scale n * innerLower i) (scale n * innerUpper i)
            (scale n * center (commonPartitionCellLeftKnotIndex upper lower i))
            (scale n * radius (commonPartitionCellLeftKnotIndex upper lower i))
            (scale n * center (commonPartitionCellRightKnotIndex upper lower i))
            (scale n * radius (commonPartitionCellRightKnotIndex upper lower i)) block}}) ≤
      iidSequenceLaw ν {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet upper lower} := by
  let lengths := commonPartitionCellStepLengths n upper lower
  let blockEvent : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      Set (Fin (lengths i.val) → ℝ) := fun i =>
    {block | InOpenPartialSumCoreReturn
      (scale n * innerLower i) (scale n * innerUpper i)
      (scale n * center (commonPartitionCellLeftKnotIndex upper lower i))
      (scale n * radius (commonPartitionCellLeftKnotIndex upper lower i))
      (scale n * center (commonPartitionCellRightKnotIndex upper lower i))
      (scale n * radius (commonPartitionCellRightKnotIndex upper lower i)) block}
  have hsubset :
      {increment : ℕ → ℝ | ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        Combinatorics.Sequence.blockCoordinates
            (Combinatorics.Sequence.blockStart lengths i.val) (lengths i.val) increment ∈
          blockEvent i} ⊆
      {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet upper lower} := by
    intro increment hevents
    exact normalizedStepCadlagPathIcc_mem_corridorSet_of_coreReturnBlockEvents
      hscale upper lower center radius innerLower innerUpper hcenter0 hradius0
      (by simpa [commonPartitionCellLeftKnotIndex, commonPartitionCellRightKnotIndex]
        using hradiusStep) hcores hgeometry (by
          intro i
          simpa [lengths, blockEvent,
            commonPartitionCellLeftKnotIndex, commonPartitionCellRightKnotIndex] using
            hevents i)
  apply iidSequenceLaw_partitionCellCoreReturnBlocks_ge_of_subset ν lengths
    ((StepBoundary.commonKnots upper lower).card - 1)
    (fun i => scale n * innerLower i)
    (fun i => scale n * innerUpper i)
    (fun i => scale n * center (commonPartitionCellLeftKnotIndex upper lower i))
    (fun i => scale n * radius (commonPartitionCellLeftKnotIndex upper lower i))
    (fun i => scale n * center (commonPartitionCellRightKnotIndex upper lower i))
    (fun i => scale n * radius (commonPartitionCellRightKnotIndex upper lower i))
    {increment : ℕ → ℝ |
      RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
        Skorokhod.PathClass.StepCorridor.corridorSet upper lower}
  simpa [lengths, blockEvent] using hsubset

/-- Any eventual lower bounds for the independent local core-return events
multiply to a lower bound for the full strict corridor probability. Keeping
the local bounds abstract lets the stable bridge argument supply each cell's
own width, amplitude, and block count. -/
theorem eventually_iidSequenceLaw_normalizedStepCorridor_ge_prod_of_partitionCellCoreReturnBounds
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {scale : ℕ → ℝ}
    (hscale : ∀ᶠ n : ℕ in atTop, 0 < scale n)
    (upper lower : StepBoundary)
    (center radius : Fin (StepBoundary.commonKnots upper lower).card → ℝ)
    (innerLower innerUpper :
      Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (hcenter0 : ∀ j, j.val = 0 → center j = 0)
    (hradius0 : ∀ j, j.val = 0 → radius j = 0)
    (hradiusStep : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      radius (commonPartitionCellLeftKnotIndex upper lower i) <
        radius (commonPartitionCellRightKnotIndex upper lower i))
    (hcores : ∀ j : Fin (StepBoundary.commonKnots upper lower).card,
      center j - radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val) ∧
      center j + radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val))
    (hgeometry : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) <
          (innerLower i : EReal) ∧
        (innerUpper i : EReal) <
          upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val))
    (localLower : Fin ((StepBoundary.commonKnots upper lower).card - 1) →
      ℕ → ENNReal)
    (hlocal : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      ∀ᶠ n : ℕ in atTop,
        localLower i n ≤ iidSequenceLaw ν
          {increment : ℕ → ℝ |
            Combinatorics.Sequence.blockCoordinates 0
                (commonPartitionCellStepLengths n upper lower i.val) increment ∈
              {block | InOpenPartialSumCoreReturn
                (scale n * innerLower i) (scale n * innerUpper i)
                (scale n * center (commonPartitionCellLeftKnotIndex upper lower i))
                (scale n * radius (commonPartitionCellLeftKnotIndex upper lower i))
                (scale n * center (commonPartitionCellRightKnotIndex upper lower i))
                (scale n * radius (commonPartitionCellRightKnotIndex upper lower i)) block}}) :
    ∀ᶠ n : ℕ in atTop,
      (∏ i : Fin ((StepBoundary.commonKnots upper lower).card - 1), localLower i n) ≤
        iidSequenceLaw ν {increment : ℕ → ℝ |
          RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
            Skorokhod.PathClass.StepCorridor.corridorSet upper lower} := by
  have hlocalAll : ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        localLower i n ≤ iidSequenceLaw ν
          {increment : ℕ → ℝ |
            Combinatorics.Sequence.blockCoordinates 0
                (commonPartitionCellStepLengths n upper lower i.val) increment ∈
              {block | InOpenPartialSumCoreReturn
                (scale n * innerLower i) (scale n * innerUpper i)
                (scale n * center (commonPartitionCellLeftKnotIndex upper lower i))
                (scale n * radius (commonPartitionCellLeftKnotIndex upper lower i))
                (scale n * center (commonPartitionCellRightKnotIndex upper lower i))
                (scale n * radius (commonPartitionCellRightKnotIndex upper lower i)) block}} := by
    filter_upwards [(Finset.eventually_all Finset.univ).2 fun i _ => hlocal i]
      with n hn
    intro i
    exact hn i (Finset.mem_univ _)
  filter_upwards [hlocalAll, hscale] with n hlocalN hscaleN
  have hfactor := iidSequenceLaw_normalizedStepCorridor_ge_prod_partitionCellCoreReturnProbability
    ν hscaleN upper lower center radius innerLower innerUpper
    hcenter0 hradius0 hradiusStep hcores hgeometry
  calc
    (∏ i : Fin ((StepBoundary.commonKnots upper lower).card - 1), localLower i n) ≤
        ∏ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
          iidSequenceLaw ν
            {increment : ℕ → ℝ |
              Combinatorics.Sequence.blockCoordinates 0
                  (commonPartitionCellStepLengths n upper lower i.val) increment ∈
                {block | InOpenPartialSumCoreReturn
                  (scale n * innerLower i) (scale n * innerUpper i)
                  (scale n * center (commonPartitionCellLeftKnotIndex upper lower i))
                  (scale n * radius (commonPartitionCellLeftKnotIndex upper lower i))
                  (scale n * center (commonPartitionCellRightKnotIndex upper lower i))
                  (scale n * radius (commonPartitionCellRightKnotIndex upper lower i)) block}} := by
      apply Finset.prod_le_prod
      intro i hi
      exact hlocalN i
    _ ≤ iidSequenceLaw ν
        {increment : ℕ → ℝ |
          RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
            Skorokhod.PathClass.StepCorridor.corridorSet upper lower} := by
      simpa using hfactor

end ProbabilityTheory.RandomWalk.Path.Block.Partition.CoreReturn

end
