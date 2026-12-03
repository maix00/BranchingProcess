/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.Filtration.ConditionalBlocks
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Drawdown.Event
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Drawdown.FiniteVarianceUpper.Lemmas.JumpPattern.DiscretizedMaximum
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Drawdown.FiniteVarianceUpper.Lemmas.JumpPattern.Basic
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Drawdown.FiniteVarianceUpper.Lemmas.TubeEvent
import BranchProc.Probability.Process.RandomWalk.Path.Block.Oscillation
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Drawdown.FiniteVarianceUpper.Lemmas.ConditionalBlocks

namespace BranchProc

/-!
# Geometry of the rounded-maximum decomposition

## Internal proof declarations

For $q=H/\ell$, $K=\lfloor(r+\Delta)/w\rfloor+1$, and
\[
  C_J=\texttt{drawdownJumpPatternTubeIntersection}
      (H\bmod\ell)\,\ell\,J\,(r+\Delta)\,w\,(w+\Delta),
\]
the pathwise decomposition proves
\[
  \{\xi:S_i-S_j\le\Delta\ (i\le j\le H),\ S_H\le r\}
  \subseteq
  \bigcup_{\substack{J\subseteq\mathrm{Fin}(q)\\|J|\le K}} C_J.
\]

The proof-specific declaration is:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Drawdown.drawdown_noLargeDropEvent_subset_jumpPatternUnion`:
  the no-large-drop event is covered by the finite union of tube intersections
  indexed by admissible jump patterns.

These steps follow Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.3.
-/

open _root_.Filter _root_.MeasureTheory _root_.Topology
open scoped _root_.ENNReal

section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Drawdown
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.RandomWalk

private def drawdownBlockStart (remainder blockLength j : ℕ) : ℕ :=
  remainder + j * blockLength

private noncomputable def drawdownDiscretizedMaximum
    (upper width : ℝ) (path : ℕ → ℝ)
    (remainder blockLength j : ℕ) : ℝ :=
  spatialBinLevel upper width path
    (drawdownBlockStart remainder blockLength j)

private noncomputable def drawdownRunningMaximumBins {q : ℕ}
    (upper width : ℝ) (starts : Fin (q + 1) → ℕ)
    (hwidth : 0 < width) (increment : ℕ → ℝ) :
    Fin (q + 1) → Fin (⌊upper / width⌋₊ + 1) := by
  intro j
  refine ⟨spatialBinIndex upper width
      (AdditivePath.displacement · increment) (starts j), ?_⟩
  exact Nat.lt_succ_of_le
    (spatialBinIndex_le_of_zero upper width
      (AdditivePath.displacement · increment) (starts j) hwidth
      (AdditivePath.displacement_zero increment))

private noncomputable def drawdownRunningMaximumJumpSet {q : ℕ}
    (upper width : ℝ) (starts : Fin (q + 1) → ℕ)
    (hwidth : 0 < width) (increment : ℕ → ℝ) : Finset (Fin q) :=
  spatialBinJumpSet
    (drawdownRunningMaximumBins upper width starts hwidth increment)

private def drawdownBlockTubeCondition
    (upper width delta : ℝ) (path : ℕ → ℝ)
    (remainder blockLength : ℕ) (j : ℕ) : Prop :=
  ∀ k ≤ blockLength,
    drawdownDiscretizedMaximum upper width path remainder blockLength j -
        width - delta < path (drawdownBlockStart remainder blockLength j + k) ∧
      path (drawdownBlockStart remainder blockLength j + k) ≤
        drawdownDiscretizedMaximum upper width path remainder blockLength j

/-- The deterministic tube condition on a block implies membership in the
corresponding conditional tube event centered at the rounded running maximum
of the past. -/
private lemma drawdownBlockTubeCondition_implies_tubeBlockEvent
    (increment : ℕ → ℝ) (upper binWidth delta : ℝ)
    (remainder blockLength j : ℕ)
    (hcondition : drawdownBlockTubeCondition upper binWidth delta
      (AdditivePath.displacement · increment)
      remainder blockLength j) :
    increment ∈ drawdownTubeBlockEvent
      (drawdownBlockStart remainder blockLength j) blockLength
      (drawdownPastDiscretizedMaximum
        (start := drawdownBlockStart remainder blockLength j)
        upper binWidth)
      (binWidth + delta) := by
  apply (drawdownTubeBlockEvent_iff_path_in_interval
    (drawdownBlockStart remainder blockLength j) blockLength upper
    binWidth (binWidth + delta) increment).2
  intro k
  have hcenter :
      drawdownPastDiscretizedMaximum
          (start := drawdownBlockStart remainder blockLength j)
          upper binWidth
          (Combinatorics.Sequence.blockCoordinates 0
            (drawdownBlockStart remainder blockLength j) increment) =
        spatialBinLevel upper binWidth
          (AdditivePath.displacement · increment)
          (drawdownBlockStart remainder blockLength j) :=
    drawdownPastDiscretizedMaximum_eq_runningMaximum
      (drawdownBlockStart remainder blockLength j) upper binWidth increment
  have htube := hcondition (k : ℕ) (Nat.le_of_lt_succ k.isLt)
  have htube' := htube
  simp only [drawdownDiscretizedMaximum] at htube'
  rw [← hcenter] at htube'
  rw [← hcenter]
  simp only [Set.mem_Icc]
  constructor
  · nlinarith [htube'.1]
  · exact htube'.2

/-- On the event in Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.3, the running maximum
can be rounded to a nondecreasing sequence of finitely many levels. Every
block with unchanged level is contained in the interval
`(M_j - width - delta, M_j]`.

The sequence is encoded by its grid indices, so `hmono` states that the
indices are nonincreasing. The last component is the tube inclusion used in
the conditional-expectation step of Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.3. -/
private lemma drawdown_discretizedMaximumBlockDecomposition
    (increment : ℕ → ℝ) (horizon remainder blocks blockLength : ℕ)
    (upper width delta : ℝ)
    (hzero : AdditivePath.displacement 0 increment = 0)
    (hwidth : 0 < width)
    (hnoDrop : ∀ i j : ℕ, i ≤ j → j ≤ horizon →
      AdditivePath.displacement i increment -
        AdditivePath.displacement j increment ≤ delta)
    (hupper : ∀ i ≤ horizon,
      AdditivePath.displacement i increment ≤ upper)
    (hblocks : remainder + blocks * blockLength ≤ horizon) :
    ∃ bins : Fin (blocks + 1) → Fin (⌊upper / width⌋₊ + 1),
      (∀ i j, i ≤ j → bins j ≤ bins i) ∧
      (∀ j, (bins j : ℕ) = spatialBinIndex upper width
        (AdditivePath.displacement · increment)
        (drawdownBlockStart remainder blockLength j.val)) ∧
      (∀ j : Fin blocks,
        bins j.castSucc = bins j.succ →
        ∀ k ≤ blockLength,
          drawdownDiscretizedMaximum upper width
              (AdditivePath.displacement · increment)
              remainder blockLength j.val - width - delta <
            AdditivePath.displacement
              (drawdownBlockStart remainder blockLength j.val + k) increment ∧
          AdditivePath.displacement
              (drawdownBlockStart remainder blockLength j.val + k) increment ≤
            drawdownDiscretizedMaximum upper width
              (AdditivePath.displacement · increment)
              remainder blockLength j.val) := by
  simpa only [drawdownBlockStart, drawdownDiscretizedMaximum] using
    exists_spatialBinSequence_for_noLargeDrop
      (AdditivePath.displacement · increment) upper width delta
      hzero hwidth hnoDrop hupper hblocks

/-- Every path in `noLargeDropEndpointBelowEvent` has the discretized
running-maximum decomposition of Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.3. The
endpoint condition supplies the deterministic ceiling `threshold + delta`;
the drawdown condition supplies the lower side of each unchanged-maximum
block interval. -/
private lemma drawdown_event_discretizedMaximumBlockDecomposition
    (increment : ℕ → ℝ) (horizon remainder blocks blockLength : ℕ)
    (delta threshold width : ℝ) (hwidth : 0 < width)
    (hblocks : remainder + blocks * blockLength ≤ horizon)
    (hevent : increment ∈
      noLargeDropEndpointBelowEvent horizon delta threshold) :
    ∃ bins : Fin (blocks + 1) → Fin
        (⌊(threshold + delta) / width⌋₊ + 1),
      (∀ i j, i ≤ j → bins j ≤ bins i) ∧
      (∀ j, (bins j : ℕ) = spatialBinIndex (threshold + delta) width
        (AdditivePath.displacement · increment)
        (drawdownBlockStart remainder blockLength j.val)) ∧
      (∀ j : Fin blocks,
        bins j.castSucc = bins j.succ →
        ∀ k ≤ blockLength,
          drawdownDiscretizedMaximum (threshold + delta) width
              (AdditivePath.displacement · increment)
              remainder blockLength j.val - width - delta <
            AdditivePath.displacement
              (drawdownBlockStart remainder blockLength j.val + k) increment ∧
          AdditivePath.displacement
              (drawdownBlockStart remainder blockLength j.val + k) increment ≤
            drawdownDiscretizedMaximum (threshold + delta) width
              (AdditivePath.displacement · increment)
              remainder blockLength j.val) := by
  rcases hevent with ⟨hnoDrop, hendpoint⟩
  have hzero : AdditivePath.displacement 0 increment = 0 :=
    AdditivePath.displacement_zero increment
  have hupper : ∀ i ≤ horizon,
      AdditivePath.displacement i increment ≤ threshold + delta :=
    additivePath_le_threshold_add_delta_of_noLargeDrop
      increment delta threshold hnoDrop hendpoint
  exact drawdown_discretizedMaximumBlockDecomposition
    increment horizon remainder blocks blockLength (threshold + delta)
    width delta hzero hwidth hnoDrop hupper hblocks

/-- On a drawdown event, the rounded maximum has a bounded jump set, and
every block outside that set satisfies the fixed-interval condition in Wang
Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.3. This packages the deterministic reduction
preceding its conditional-expectation iteration. -/
private lemma drawdown_event_goodBlocks_satisfy_tubeCondition
    (increment : ℕ → ℝ) (horizon remainder blocks blockLength : ℕ)
    (delta threshold width : ℝ) (hwidth : 0 < width)
    (hblocks : remainder + blocks * blockLength ≤ horizon)
    (hevent : increment ∈
      noLargeDropEndpointBelowEvent horizon delta threshold) :
    (drawdownRunningMaximumJumpSet (q := blocks) (threshold + delta) width
      (fun j : Fin (blocks + 1) => drawdownBlockStart remainder blockLength j.val)
      hwidth increment).card ≤ ⌊(threshold + delta) / width⌋₊ + 1 ∧
      ∀ j : Fin blocks,
        j ∉ drawdownRunningMaximumJumpSet (q := blocks) (threshold + delta) width
          (fun i : Fin (blocks + 1) => drawdownBlockStart remainder blockLength i.val)
          hwidth increment →
        drawdownBlockTubeCondition (threshold + delta) width delta
          (AdditivePath.displacement · increment)
          remainder blockLength j.val := by
  obtain ⟨bins, hmono, hindex, htube⟩ :=
    drawdown_event_discretizedMaximumBlockDecomposition
      increment horizon remainder blocks blockLength delta threshold width
      hwidth hblocks hevent
  let starts : Fin (blocks + 1) → ℕ :=
    fun j => drawdownBlockStart remainder blockLength (j : ℕ)
  have hbins : bins = drawdownRunningMaximumBins (threshold + delta)
      width starts hwidth increment := by
    funext j
    apply Fin.ext
    simpa [drawdownRunningMaximumBins, starts] using hindex j
  have hjumps : spatialBinJumpSet bins =
      drawdownRunningMaximumJumpSet (q := blocks) (threshold + delta) width
        starts hwidth increment := by
    simp [drawdownRunningMaximumJumpSet, hbins]
  refine ⟨?_, ?_⟩
  · rw [← hjumps]
    exact card_spatialBinJumpSet_le bins hmono
  · intro j hj
    have hj' : j ∉ spatialBinJumpSet bins := by
      simpa [hjumps] using hj
    have hsame : bins j.castSucc = bins j.succ := by
      by_contra hne
      apply hj'
      simp [spatialBinJumpSet, hne]
    simpa [drawdownBlockTubeCondition] using htube j hsame

/-- If the pattern is the actual jump set of the rounded running maximum,
every block tube required by that pattern holds whenever its deterministic
good-block condition holds. -/
private lemma drawdown_mem_jumpPatternTubeIntersection_of_goodBlocks
    {q : ℕ} (increment : ℕ → ℝ)
    (remainder blockLength : ℕ) (upper binWidth delta : ℝ)
    (hbinWidth : 0 < binWidth) (pattern : Finset (Fin q))
    (hpattern : pattern = drawdownRunningMaximumJumpSet upper binWidth
      (fun j : Fin (q + 1) => drawdownBlockStart remainder blockLength j.val)
      hbinWidth increment)
    (hgood : ∀ j : Fin q,
      j ∉ drawdownRunningMaximumJumpSet upper binWidth
        (fun i : Fin (q + 1) => drawdownBlockStart remainder blockLength i.val)
        hbinWidth increment →
      drawdownBlockTubeCondition upper binWidth delta
        (AdditivePath.displacement · increment) remainder blockLength j.val) :
    increment ∈ drawdownJumpPatternTubeIntersection remainder blockLength
      pattern upper binWidth (binWidth + delta) := by
  let jumps := drawdownRunningMaximumJumpSet upper binWidth
    (fun j : Fin (q + 1) => drawdownBlockStart remainder blockLength j.val)
    hbinWidth increment
  let events := drawdownJumpPatternTubeEvent remainder blockLength pattern
    upper binWidth (binWidth + delta)
  have hprefix : ∀ n : ℕ, n ≤ q →
      increment ∈ ProbabilityTheory.conditionalBlockIntersection events n := by
    intro n hn
    induction n with
    | zero => simp [ProbabilityTheory.conditionalBlockIntersection]
    | succ n ih =>
        rw [ProbabilityTheory.conditionalBlockIntersection]
        constructor
        · exact ih (by omega)
        · have hnq : n < q := by omega
          let j : Fin q := ⟨n, hnq⟩
          by_cases hjump : j ∈ pattern
          · simp [events, drawdownJumpPatternTubeEvent, hnq, hjump, j]
          · have hnotJump : j ∉ jumps := by
              simpa [hpattern, jumps] using hjump
            have hblock := hgood j hnotJump
            have htube := drawdownBlockTubeCondition_implies_tubeBlockEvent
              increment upper binWidth delta remainder blockLength j.val hblock
            simpa [events, drawdownJumpPatternTubeEvent, hnq, hjump, j,
              drawdownBlockStart] using htube
  exact hprefix q le_rfl

/-- Every path in the drawdown event belongs to a tube intersection for one
of the finitely many jump patterns allowed by the discretized-maximum
decomposition in Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, proof of Lemma 3.3. -/
lemma drawdown_noLargeDropEvent_subset_jumpPatternUnion
    (increment : ℕ → ℝ) (horizon blockLength : ℕ)
    (delta threshold binWidth : ℝ) (hbinWidth : 0 < binWidth)
    (hevent : increment ∈
      noLargeDropEndpointBelowEvent horizon delta threshold) :
    increment ∈ ⋃ pattern ∈ drawdownAdmissibleJumpPatterns
        (horizon / blockLength)
        (⌊(threshold + delta) / binWidth⌋₊ + 1),
      drawdownJumpPatternTubeIntersection
        (horizon % blockLength) blockLength pattern
        (threshold + delta) binWidth (binWidth + delta) := by
  classical
  let q := horizon / blockLength
  let remainder := horizon % blockLength
  let starts : Fin (q + 1) → ℕ := fun j =>
    drawdownBlockStart remainder blockLength j.val
  let jumps := drawdownRunningMaximumJumpSet (threshold + delta) binWidth
    starts hbinWidth increment
  have hblocks : remainder + q * blockLength ≤ horizon := by
    apply le_of_eq
    simpa [q, remainder, Nat.mul_comm] using
      (Nat.mod_add_div horizon blockLength)
  obtain ⟨hcard, hgood⟩ := drawdown_event_goodBlocks_satisfy_tubeCondition
    increment horizon remainder q blockLength delta threshold binWidth
    hbinWidth hblocks hevent
  have hpattern : jumps = drawdownRunningMaximumJumpSet
      (threshold + delta) binWidth
      (fun j : Fin (q + 1) => drawdownBlockStart remainder blockLength j.val)
      hbinWidth increment := by
    rfl
  have hcard' : jumps.card ≤ ⌊(threshold + delta) / binWidth⌋₊ + 1 := by
    simpa [jumps, starts] using hcard
  have hpatternAdmissible : jumps ∈ drawdownAdmissibleJumpPatterns q
      (⌊(threshold + delta) / binWidth⌋₊ + 1) := by
    simp [drawdownAdmissibleJumpPatterns, hcard']
  have hgood' : ∀ j : Fin q, j ∉ jumps →
      drawdownBlockTubeCondition (threshold + delta) binWidth delta
        (AdditivePath.displacement · increment) remainder blockLength j.val := by
    simpa [jumps, starts] using hgood
  refine Set.mem_iUnion.2 ⟨jumps, Set.mem_iUnion.2 ?_⟩
  refine ⟨hpatternAdmissible, ?_⟩
  exact drawdown_mem_jumpPatternTubeIntersection_of_goodBlocks
    increment remainder blockLength (threshold + delta) binWidth delta
    hbinWidth jumps (by simp [jumps, starts]) hgood'

end ProbabilityTheory.RandomWalk.SmallDeviation.Drawdown

end
