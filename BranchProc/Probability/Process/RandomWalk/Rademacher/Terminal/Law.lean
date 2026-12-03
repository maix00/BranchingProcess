/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Rademacher.LastSignChange
public import BranchProc.Probability.Sequence.IID.Basic
import BranchProc.Probability.Sequence.IID.Blocks.Prefix
public import BranchProc.Probability.Process.RandomWalk.Path.Adapted.Filtration

namespace BranchProc

/-!
# Prefix and terminal-block independence for the simple symmetric walk

## Public declarations

The public theorems in this file are:

- `BranchProc.ProbabilityTheory.RandomWalk.positiveSurvivesBlock`:
  the finite Boolean blocks whose $\pm1$ partial sums stay nonnegative.
- `BranchProc.ProbabilityTheory.RandomWalk.negativeSurvivesBlock`:
  the blocks whose reflected partial sums stay nonnegative.
- `BranchProc.ProbabilityTheory.RandomWalk.positiveSurvivesBlock_probability_pos`:
  $\mathbb P(C_r^+)>0$ for every finite block length $r$.
- `BranchProc.ProbabilityTheory.RandomWalk.positiveSurvivesBlock_shift_iff`:
  survival of the finite block beginning at $m$ is equivalent to
  survival of the shifted Rademacher increment sequence.
- `BranchProc.ProbabilityTheory.RandomWalk.negativeSurvivesBlock_shift_iff`:
  the same equivalence for the reflected increments.
- `BranchProc.ProbabilityTheory.RandomWalk.measurableSet_rademacher_positiveCrossing_prefix`:
  $\{S_{m-1}<0,S_m=0\}$ is measurable from the first $m$ increments.
- `BranchProc.ProbabilityTheory.RandomWalk.measurableSet_rademacher_negativeCrossing_prefix`:
  $\{S_{m-1}>0,S_m=0\}$ is measurable from the first $m$ increments.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_rademacher_positiveCrossing_inter_block_eq_mul`:
  for any measurable event $A$ of the next $r$ Boolean increments,
  $\mathbb P(S_{m-1}<0,S_m=0,B_{m,r}\in A)
   =\mathbb P(S_{m-1}<0,S_m=0)\mathbb P(B_{0,r}\in A)$.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_rademacher_negativeCrossing_inter_block_eq_mul`:
  the analogous identity for $S_{m-1}>0$.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_rademacher_crossing_symmetry`:
  the two crossing-prefix events $\{S_{m-1}<0,S_m=0\}$ and
  $\{S_{m-1}>0,S_m=0\}$ have equal probability.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_lastSignChangeIndex_eq_inter_block`:
  the joint mass of $\mu_n=m$ and a terminal block event is the sum
  of the two crossing-prefix masses multiplied by their respective
  one-sided surviving-block masses.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_rademacher_survival_reflection`:
  for a block event $A$ invariant under simultaneous sign reversal,
  $\mathbb P(A\cap C_r^+)=\mathbb P(A\cap C_r^-)$.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_terminalBlock_conditioned_identity`:
  for a reflection-invariant terminal block event $A$ and $0<m<n$,
  $\mathbb P(\mu_n=m, A)\mathbb P(C_{n-m}^+)
   =\mathbb P(\mu_n=m)\mathbb P(A\cap C_{n-m}^+)$.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_initialTerminalBlock_conditioned_identity`:
  the same equality at $m=0$ for $n>0$.

These are the prefix/suffix independence steps behind the final
simple-symmetric-walk argument on page 484 of Erwin Bolthausen,
*On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Ann. Probab. 4(3) (1976), 480--485, DOI 10.1214/aop/1176996098.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory

private lemma map_fairBoolMeasure_not :
    fairBoolMeasure.map Bool.not = fairBoolMeasure := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp : unitInterval.symm p = p := by
    apply Subtype.ext
    norm_num [unitInterval.coe_symm_eq, p]
  unfold fairBoolMeasure
  rw [map_bernoulliMeasure]
  simp only [Bool.not_false, Bool.not_true]
  unfold bernoulliMeasure
  change unitInterval.toNNReal p • Measure.dirac true +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac false =
    unitInterval.toNNReal p • Measure.dirac false +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac true
  rw [hp]
  ac_rfl

private lemma map_iidFairBool_flip :
    (iidSequenceLaw fairBoolMeasure).map (fun branch n => !branch n) =
      iidSequenceLaw fairBoolMeasure := by
  rw [iidSequenceLaw_map_coordinatewise fairBoolMeasure Bool.not
    (measurable_of_countable _), map_fairBoolMeasure_not]

private lemma measurable_flipBoolSequence :
    Measurable (fun branch : ℕ → Bool => fun k => !branch k) := by
  rw [measurable_pi_iff]
  intro k
  exact (measurable_of_countable Bool.not).comp (measurable_pi_apply k)

private lemma rademacherIncrementPath_flip (branch : ℕ → Bool) :
    rademacherIncrementPath (fun k => !branch k) =
      fun k => -rademacherIncrementPath branch k := by
  funext k
  cases h : branch k <;>
    simp [rademacherIncrementPath, rademacherOfBool, h]

/-- Finite Rademacher blocks with nonnegative partial sums. -/
def positiveSurvivesBlock (length : ℕ) : Set (Fin length → Bool) :=
  {block | FiniteSurvivesNonnegative (fun j => rademacherOfBool (block j))}

/-- Finite Rademacher blocks whose reflected partial sums are nonnegative. -/
def negativeSurvivesBlock (length : ℕ) : Set (Fin length → Bool) :=
  {block | FiniteSurvivesNonnegative (fun j => -rademacherOfBool (block j))}

private lemma measurable_blockRademacher (length : ℕ) :
    Measurable (fun block : Fin length → Bool =>
      (fun j : Fin length => rademacherOfBool (block j))) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_rademacherOfBool.comp (measurable_pi_apply j)

private lemma measurableSet_positiveSurvivesBlock (length : ℕ) :
    MeasurableSet (positiveSurvivesBlock length) :=
  (measurableSet_finiteSurvivesNonnegative length).preimage
    (measurable_blockRademacher length)

private lemma measurableSet_negativeSurvivesBlock (length : ℕ) :
    MeasurableSet (negativeSurvivesBlock length) := by
  exact (measurableSet_finiteSurvivesNonnegative length).preimage
    (measurable_pi_iff.mpr fun j =>
      (measurable_rademacherOfBool.comp (measurable_pi_apply j)).neg)

/-- Boolean finite-block survival agrees with survival of the
corresponding shifted real Rademacher walk. -/
theorem positiveSurvivesBlock_shift_iff
    (branch : ℕ → Bool) (start length : ℕ) :
    Combinatorics.Sequence.blockCoordinates start length branch ∈
      positiveSurvivesBlock length ↔
    SurvivesNonnegative length
      (fun k => rademacherIncrementPath branch (start + k)) := by
  exact finiteSurvivesNonnegative_blockCoordinates_iff
    length start (rademacherIncrementPath branch)

/-- The reflected finite-block survival equivalence. -/
theorem negativeSurvivesBlock_shift_iff
    (branch : ℕ → Bool) (start length : ℕ) :
    Combinatorics.Sequence.blockCoordinates start length branch ∈
      negativeSurvivesBlock length ↔
    SurvivesNonnegative length
      (fun k => -rademacherIncrementPath branch (start + k)) := by
  exact finiteSurvivesNonnegative_blockCoordinates_iff
    length start (fun k => -rademacherIncrementPath branch k)

/-- The all-positive Boolean block has positive mass and lies in the
nonnegative-survival event. -/
theorem positiveSurvivesBlock_probability_pos (length : ℕ) :
    0 < (iidSequenceLaw fairBoolMeasure)
      ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
        positiveSurvivesBlock length) := by
  have hsubset : {branch : ℕ → Bool |
      ∀ (k : ℕ), k < length → branch k ∈ ({true} : Set Bool)} ⊆
      (Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
        positiveSurvivesBlock length := by
    intro branch hbranch
    apply (positiveSurvivesBlock_shift_iff branch 0 length).2
    intro j
    rw [AdditivePath.displacement]
    apply Finset.sum_nonneg
    intro i hi
    have htrue : branch i = true :=
      hbranch i (lt_of_lt_of_le (Finset.mem_range.mp hi)
        (Nat.succ_le_of_lt j.isLt))
    simp [rademacherIncrementPath, rademacherOfBool, htrue]
  have hmass := iidSequenceLaw_measure_forall_lt fairBoolMeasure
    {true} (measurableSet_singleton true) length
  calc
    0 < (fairBoolMeasure {true}) ^ length := by
      rw [fairBoolMeasure_singleton]
      exact (pos_iff_ne_zero).2 (pow_ne_zero _ (by norm_num))
    _ = (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          ∀ (k : ℕ), k < length → branch k ∈ ({true} : Set Bool)} := hmass.symm
    _ ≤ (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
          positiveSurvivesBlock length) := measure_mono hsubset

private lemma positiveSurvivesBlock_flip_iff
    {length : ℕ} (block : Fin length → Bool) :
    (fun j => !block j) ∈ positiveSurvivesBlock length ↔
      block ∈ negativeSurvivesBlock length := by
  have hneg : (fun j : Fin length => rademacherOfBool (!block j)) =
      (fun j => -rademacherOfBool (block j)) := by
    funext j
    cases block j <;> simp [rademacherOfBool]
  simp only [positiveSurvivesBlock, negativeSurvivesBlock, Set.mem_ofPred_eq,
    hneg]

private lemma lastSignChangeIndex_eq_zero_iff_blockSurvival
    (branch : ℕ → Bool) (n : ℕ) :
    lastSignChangeIndex n (rademacherIncrementPath branch) = 0 ↔
      Combinatorics.Sequence.blockCoordinates 0 n branch ∈
        positiveSurvivesBlock n ∨
      Combinatorics.Sequence.blockCoordinates 0 n branch ∈
        negativeSurvivesBlock n := by
  rw [lastSignChangeIndex_eq_zero_iff,
    signStableFrom_iff_shiftedSurvival n 0
      (rademacherIncrementPath branch) (by omega)
      (by simp)]
  simp only [Nat.sub_zero]
  rw [
    ← positiveSurvivesBlock_shift_iff branch 0 n,
    ← negativeSurvivesBlock_shift_iff branch 0 n]

private lemma not_both_blockSurvivals
    (branch : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    ¬ (Combinatorics.Sequence.blockCoordinates 0 n branch ∈
        positiveSurvivesBlock n ∧
      Combinatorics.Sequence.blockCoordinates 0 n branch ∈
        negativeSurvivesBlock n) := by
  rintro ⟨hpos, hneg⟩
  have hpos' := (positiveSurvivesBlock_shift_iff branch 0 n).1 hpos
  have hneg' := (negativeSurvivesBlock_shift_iff branch 0 n).1 hneg
  have hp := hpos' ⟨0, hn⟩
  have hm := hneg' ⟨0, hn⟩
  cases h : branch 0
  · simp [AdditivePath.displacement, rademacherIncrementPath,
      rademacherOfBool, h] at hp
    norm_num at hp
  · simp [AdditivePath.displacement, rademacherIncrementPath,
      rademacherOfBool, h] at hm
    norm_num at hm

private lemma rademacher_displacement_measurable_prefix
    {k start : ℕ} (hkn : k ≤ start) :
    Measurable[sequencePrefixFiltration (E := Bool) start]
      (fun branch : ℕ → Bool =>
        AdditivePath.displacement k (rademacherIncrementPath branch)) := by
  unfold AdditivePath.displacement
  apply Finset.measurable_sum
  intro i hi
  exact measurable_rademacherOfBool.comp
    (sequenceCoordinate_measurable start
      ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hkn⟩)

/-- A negative-to-zero crossing is determined by the increment prefix
through its terminal time. -/
theorem measurableSet_rademacher_positiveCrossing_prefix
    {start : ℕ} (hstart : 0 < start) :
    MeasurableSet[sequencePrefixFiltration (E := Bool) start]
      {branch : ℕ → Bool |
        AdditivePath.displacement (start - 1)
          (rademacherIncrementPath branch) < 0 ∧
        AdditivePath.displacement start
          (rademacherIncrementPath branch) = 0} := by
  exact (measurableSet_Iio.preimage
    (rademacher_displacement_measurable_prefix (by omega))).inter
    ((measurableSet_singleton (0 : ℝ)).preimage
      (rademacher_displacement_measurable_prefix le_rfl))

/-- A positive-to-zero crossing is likewise determined by the prefix. -/
theorem measurableSet_rademacher_negativeCrossing_prefix
    {start : ℕ} (hstart : 0 < start) :
    MeasurableSet[sequencePrefixFiltration (E := Bool) start]
      {branch : ℕ → Bool |
        0 < AdditivePath.displacement (start - 1)
          (rademacherIncrementPath branch) ∧
        AdditivePath.displacement start
          (rademacherIncrementPath branch) = 0} := by
  exact (measurableSet_Ioi.preimage
    (rademacher_displacement_measurable_prefix (by omega))).inter
    ((measurableSet_singleton (0 : ℝ)).preimage
      (rademacher_displacement_measurable_prefix le_rfl))

/-- Reflection of every Rademacher step exchanges the two possible
directions of crossing into zero and preserves the IID fair-Boolean law. -/
theorem measure_rademacher_crossing_symmetry
    {start : ℕ} (hstart : 0 < start) :
    (iidSequenceLaw fairBoolMeasure)
      {branch : ℕ → Bool |
        AdditivePath.displacement (start - 1)
          (rademacherIncrementPath branch) < 0 ∧
        AdditivePath.displacement start
          (rademacherIncrementPath branch) = 0} =
    (iidSequenceLaw fairBoolMeasure)
      {branch : ℕ → Bool |
        0 < AdditivePath.displacement (start - 1)
          (rademacherIncrementPath branch) ∧
        AdditivePath.displacement start
          (rademacherIncrementPath branch) = 0} := by
  let flip : (ℕ → Bool) → (ℕ → Bool) := fun branch k => !branch k
  let negativeCrossing : Set (ℕ → Bool) :=
    {branch | AdditivePath.displacement (start - 1)
      (rademacherIncrementPath branch) < 0 ∧
      AdditivePath.displacement start (rademacherIncrementPath branch) = 0}
  let positiveCrossing : Set (ℕ → Bool) :=
    {branch | 0 < AdditivePath.displacement (start - 1)
      (rademacherIncrementPath branch) ∧
      AdditivePath.displacement start (rademacherIncrementPath branch) = 0}
  have hflip : flip ⁻¹' negativeCrossing = positiveCrossing := by
    ext branch
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, negativeCrossing,
      positiveCrossing, flip, rademacherIncrementPath_flip,
      AdditivePath.displacement_neg]
    constructor
    · rintro ⟨hneg, hzero⟩
      constructor <;> linarith
    · rintro ⟨hpos, hzero⟩
      constructor <;> linarith
  change (iidSequenceLaw fairBoolMeasure) negativeCrossing =
    (iidSequenceLaw fairBoolMeasure) positiveCrossing
  calc
    (iidSequenceLaw fairBoolMeasure) negativeCrossing =
        ((iidSequenceLaw fairBoolMeasure).map flip) negativeCrossing := by
      rw [show (iidSequenceLaw fairBoolMeasure).map flip =
        iidSequenceLaw fairBoolMeasure from map_iidFairBool_flip]
    _ = (iidSequenceLaw fairBoolMeasure) (flip ⁻¹' negativeCrossing) :=
      Measure.map_apply measurable_flipBoolSequence
        ((sequencePrefixFiltration (E := Bool)).le start _
          (measurableSet_rademacher_positiveCrossing_prefix hstart))
    _ = (iidSequenceLaw fairBoolMeasure) positiveCrossing := by rw [hflip]

/-- Under the fair-Boolean law, reflection exchanges positive and
negative survival while preserving any reflection-invariant block event. -/
theorem measure_rademacher_survival_reflection
    (length : ℕ) (event : Set (Fin length → Bool))
    (hevent : MeasurableSet event)
    (hinvariant : ∀ block : Fin length → Bool,
      (fun j => !block j) ∈ event ↔ block ∈ event) :
    (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
          (event ∩ positiveSurvivesBlock length)) =
      (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
          (event ∩ negativeSurvivesBlock length)) := by
  let flip : (ℕ → Bool) → (ℕ → Bool) := fun branch k => !branch k
  let positiveEvent : Set (ℕ → Bool) :=
    (Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
      (event ∩ positiveSurvivesBlock length)
  let negativeEvent : Set (ℕ → Bool) :=
    (Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹'
      (event ∩ negativeSurvivesBlock length)
  have hset : flip ⁻¹' positiveEvent = negativeEvent := by
    ext branch
    let block := Combinatorics.Sequence.blockCoordinates 0 length branch
    change (fun j => !block j) ∈ event ∩ positiveSurvivesBlock length ↔
      block ∈ event ∩ negativeSurvivesBlock length
    simp only [Set.mem_inter_iff, hinvariant block,
      positiveSurvivesBlock_flip_iff block]
  change (iidSequenceLaw fairBoolMeasure) positiveEvent =
    (iidSequenceLaw fairBoolMeasure) negativeEvent
  calc
    (iidSequenceLaw fairBoolMeasure) positiveEvent =
        ((iidSequenceLaw fairBoolMeasure).map flip) positiveEvent := by
      rw [show (iidSequenceLaw fairBoolMeasure).map flip =
        iidSequenceLaw fairBoolMeasure from map_iidFairBool_flip]
    _ = (iidSequenceLaw fairBoolMeasure) (flip ⁻¹' positiveEvent) :=
      Measure.map_apply measurable_flipBoolSequence
        ((hevent.inter (measurableSet_positiveSurvivesBlock length)).preimage
          (measurable_blockCoordinates 0 length))
    _ = (iidSequenceLaw fairBoolMeasure) negativeEvent := by rw [hset]

/-- A negative-to-zero prefix crossing is independent of every
measurable event of the following IID Boolean block. -/
theorem measure_rademacher_positiveCrossing_inter_block_eq_mul
    (start length : ℕ) (hstart : 0 < start)
    (event : Set (Fin length → Bool)) (hevent : MeasurableSet event) :
    (iidSequenceLaw fairBoolMeasure)
        ({branch : ℕ → Bool |
          AdditivePath.displacement (start - 1)
            (rademacherIncrementPath branch) < 0 ∧
          AdditivePath.displacement start
            (rademacherIncrementPath branch) = 0} ∩
          (Combinatorics.Sequence.blockCoordinates start length) ⁻¹' event) =
      (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          AdditivePath.displacement (start - 1)
            (rademacherIncrementPath branch) < 0 ∧
          AdditivePath.displacement start
            (rademacherIncrementPath branch) = 0} *
        (iidSequenceLaw fairBoolMeasure)
          ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹' event) := by
  exact iidSequenceLaw_measure_prefix_inter_block_eq_mul
    fairBoolMeasure start length _
      (measurableSet_rademacher_positiveCrossing_prefix hstart) event hevent

/-- The corresponding factorization for a positive-to-zero prefix. -/
theorem measure_rademacher_negativeCrossing_inter_block_eq_mul
    (start length : ℕ) (hstart : 0 < start)
    (event : Set (Fin length → Bool)) (hevent : MeasurableSet event) :
    (iidSequenceLaw fairBoolMeasure)
        ({branch : ℕ → Bool |
          0 < AdditivePath.displacement (start - 1)
            (rademacherIncrementPath branch) ∧
          AdditivePath.displacement start
            (rademacherIncrementPath branch) = 0} ∩
          (Combinatorics.Sequence.blockCoordinates start length) ⁻¹' event) =
      (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          0 < AdditivePath.displacement (start - 1)
            (rademacherIncrementPath branch) ∧
          AdditivePath.displacement start
            (rademacherIncrementPath branch) = 0} *
        (iidSequenceLaw fairBoolMeasure)
          ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹' event) := by
  exact iidSequenceLaw_measure_prefix_inter_block_eq_mul
    fairBoolMeasure start length _
      (measurableSet_rademacher_negativeCrossing_prefix hstart) event hevent

/-- The finite last-sign-change event splits into two independent
crossing-prefix and one-sided-tail events. -/
theorem measure_lastSignChangeIndex_eq_inter_block
    (n start : ℕ) (hstart : 0 < start) (hbefore : start < n)
    (event : Set (Fin (n - start) → Bool)) (hevent : MeasurableSet event) :
    (iidSequenceLaw fairBoolMeasure)
        ({branch : ℕ → Bool |
          lastSignChangeIndex n (rademacherIncrementPath branch) = start} ∩
          (Combinatorics.Sequence.blockCoordinates start (n - start)) ⁻¹' event) =
      (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          AdditivePath.displacement (start - 1)
            (rademacherIncrementPath branch) < 0 ∧
          AdditivePath.displacement start
            (rademacherIncrementPath branch) = 0} *
        (iidSequenceLaw fairBoolMeasure)
          ((Combinatorics.Sequence.blockCoordinates 0 (n - start)) ⁻¹'
            (event ∩ positiveSurvivesBlock (n - start))) +
      (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          0 < AdditivePath.displacement (start - 1)
            (rademacherIncrementPath branch) ∧
          AdditivePath.displacement start
            (rademacherIncrementPath branch) = 0} *
        (iidSequenceLaw fairBoolMeasure)
          ((Combinatorics.Sequence.blockCoordinates 0 (n - start)) ⁻¹'
            (event ∩ negativeSurvivesBlock (n - start))) := by
  let block := Combinatorics.Sequence.blockCoordinates (E := Bool) start (n - start)
  let posPrefix : Set (ℕ → Bool) :=
    {branch | AdditivePath.displacement (start - 1)
      (rademacherIncrementPath branch) < 0 ∧
      AdditivePath.displacement start (rademacherIncrementPath branch) = 0}
  let negPrefix : Set (ℕ → Bool) :=
    {branch | 0 < AdditivePath.displacement (start - 1)
      (rademacherIncrementPath branch) ∧
      AdditivePath.displacement start (rademacherIncrementPath branch) = 0}
  let posEvent := posPrefix ∩
    block ⁻¹' (event ∩ positiveSurvivesBlock (n - start))
  let negEvent := negPrefix ∩
    block ⁻¹' (event ∩ negativeSurvivesBlock (n - start))
  have heq : {branch : ℕ → Bool |
      lastSignChangeIndex n (rademacherIncrementPath branch) = start} ∩
      block ⁻¹' event = posEvent ∪ negEvent := by
    ext branch
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_union, posEvent, negEvent, posPrefix, negPrefix]
    rw [rademacher_lastSignChangeIndex_eq_iff_crossing branch n start
      hstart hbefore]
    simp only [block]
    rw [positiveSurvivesBlock_shift_iff branch start (n - start),
      negativeSurvivesBlock_shift_iff branch start (n - start)]
    tauto
  have hposMeas : MeasurableSet posEvent := by
    apply MeasurableSet.inter
    · exact (sequencePrefixFiltration (E := Bool)).le start _
        (measurableSet_rademacher_positiveCrossing_prefix hstart)
    · exact (hevent.inter (measurableSet_positiveSurvivesBlock _)).preimage
        (measurable_blockCoordinates start (n - start))
  have hnegMeas : MeasurableSet negEvent := by
    apply MeasurableSet.inter
    · exact (sequencePrefixFiltration (E := Bool)).le start _
        (measurableSet_rademacher_negativeCrossing_prefix hstart)
    · exact (hevent.inter (measurableSet_negativeSurvivesBlock _)).preimage
        (measurable_blockCoordinates start (n - start))
  have hdisj : Disjoint posEvent negEvent := by
    apply Set.disjoint_left.mpr
    intro branch hpos hneg
    exact (lt_asymm hpos.1.1) hneg.1.1
  rw [heq, measure_union hdisj hnegMeas]
  rw [show posEvent = posPrefix ∩
      block ⁻¹' (event ∩ positiveSurvivesBlock (n - start)) from rfl,
    show negEvent = negPrefix ∩
      block ⁻¹' (event ∩ negativeSurvivesBlock (n - start)) from rfl]
  rw [measure_rademacher_positiveCrossing_inter_block_eq_mul start
      (n - start) hstart _
      (hevent.inter (measurableSet_positiveSurvivesBlock _)),
    measure_rademacher_negativeCrossing_inter_block_eq_mul start
      (n - start) hstart _
      (hevent.inter (measurableSet_negativeSurvivesBlock _))]

/-- Cross-multiplied conditional-law identity for the terminal
absolute-path events, which are invariant under flipping all steps.
The factors are the survival probabilities of a fresh block. -/
theorem measure_terminalBlock_conditioned_identity
    (n start : ℕ) (hstart : 0 < start) (hbefore : start < n)
    (event : Set (Fin (n - start) → Bool)) (hevent : MeasurableSet event)
    (hinvariant : ∀ block : Fin (n - start) → Bool,
      (fun j => !block j) ∈ event ↔ block ∈ event) :
    (iidSequenceLaw fairBoolMeasure)
        ({branch : ℕ → Bool |
          lastSignChangeIndex n (rademacherIncrementPath branch) = start} ∩
          (Combinatorics.Sequence.blockCoordinates start (n - start)) ⁻¹' event) *
      (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 (n - start)) ⁻¹'
          positiveSurvivesBlock (n - start)) =
    (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          lastSignChangeIndex n (rademacherIncrementPath branch) = start} *
      (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 (n - start)) ⁻¹'
          (event ∩ positiveSurvivesBlock (n - start))) := by
  let P := iidSequenceLaw fairBoolMeasure
  let prefixMass : ℝ≥0∞ := P
    {branch : ℕ → Bool |
      AdditivePath.displacement (start - 1)
        (rademacherIncrementPath branch) < 0 ∧
      AdditivePath.displacement start
        (rademacherIncrementPath branch) = 0}
  let survivingMass : ℝ≥0∞ := P
    ((Combinatorics.Sequence.blockCoordinates 0 (n - start)) ⁻¹'
      positiveSurvivesBlock (n - start))
  let eventMass : ℝ≥0∞ := P
    ((Combinatorics.Sequence.blockCoordinates 0 (n - start)) ⁻¹'
      (event ∩ positiveSurvivesBlock (n - start)))
  have hprefix := measure_rademacher_crossing_symmetry hstart
  have heventReflect := measure_rademacher_survival_reflection
    (n - start) event hevent hinvariant
  have hsurviveReflect := measure_rademacher_survival_reflection
    (n - start) Set.univ MeasurableSet.univ (by simp)
  simp only [Set.univ_inter] at hsurviveReflect
  have hjoint := measure_lastSignChangeIndex_eq_inter_block
    n start hstart hbefore event hevent
  rw [← hprefix, ← heventReflect] at hjoint
  change P
      ({branch : ℕ → Bool |
        lastSignChangeIndex n (rademacherIncrementPath branch) = start} ∩
        (Combinatorics.Sequence.blockCoordinates start (n - start)) ⁻¹' event) =
      prefixMass * eventMass + prefixMass * eventMass at hjoint
  have hwhole := measure_lastSignChangeIndex_eq_inter_block
    n start hstart hbefore Set.univ MeasurableSet.univ
  simp only [Set.inter_univ, Set.preimage_univ, Set.univ_inter] at hwhole
  rw [← hprefix, ← hsurviveReflect] at hwhole
  change P
      {branch : ℕ → Bool |
        lastSignChangeIndex n (rademacherIncrementPath branch) = start} =
      prefixMass * survivingMass + prefixMass * survivingMass at hwhole
  change P
      ({branch : ℕ → Bool |
        lastSignChangeIndex n (rademacherIncrementPath branch) = start} ∩
        (Combinatorics.Sequence.blockCoordinates start (n - start)) ⁻¹' event) *
      survivingMass =
    P {branch : ℕ → Bool |
      lastSignChangeIndex n (rademacherIncrementPath branch) = start} *
      eventMass
  rw [hjoint, hwhole]
  ring

/-- The initial terminal segment, selected by `μₙ = 0`, has the same
survival-conditioned absolute-block law. The two possible signs are
disjoint because the first Rademacher step is strictly positive or
strictly negative. -/
theorem measure_initialTerminalBlock_conditioned_identity
    (n : ℕ) (hn : 0 < n)
    (event : Set (Fin n → Bool)) (hevent : MeasurableSet event)
    (hinvariant : ∀ block : Fin n → Bool,
      (fun j => !block j) ∈ event ↔ block ∈ event) :
    (iidSequenceLaw fairBoolMeasure)
        ({branch : ℕ → Bool |
          lastSignChangeIndex n (rademacherIncrementPath branch) = 0} ∩
          (Combinatorics.Sequence.blockCoordinates 0 n) ⁻¹' event) *
      (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 n) ⁻¹'
          positiveSurvivesBlock n) =
    (iidSequenceLaw fairBoolMeasure)
        {branch : ℕ → Bool |
          lastSignChangeIndex n (rademacherIncrementPath branch) = 0} *
      (iidSequenceLaw fairBoolMeasure)
        ((Combinatorics.Sequence.blockCoordinates 0 n) ⁻¹'
          (event ∩ positiveSurvivesBlock n)) := by
  let P := iidSequenceLaw fairBoolMeasure
  let block := Combinatorics.Sequence.blockCoordinates (E := Bool) 0 n
  let positive : Set (ℕ → Bool) := block ⁻¹' positiveSurvivesBlock n
  let negative : Set (ℕ → Bool) := block ⁻¹' negativeSurvivesBlock n
  let selected : Set (ℕ → Bool) :=
    {branch | lastSignChangeIndex n (rademacherIncrementPath branch) = 0}
  let blockEvent : Set (ℕ → Bool) := block ⁻¹' event
  have hselected : selected = positive ∪ negative := by
    ext branch
    simp only [selected, positive, negative, block, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_preimage]
    exact lastSignChangeIndex_eq_zero_iff_blockSurvival branch n
  have hdisj : Disjoint positive negative := by
    apply Set.disjoint_left.mpr
    intro branch hpos hneg
    exact not_both_blockSurvivals branch hn ⟨hpos, hneg⟩
  have hnegativeMeas : MeasurableSet negative :=
    (measurableSet_negativeSurvivesBlock n).preimage
      (measurable_blockCoordinates 0 n)
  have hnegativeEventMeas : MeasurableSet (blockEvent ∩ negative) :=
    (hevent.inter (measurableSet_negativeSurvivesBlock n)).preimage
      (measurable_blockCoordinates 0 n)
  have hdisjEvent : Disjoint (blockEvent ∩ positive)
      (blockEvent ∩ negative) := by
    apply Set.disjoint_left.mpr
    intro branch hpos hneg
    exact (Set.disjoint_left.mp hdisj) hpos.2 hneg.2
  have hwhole : P selected = P positive + P negative := by
    rw [hselected, measure_union hdisj hnegativeMeas]
  have hjoinSet : selected ∩ blockEvent =
      (blockEvent ∩ positive) ∪ (blockEvent ∩ negative) := by
    rw [hselected]
    ext branch
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have hjoint : P (selected ∩ blockEvent) =
      P (blockEvent ∩ positive) + P (blockEvent ∩ negative) := by
    rw [hjoinSet, measure_union hdisjEvent hnegativeEventMeas]
  have hreflect := measure_rademacher_survival_reflection
    n event hevent hinvariant
  have hreflectUniv := measure_rademacher_survival_reflection
    n Set.univ MeasurableSet.univ (by simp)
  simp only [Set.univ_inter] at hreflectUniv
  change P (blockEvent ∩ positive) = P (blockEvent ∩ negative) at hreflect
  change P positive = P negative at hreflectUniv
  rw [← hreflect] at hjoint
  rw [← hreflectUniv] at hwhole
  change P (selected ∩ blockEvent) * P positive =
    P selected * P (blockEvent ∩ positive)
  rw [hjoint, hwhole]
  ring

end ProbabilityTheory.RandomWalk

end
