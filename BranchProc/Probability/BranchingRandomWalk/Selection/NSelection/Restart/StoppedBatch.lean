/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
public import BranchProc.Probability.Sequence.IID.StoppingTime
public import BranchProc.Probability.Process.HittingTime.Declarations
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.Batch

/-!
# IID joint marks of the actual generation-batch restart

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped`:
* `run` is the existing measurable repaired selection run from zero;
  `run_adapted` proves it uses only batches strictly before its generation.
* `run_eq_infiniteOffspringRun` identifies it with the original run on
  lawful batches, so no alternative selection mechanism is used.
* `maximum` and `maximum_adapted` give its maximal particle position.
* `crossingTime` and `crossingTime_isStoppingTime` give first strict whole-slice
  crossing of c*j, using the existing first-declaration construction.
* `duration`, `duration_coe`, `duration_isStoppingTime` give min(tau,H).
* `duration_le`, `duration_pos` give 0<T<=H when H>0;
  `maximum_lt_of_crossingTime_le` includes success at tau=H.
* `mark`, `mark_measurable_stopped` give the joint duration/maximal endpoint
  observation in the native stopped sigma-algebra.
* `stoppedShift_iterate_eq`, `mark_snd_eq_cycleState_increment`,
  `mark_fst_eq_cycleState_increment` identify the marks with the cumulative
  clock and reset displacement of `Restart.cycleState` on lawful rows.
* `duration_integrable`, `one_le_mean_duration` give finite mean duration
  and E[T]>=1 for H>0. `abs_mark_snd_le` bounds the actual cycle displacement
  by the full H-step leftmost-child envelope sum on lawful ordered rows.
* `marks_independent` and `mark_identDistrib` prove the complete joint marks
  IID under the canonical generation-batch product law, with no supplied
  independence premise or offspring moment.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19, reflected to left selection. Repair is the
existing measurable total definition, inactive almost surely on lawful
nonempty finite-weight batches. This module proves the stopped-row mark law;
comparison and source probability estimates still require that identification.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory

variable {N : ℕ}
noncomputable def run (j : ℕ) (rows : GenerationEnvironment N) : Fin N → ℝ :=
  measurableRepairedInfiniteOffspringRun j ((fun _ => 0),rows)

private theorem run_invariant (j : ℕ) (rows other : GenerationEnvironment N)
    (heq : ∀ t<j, rows t=other t) : run j rows=run j other := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold run measurableRepairedInfiniteOffspringRun
    rw [show measurableRepairedInfiniteOffspringRun j ((fun _ => 0),rows) =
      measurableRepairedInfiniteOffspringRun j ((fun _ => 0),other) from
      ih (fun t ht => heq t (by omega))]
    dsimp only
    rw [heq j (by omega)]

/-- The generation-j population uses exactly the strict batch prefix. -/
theorem run_adapted (j : ℕ) :
    Measurable[sequencePrefixFiltration (E := GenerationBatch N) j] (run (N := N) j) := by
  have hm : Measurable (run (N := N) j) :=
    (measurable_measurableRepairedInfiniteOffspringRun j).comp
      (measurable_const.prodMk measurable_id)
  intro A hA
  apply measurableSet_sequencePrefixFiltration_of_invariant j (hA.preimage hm)
  intro rows other heq
  change (run j rows ∈ A ↔ run j other ∈ A)
  rw [run_invariant j rows other heq]

/-- On lawful batches the existing measurable repair does nothing. -/
theorem run_eq_infiniteOffspringRun (rows : GenerationEnvironment N)
    (hgood : ∀ t, IsGoodInfiniteOffspringBatch (rows t)) (j : ℕ) :
    run j rows = infiniteOffspringRun rows hgood (fun _ => 0) j := by
  rw [run,measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
  have heq : (fun t => repairGenerationBatch (rows t)) = rows := by
    funext t
    exact repairGenerationBatch_eq_of_isGood (rows t) (hgood t)
  exact infiniteOffspringRun_congr _ rows heq _ hgood _ j

noncomputable def maximum (hN : 0 < N) (j : ℕ) (rows : GenerationEnvironment N) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩) (run j rows)

theorem maximum_adapted (hN : 0 < N) (j : ℕ) :
    Measurable[sequencePrefixFiltration (E := GenerationBatch N) j] (maximum hN j) := by
  let _ : MeasurableSpace (GenerationEnvironment N) :=
    sequencePrefixFiltration (E := GenerationBatch N) j
  have hm := Finset.measurable_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩)
    (fun i _ => (measurable_pi_apply i).comp (run_adapted (N := N) j))
  convert hm using 1
  funext rows
  simp [maximum,Finset.sup'_apply]

noncomputable def crossingTime (hN : 0 < N) (c : ℝ) : GenerationEnvironment N → WithTop ℕ :=
  firstDeclaredSuccess (fun j => {rows | maximum hN j rows < c*j})

theorem crossingTime_isStoppingTime (hN : 0 < N) (c : ℝ) :
    IsStoppingTime (sequencePrefixFiltration (E := GenerationBatch N)) (crossingTime hN c) :=
  firstDeclaredSuccess_isStoppingTime _ _ (fun j =>
    measurableSet_lt (maximum_adapted hN j) measurable_const)

noncomputable def duration (hN : 0 < N) (H : ℕ) (c : ℝ)
    (rows : GenerationEnvironment N) : ℕ :=
  (min (crossingTime hN c rows) (H : WithTop ℕ)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

@[simp] theorem duration_coe (hN : 0 < N) (H : ℕ) (c : ℝ)
    (rows : GenerationEnvironment N) :
    (duration hN H c rows : WithTop ℕ) = min (crossingTime hN c rows) H :=
  WithTop.coe_untop _ _

theorem duration_isStoppingTime (hN : 0 < N) (H : ℕ) (c : ℝ) :
    IsStoppingTime (sequencePrefixFiltration (E := GenerationBatch N))
      (fun rows => (duration hN H c rows : WithTop ℕ)) := by
  convert (crossingTime_isStoppingTime hN c).min
    (isStoppingTime_const (sequencePrefixFiltration (E := GenerationBatch N)) H) using 1
  funext rows
  exact duration_coe hN H c rows

theorem duration_le (hN : 0 < N) (H : ℕ) (c : ℝ) (rows : GenerationEnvironment N) :
    duration hN H c rows ≤ H := by
  have h := min_le_right (crossingTime hN c rows) (H : WithTop ℕ)
  rw [← duration_coe] at h
  exact_mod_cast h

theorem duration_pos (hN : 0 < N) (H : ℕ) (hH : 0 < H) (c : ℝ)
    (rows : GenerationEnvironment N) : 0 < duration hN H c rows := by
  by_contra hn
  have hz : duration hN H c rows = 0 := by omega
  have hmin : min (crossingTime hN c rows) (H : WithTop ℕ) ≤ (0 : WithTop ℕ) := by
    rw [← duration_coe,hz]
    rfl
  rcases min_le_iff.mp hmin with hτ | hH0
  · obtain ⟨j,hj,hcross⟩ := (firstDeclaredSuccess_le_iff
      (fun j => {rows | maximum hN j rows < c*j}) rows 0).mp hτ
    have hj0 : j=0 := by omega
    subst j
    simp [maximum,run,measurableRepairedInfiniteOffspringRun] at hcross
  · have : H ≤ 0 := by exact_mod_cast hH0
    omega

/-- A crossing at the deadline is successful, not a failed cycle. -/
theorem maximum_lt_of_crossingTime_le (hN : 0 < N) (H : ℕ) (c : ℝ)
    (rows : GenerationEnvironment N) (hτ : crossingTime hN c rows ≤ H) :
    maximum hN (duration hN H c rows) rows < c*duration hN H c rows := by
  have he : (duration hN H c rows : WithTop ℕ) = crossingTime hN c rows := by
    rw [duration_coe,min_eq_left hτ]
  exact ((firstDeclaredSuccess_eq_iff
    (fun j => {rows | maximum hN j rows < c*j}) rows
    (duration hN H c rows)).mp he.symm).1

noncomputable def mark (hN : 0 < N) (H : ℕ) (c : ℝ)
    (rows : GenerationEnvironment N) : ℕ × ℝ :=
  (duration hN H c rows,maximum hN (duration hN H c rows) rows)

/-- Both duration and reset displacement are observable at the actual cycle
end; the fresh-tail theorem adds no independent-cycle hypothesis. -/
theorem mark_measurable_stopped (hN : 0 < N) (H : ℕ) (c : ℝ) :
    Measurable[(duration_isStoppingTime hN H c).measurableSpace] (mark hN H c) := by
  have ht := duration_isStoppingTime hN H c
  have hd : Measurable[ht.measurableSpace] (duration hN H c) := by
    apply measurable_of_Iic
    intro n
    simpa only [Set.preimage,Set.mem_Iic,← WithTop.coe_natCast,
      Nat.cast_id,WithTop.coe_le_coe] using ht.measurableSet_le' n
  have ha : StronglyAdapted (sequencePrefixFiltration (E := GenerationBatch N))
      (maximum hN) := fun j => (maximum_adapted hN j).stronglyMeasurable
  have hp := measurable_stoppedValue ha.isStronglyProgressive_of_discrete ht
  have hp' : Measurable[ht.measurableSpace]
      (fun rows => maximum hN (duration hN H c rows) rows) := by
    convert hp using 1
    funext rows
    change maximum hN (duration hN H c rows) rows =
      maximum hN ((duration hN H c rows : WithTop ℕ).untopA) rows
    congr 1
  exact hd.prodMk hp'

/-- All successive duration/displacement pairs are mutually independent. -/
theorem marks_independent (hN : 0 < N) (H : ℕ) (c : ℝ)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] :
    iIndepFun (fun k rows => mark hN H c
      ((fun rows n => rows (duration hN H c rows+n))^[k] rows))
      (generationEnvironmentLaw μ N) := by
  exact iIndepFun_stoppedCycleMarks (generationBatchLaw μ N) (duration hN H c)
    (duration_isStoppingTime hN H c) (mark hN H c) (mark_measurable_stopped hN H c)

/-- The joint law, including dependence within each pair, is the first-cycle law. -/
theorem mark_identDistrib (hN : 0 < N) (H : ℕ) (c : ℝ)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] (k : ℕ) :
    IdentDistrib (fun rows => mark hN H c
      ((fun rows n => rows (duration hN H c rows+n))^[k] rows)) (mark hN H c)
      (generationEnvironmentLaw μ N) (generationEnvironmentLaw μ N) := by
  exact identDistrib_stoppedCycleMark (generationBatchLaw μ N) (duration hN H c)
    (duration_isStoppingTime hN H c) (mark hN H c)
    ((mark_measurable_stopped hN H c).mono
      (duration_isStoppingTime hN H c).measurableSpace_le le_rfl) k

/-- The repeated stopped shift reads precisely the batches after the cumulative
clock of the already constructed same-row reset process. -/
theorem stoppedShift_iterate_eq (hN : 0 < N) (H : ℕ) (c : ℝ) (initialPosition : ℝ)
    (rows : GenerationEnvironment N) (hgood : ∀ t, IsGoodInfiniteOffspringBatch (rows t))
    (k : ℕ) :
    (fun rows n => rows (duration hN H c rows+n))^[k] rows =
      fun t => rows ((Restart.cycleState hN rows hgood initialPosition
        (fun s => duration hN H c (fun t => rows (s+t))) k).1+t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    funext t
    rw [Restart.cycleState_time_succ]
    simp only [Nat.add_assoc]

/-- The IID displacement mark is exactly the increment of the reset position,
not a separate test-particle displacement. -/
theorem mark_snd_eq_cycleState_increment (hN : 0 < N) (H : ℕ) (c : ℝ) (initialPosition : ℝ)
    (rows : GenerationEnvironment N) (hgood : ∀ t, IsGoodInfiniteOffspringBatch (rows t))
    (k : ℕ) :
    (mark hN H c ((fun rows n => rows (duration hN H c rows+n))^[k] rows)).2 =
      (Restart.cycleState hN rows hgood initialPosition
        (fun s => duration hN H c (fun t => rows (s+t))) (k+1)).2 -
      (Restart.cycleState hN rows hgood initialPosition
        (fun s => duration hN H c (fun t => rows (s+t))) k).2 := by
  rw [stoppedShift_iterate_eq hN H c initialPosition rows hgood k,Restart.cycleState_increment]
  let s := (Restart.cycleState hN rows hgood initialPosition
    (fun s => duration hN H c (fun t => rows (s+t))) k).1
  change Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0,hN⟩ : Fin N)⟩)
    (run (duration hN H c (fun t => rows (s+t))) (fun t => rows (s+t))) = _
  rw [run_eq_infiniteOffspringRun _ (fun t => hgood (s+t))]

/-- The first component of each joint IID mark is its actual clock increment. -/
theorem mark_fst_eq_cycleState_increment (hN : 0 < N) (H : ℕ) (c : ℝ) (initialPosition : ℝ)
    (rows : GenerationEnvironment N) (hgood : ∀ t, IsGoodInfiniteOffspringBatch (rows t))
    (k : ℕ) :
    (mark hN H c ((fun rows n => rows (duration hN H c rows+n))^[k] rows)).1 =
      (Restart.cycleState hN rows hgood initialPosition
        (fun s => duration hN H c (fun t => rows (s+t))) (k+1)).1 -
      (Restart.cycleState hN rows hgood initialPosition
        (fun s => duration hN H c (fun t => rows (s+t))) k).1 := by
  rw [stoppedShift_iterate_eq hN H c initialPosition rows hgood k,Restart.cycleState_time_succ]
  exact (Nat.add_sub_cancel_left _ _).symm

/-- The cycle clock has a finite mean under every finite row law. -/
theorem duration_integrable (hN : 0 < N) (H : ℕ) (c : ℝ)
    (P : Measure (GenerationEnvironment N)) [IsFiniteMeasure P] :
    Integrable (fun rows => (duration hN H c rows : ℝ)) P := by
  have hm := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_natStoppingTime _ (duration_isStoppingTime hN H c))
  apply Integrable.of_bound hm.aestronglyMeasurable (H : ℝ)
  exact Filter.Eventually.of_forall fun rows => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    change (duration hN H c rows : ℝ) ≤ (H : ℝ)
    exact_mod_cast duration_le hN H c rows

/-- Positive horizons give positive mean cycle duration without a supplied premise. -/
theorem one_le_mean_duration (hN : 0 < N) (H : ℕ) (hH : 0 < H) (c : ℝ)
    (P : Measure (GenerationEnvironment N)) [IsProbabilityMeasure P] :
    (1 : ℝ) ≤ ∫ rows, (duration hN H c rows : ℝ) ∂P := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (duration_integrable hN H c P)
    (Filter.Eventually.of_forall fun rows => show (1 : ℝ) ≤ duration hN H c rows by
      exact_mod_cast duration_pos hN H hH c rows)
  simpa using h

/-- The actual first-cycle displacement is bounded by the full horizon's
leftmost-child envelope sum, even on the true failure event tau>H. -/
theorem abs_mark_snd_le (hN : 0 < N) (H : ℕ) (c : ℝ)
    (rows : GenerationEnvironment N) (hgood : ∀ t, IsGoodInfiniteOffspringBatch (rows t))
    (hordered : ∀ t i, (rows t i).IsOrderedBy realPotential)
    (hfirst : ∀ t i, survive (rows t i) 0) :
    |(mark hN H c rows).2| ≤
      ∑ t ∈ Finset.range H, infiniteOffspringBatchSlotZeroNorm hN (rows t) := by
  let d := fun s => duration hN H c (fun t => rows (s+t))
  have hb := Restart.abs_cycleState_increment_le hN rows hgood 0 hordered hfirst d 0
  have he := mark_snd_eq_cycleState_increment hN H c 0 rows hgood 0
  simp only [Function.iterate_zero_apply] at he
  rw [← he] at hb
  have hb' : |(mark hN H c rows).2| ≤
      ∑ t ∈ Finset.range (duration hN H c rows),
        infiniteOffspringBatchSlotZeroNorm hN (rows t) := by
    simpa only [Restart.cycleState_zero,Nat.zero_add,d] using hb
  apply hb'.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (duration_le hN H c rows))
  intro t ht hnot
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun i : Fin N => |value' (rows t i) 0|) (Finset.mem_univ ⟨0,hN⟩))

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
