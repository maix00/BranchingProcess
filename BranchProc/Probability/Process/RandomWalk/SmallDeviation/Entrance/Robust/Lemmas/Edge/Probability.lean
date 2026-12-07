/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Conditioned.Transition.Event
import BranchProc.Probability.Sequence.IID.Blocks.Prefix
import BranchProc.Probability.Process.RandomWalk.Path.Basic
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Robust.Lemmas.Edge.Geometry
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Robust.Event

namespace BranchProc
/-!
# Proof support for the robust entrance window at both edges

## Internal proof declarations

The supporting lemmas in this file are:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance.measure_robustMovingTransitionEvent_ge_positivePrefix_mul_transition`:
  from $x\in[0,\Delta/12]$, the entrance probability is at least
  $\nu([a,b])^m\mathbb P(D_{N,\Delta})$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance.measure_robustMovingTransitionEvent_ge_negativePrefix_mul_reflectedTransition`:
  from $x\in[11\Delta/12,\Delta]$, the reflected increment law gives the
  analogous product lower bound.

These are the independent-prefix products used in the proof of Wang
Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite
Offspring* (master's thesis, Fudan University, 2026), Chapter 3, Lemma 3.5,
using the transition estimate in Appendix A.2, Lemma A.7 and the robust
terminal interval required by the first staircase block.
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Entrance
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Conditioned

/-- Independence of a fixed bounded prefix and the subsequent transition
block, in the product form used in Wang Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (master's thesis, Fudan
University, 2026), Appendix A.2, Lemma A.7. -/
lemma measure_prefixWindow_and_shiftedTransition
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (window : Set ℝ) (hwindow : MeasurableSet window)
    (m n : ℕ) (width : ℝ) :
    iidSequenceLaw ν
        {increment | (∀ k < m, increment k ∈ window) ∧
          (fun k => increment (m + k)) ∈
            nonnegativeTransitionEvent n width} =
      (ν window) ^ m *
        iidSequenceLaw ν (nonnegativeTransitionEvent n width) := by
  let prefixEvent : Set (Fin m → ℝ) := {block | ∀ k : Fin m, block k ∈ window}
  let pastSet : Set (ℕ → ℝ) := {increment | ∀ k < m, increment k ∈ window}
  have hprefix : MeasurableSet prefixEvent := by
    rw [show prefixEvent = ⋂ k : Fin m, {block : Fin m → ℝ | block k ∈ window} by
      ext block
      simp [prefixEvent]]
    exact MeasurableSet.iInter fun k : Fin m =>
      hwindow.preimage (measurable_pi_apply k)
  have hpast : MeasurableSet[sequencePrefixFiltration (E := ℝ) m] pastSet := by
    rw [sequencePrefixFiltration_eq_comap_blockCoordinates m]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨prefixEvent, hprefix, by
      ext increment
      simp [prefixEvent, pastSet, Combinatorics.Sequence.blockCoordinates, Fin.forall_iff]⟩
  have h := iidSequenceLaw_measure_prefix_inter_tail_eq_mul ν m pastSet
    (nonnegativeTransitionEvent n width) hpast
    (measurableSet_nonnegativeTransitionEvent n width)
  rw [show iidSequenceLaw ν pastSet = (ν window) ^ m from
    iidSequenceLaw_measure_forall_lt ν window hwindow m] at h
  exact h

/-- The reflected prefix and suffix have the product probability of the
corresponding events under the reflected increment law. -/
lemma measure_reflectedPrefixWindow_and_shiftedTransition
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (window : Set ℝ) (hwindow : MeasurableSet window)
    (m n : ℕ) (width : ℝ) :
    iidSequenceLaw ν
        {increment | (∀ k < m, -increment k ∈ window) ∧
          (fun k => -increment (m + k)) ∈
            nonnegativeTransitionEvent n width} =
      ((ν.map fun x : ℝ => -x) window) ^ m *
        iidSequenceLaw (ν.map fun x : ℝ => -x)
          (nonnegativeTransitionEvent n width) := by
  let νreflected := ν.map fun x : ℝ => -x
  let reflect : (ℕ → ℝ) → (ℕ → ℝ) :=
    fun increment k => -increment k
  let event : Set (ℕ → ℝ) :=
    {increment | (∀ k < m, increment k ∈ window) ∧
      (fun k => increment (m + k)) ∈
        nonnegativeTransitionEvent n width}
  have hreflect : Measurable reflect :=
    Measurable.of_eval fun k => measurable_neg.comp (measurable_pi_apply k)
  have hevent : MeasurableSet event :=
    by
    have hp : MeasurableSet {increment : ℕ → ℝ | ∀ k < m, increment k ∈ window} := by
      rw [show {increment : ℕ → ℝ | ∀ k < m, increment k ∈ window} =
          ⋂ k : Fin m, {increment : ℕ → ℝ | increment k ∈ window} by
        ext increment
        simp [Fin.forall_iff]]
      exact MeasurableSet.iInter fun k : Fin m => hwindow.preimage (measurable_pi_apply (k : ℕ))
    exact hp.inter ((measurableSet_nonnegativeTransitionEvent n width).preimage (measurable_natAdd m))
  have hmap := iidSequenceLaw_map_coordinatewise ν
    (fun x : ℝ => -x) measurable_neg
  have hpreimage : reflect ⁻¹' event =
      {increment : ℕ → ℝ |
        (∀ k < m, -increment k ∈ window) ∧
        (fun k => -increment (m + k)) ∈
          nonnegativeTransitionEvent n width} := by
    rfl
  calc
    iidSequenceLaw ν
        {increment | (∀ k < m, -increment k ∈ window) ∧
          (fun k => -increment (m + k)) ∈
            nonnegativeTransitionEvent n width} =
        (iidSequenceLaw ν).map reflect event := by
          rw [Measure.map_apply hreflect hevent, hpreimage]
    _ = iidSequenceLaw νreflected event := by rw [hmap]
    _ = (νreflected window) ^ m *
          iidSequenceLaw νreflected
            (nonnegativeTransitionEvent n width) :=
      measure_prefixWindow_and_shiftedTransition νreflected
        window hwindow m n width

/-- A positive fixed prefix and its independent meander suffix yield the
robust entrance probability at the lower boundary. -/
lemma measure_robustMovingTransitionEvent_ge_positivePrefix_mul_transition
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {m N : ℕ} {width drift start a b : ℝ}
    (hwidth : 0 < width) (hdrift : 0 ≤ drift)
    (ha : 0 < a) (hab : a ≤ b)
    (hstart : start ∈ Set.Icc 0 (width / 12))
    (hprefixHeight : drift ≤ (m : ℝ) * a)
    (hprefixUpper : 12 * (m : ℝ) * b ≤ width)
    (hstep : drift ≤ a * width ^ 2)
    (htotal : ((m + N : ℕ) : ℝ) ≤ width ^ 2)
    (hsmallPrefix : 120 * (m : ℝ) * b ≤ 7 * width) :
    (ν (Set.Icc a b)) ^ m *
        iidSequenceLaw ν
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent N width) ≤
      iidSequenceLaw ν
        (robustMovingTransitionEvent (m + N) width drift start) := by
  calc
    (ν (Set.Icc a b)) ^ m *
        iidSequenceLaw ν
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent N width) =
        iidSequenceLaw ν
          {increment | (∀ k < m, increment k ∈ Set.Icc a b) ∧
            (fun k => increment (m + k)) ∈
              FunctionalLimit.Conditioned.nonnegativeTransitionEvent N width} :=
      (measure_prefixWindow_and_shiftedTransition
        ν (Set.Icc a b) measurableSet_Icc m N width).symm
    _ ≤ iidSequenceLaw ν
          (robustMovingTransitionEvent (m + N) width drift start) :=
      measure_mono
        (prefixPositiveWindow_and_transition_subset_robustMovingTransitionEvent
          hwidth hdrift ha hab hstart hprefixHeight hprefixUpper hstep
          htotal hsmallPrefix)

/-- A negative fixed prefix and its reflected independent suffix yield
the robust entrance probability at the upper boundary. -/
lemma measure_robustMovingTransitionEvent_ge_negativePrefix_mul_reflectedTransition
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {m N : ℕ} {width drift start a b : ℝ}
    (hwidth : 0 < width) (hdrift : 0 ≤ drift)
    (ha : 0 < a) (hab : a ≤ b)
    (hstart : start ∈ Set.Icc (11 / 12 * width) width)
    (hprefixUpper : 24 * (m : ℝ) * b ≤ width)
    (hsmallDrift : 24 * drift ≤ width)
    (htotal : ((m + N : ℕ) : ℝ) ≤ width ^ 2)
    (hsmallSum : 120 * ((m : ℝ) * b + drift) ≤ 5 * width) :
    ((ν.map fun x : ℝ => -x) (Set.Icc a b)) ^ m *
        iidSequenceLaw (ν.map fun x : ℝ => -x)
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent N width) ≤
      iidSequenceLaw ν
        (robustMovingTransitionEvent (m + N) width drift start) := by
  calc
    ((ν.map fun x : ℝ => -x) (Set.Icc a b)) ^ m *
        iidSequenceLaw (ν.map fun x : ℝ => -x)
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent N width) =
        iidSequenceLaw ν
          {increment | (∀ k < m, -increment k ∈ Set.Icc a b) ∧
            (fun k => -increment (m + k)) ∈
              FunctionalLimit.Conditioned.nonnegativeTransitionEvent N width} :=
      (measure_reflectedPrefixWindow_and_shiftedTransition
        ν (Set.Icc a b) measurableSet_Icc m N width).symm
    _ ≤ iidSequenceLaw ν
          (robustMovingTransitionEvent (m + N) width drift start) :=
      measure_mono
        (prefixNegativeWindow_and_reflectedTransition_subset_robustMovingTransitionEvent
          hwidth hdrift ha hab hstart hprefixUpper hsmallDrift htotal hsmallSum)

end ProbabilityTheory.RandomWalk.SmallDeviation.Entrance

end
