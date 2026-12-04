/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Prefix
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Grid
import BranchProc.MeasureTheory.Measure.EventLimits

namespace BranchProc

/-!
# Completing a marked moving corridor at its last step

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measure_closedGrid_ge_terminalLeft_mul_last`:
  the marked closed-grid probability through n is bounded below by the
  margin-protected terminal-left event with marks through n−1, multiplied
  by the original joint mass of the admissible final observation.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.tendsto_measure_abs_fst_le_and_snd_le`:
  for a finite joint measure, the mass of {|z.1|≤rₙ, z.2≤bₙ} tends to its
  total mass when both cutoffs diverge. It requires no moment hypothesis.

This gives the endpoint comparison needed in Mallein,
arXiv:1503.03762v2, Lemma 2.6, while preserving the common global mark
threshold on all n observations. It does not subtract a small unconditional
probability from an exponentially small corridor probability. The last
observation retains its joint displacement/mark law, so within-pair
independence is never assumed. Boundaries in the finite comparison are
arbitrary; only measurability of the actual prefix event is used.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Append one admissible joint observation to a margin-protected prefix. -/
theorem measure_closedGrid_ge_terminalLeft_mul_last (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (lower upper : ℝ → ℝ) (ε threshold : ℝ) (hscale : 0 < scale n)
    (hpath : MeasurableSet {ω : ℕ → ℝ × ℝ | ∀ t : unitInterval,
      lower t + ε < terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t ∧
      terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t < upper t - ε}) :
    (iidSequenceLaw ν {ω : ℕ → ℝ × ℝ |
        (∀ t : unitInterval,
          lower t + ε < terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t ∧
          terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t < upper t - ε) ∧
        ∀ j < n - 1, (ω j).2 ≤ threshold}) *
      ν {z | |z.1| ≤ ε * scale n ∧ z.2 ≤ threshold} ≤
    iidSequenceLaw ν {ω : ℕ → ℝ × ℝ |
      InClosedCorridorOnGrid scale n lower upper (fun j => (ω j).1) ∧
      ∀ j < n, (ω j).2 ≤ threshold} := by
  let A : Set (ℕ → ℝ × ℝ) := {ω | ∀ j < n - 1, (ω j).2 ≤ threshold}
  have hmeas (j : ℕ) : MeasurableSet {ω : ℕ → ℝ × ℝ | (ω j).2 ≤ threshold} := by
    have hm : Measurable (fun ω : ℕ → ℝ × ℝ => (ω j).2) :=
      measurable_snd.comp (measurable_pi_apply j)
    exact measurableSet_le hm measurable_const
  have hA : MeasurableSet[sequencePrefixFiltration (E := ℝ × ℝ) (n - 1)] A := by
    apply measurableSet_sequencePrefixFiltration_of_invariant (n - 1)
    · simpa only [A, Set.ofPred_forall] using
        (MeasurableSet.iInter fun j : ℕ =>
          MeasurableSet.iInter fun _ : j < n - 1 => hmeas j)
    · intro ξ η heq
      constructor <;> intro h j hj
      · rw [← heq j hj]
        exact h j hj
      · rw [heq j hj]
        exact h j hj
  let G : Set (CadlagPath unitInterval ℝ) :=
    {p | ∀ t : unitInterval, lower t + ε < p t ∧ p t < upper t - ε}
  let B : Set (ℝ × ℝ) := {z | |z.1| ≤ ε * scale n ∧ z.2 ≤ threshold}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst.abs measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  have hfactor := measure_terminalLeftNormalizedStepCadlagPathIcc_preimage_inter_last
    ν Prod.fst scale hn G hpath A hA B hB
  change iidSequenceLaw ν
      ({ω | terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) ∈ G} ∩ A) *
        ν B ≤ _
  rw [← hfactor]
  apply measure_mono
  rintro ω ⟨⟨hp, ha⟩, hb⟩
  refine ⟨InClosedCorridorOnGrid.of_terminalLeft_and_last scale hn lower upper ε
    (fun j => (ω j).1) hscale hp hb.1, ?_⟩
  intro j hj
  by_cases hlt : j < n - 1
  · exact ha j hlt
  · have heq : j = n - 1 := by omega
    simpa only [heq] using hb.2

/-- Finite joint laws accept both diverging cutoffs with probability tending
to their total mass; no coordinate independence or moment is used. -/
theorem tendsto_measure_abs_fst_le_and_snd_le (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (radius threshold : ℕ → ℝ)
    (hr : Tendsto radius atTop atTop) (ht : Tendsto threshold atTop atTop) :
    Tendsto (fun n => ν {z | |z.1| ≤ radius n ∧ z.2 ≤ threshold n})
      atTop (𝓝 (ν Set.univ)) := by
  apply BranchProc.MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_nullMeasurableSet
    ν atTop _ Set.univ
  · intro n
    exact ((measurableSet_le measurable_fst.abs measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)).nullMeasurableSet
  · exact MeasurableSet.univ.nullMeasurableSet
  · filter_upwards [] with z
    filter_upwards [hr.eventually_ge_atTop |z.1|, ht.eventually_ge_atTop z.2] with n hn hm
    simp only [Set.mem_univ, iff_true]
    exact ⟨hn, hm⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
