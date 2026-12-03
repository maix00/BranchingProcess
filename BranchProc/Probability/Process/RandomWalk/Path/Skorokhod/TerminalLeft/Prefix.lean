/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Basic
public import BranchProc.Probability.Sequence.Filtration
import BranchProc.Probability.Sequence.IndependentPrefix

namespace BranchProc

/-!
# Terminal-left paths and their final independent observation

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_congr_prefix`:
  the n-step terminal-left path depends only on increment indices j<n−1.
- `BranchProc.ProbabilityTheory.RandomWalk.measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_prefix`:
  an ordinarily measurable event of an observed terminal-left path is
  measurable from the strict n−1 prefix, for an arbitrary observation space.
- `BranchProc.ProbabilityTheory.RandomWalk.measure_terminalLeftNormalizedStepCadlagPathIcc_preimage_inter_last`:
  its intersection with any further prefix event factors from a constraint
  on the last IID observation. Displacement and any marks of that observation
  retain their original joint law.

These are the endpoint-information tools for passing from the terminal-left
path convention of Mogul'skii (1974), Theorem 3, to the event through the nth
increment in Mallein, arXiv:1503.03762v2, Lemma 2.6. They do not themselves
assert a moving-corridor rate or ignore the nth increment. The independence
proof reuses the existing coordinate-prefix theorem and native Mathlib
independent-event factorization; it assumes no stopping-time property.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

/-- Later increments, including the nth one, do not affect the terminal-left path. -/
theorem terminalLeftNormalizedStepCadlagPathIcc_congr_prefix (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {ξ η : ℕ → ℝ} (heq : ∀ j < n - 1, ξ j = η j) :
    terminalLeftNormalizedStepCadlagPathIcc scale n ξ =
      terminalLeftNormalizedStepCadlagPathIcc scale n η := by
  have hsum (k : ℕ) (hk : k ≤ n - 1) :
      AdditivePath.displacement k ξ = AdditivePath.displacement k η := by
    apply Finset.sum_congr rfl
    intro j hj
    exact heq j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
  apply CadlagPath.ext
  intro t
  by_cases ht : t = ⊤
  · subst t
    simp only [terminalLeftNormalizedStepCadlagPathIcc_apply_top scale hn]
    rw [hsum _ le_rfl]
  · rw [terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n ξ ht,
      terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n η ht]
    have htval : (t : ℝ) < 1 := by
      by_contra hnot
      apply ht
      apply Subtype.ext
      exact le_antisymm t.2.2 (le_of_not_gt hnot)
    have hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ < n := by
      apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) t.2.1)).mpr
      calc (n : ℝ) * (t : ℝ) < (n : ℝ) * 1 :=
          mul_lt_mul_of_pos_left htval (by exact_mod_cast hn)
        _ = (n : ℝ) := mul_one _
    simp only [normalizedStepPath]
    rw [hsum _ (by omega)]

/-- Ordinary measurability and the terminal-left prefix dependence suffice;
the path target set itself need not be assumed measurable. -/
theorem measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_prefix
    {E : Type*} [MeasurableSpace E] (observe : E → ℝ) (scale : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (G : Set (CadlagPath unitInterval ℝ))
    (hG : MeasurableSet {ω : ℕ → E |
      terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => observe (ω j)) ∈ G}) :
    MeasurableSet[sequencePrefixFiltration (E := E) (n - 1)]
      {ω : ℕ → E |
        terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => observe (ω j)) ∈ G} := by
  apply measurableSet_sequencePrefixFiltration_of_invariant (n - 1) hG
  intro ξ η heq
  have hp := terminalLeftNormalizedStepCadlagPathIcc_congr_prefix scale hn
    (fun j hj => congrArg observe (heq j hj))
  simpa only [Set.mem_ofPred_eq] using (congrArg (fun p => p ∈ G) hp).to_iff

/-- Keep the last observation's joint law: only its independence from the
strict prefix, not independence among its components, is used. -/
theorem measure_terminalLeftNormalizedStepCadlagPathIcc_preimage_inter_last
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (observe : E → ℝ) (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (G : Set (CadlagPath unitInterval ℝ))
    (hG : MeasurableSet {ω : ℕ → E |
      terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => observe (ω j)) ∈ G})
    (A : Set (ℕ → E)) (hA : MeasurableSet[sequencePrefixFiltration (E := E) (n - 1)] A)
    (B : Set E) (hB : MeasurableSet B) :
    iidSequenceLaw ν
        (({ω : ℕ → E |
          terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => observe (ω j)) ∈ G} ∩ A) ∩
          {ω | ω (n - 1) ∈ B}) =
      iidSequenceLaw ν ({ω : ℕ → E |
          terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => observe (ω j)) ∈ G} ∩ A) *
        ν B := by
  have hp := (measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_prefix
    observe scale hn G hG).inter hA
  have hi := iIndepFun.indep_coordinatePrefixFiltration_of_le
    (iidSequenceLaw_independent ν) (fun j => measurable_pi_apply j)
    (le_refl (n - 1))
  change Indep (MeasurableSpace.comap (fun ω : ℕ → E => ω (n - 1)) inferInstance)
    (sequencePrefixFiltration (E := E) (n - 1)) (iidSequenceLaw ν) at hi
  have hb : MeasurableSet[MeasurableSpace.comap
      (fun ω : ℕ → E => ω (n - 1)) inferInstance] {ω : ℕ → E | ω (n - 1) ∈ B} :=
    MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩
  have he := (hi.symm.indepSet_of_measurableSet hp hb).measure_inter_eq_mul
  have hlast : iidSequenceLaw ν {ω : ℕ → E | ω (n - 1) ∈ B} = ν B := by
    calc
      _ = ((iidSequenceLaw ν).map (fun ω : ℕ → E => ω (n - 1))) B :=
        (Measure.map_apply (μ := iidSequenceLaw ν) (measurable_pi_apply (n - 1)) hB).symm
      _ = ν B := by rw [iidSequenceLaw_map_apply]
  simpa only [hlast] using he

end ProbabilityTheory.RandomWalk
end
