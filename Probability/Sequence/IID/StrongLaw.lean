/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Probability.Sequence.IID.Basic
public import Mathlib.Probability.StrongLaw

/-!
# Strong law for a process identified with the canonical iid law

## Public declarations

* `ProbabilityTheory.HasLaw.ae_tendsto_average`: an observed Banach-valued sequence
  with native law `ν^ℕ` and integrable identity under `ν` has empirical
  means tending almost surely to `∫ x dν`. Independence and the probability
  property of its underlying measure are derived from its law.

This transports Mathlib's `strong_law_ae`, without another proof of the
strong law or another sequence-law construction. It is independent of
branching processes and state-space regularity of the underlying sample space.
-/

@[expose] public section
namespace ProbabilityTheory.HasLaw
open MeasureTheory Filter
open scoped Topology

/-- A process whose complete law is the native iid product satisfies the
strong law under only the original one-coordinate absolute first moment. -/
theorem ae_tendsto_average {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {X : Ω → ℕ → E}
    (hX : HasLaw X (iidSequenceLaw ν) P) (hint : Integrable id ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, X ω k))
      atTop (𝓝 (∫ x, x ∂ν)) := by
  have hc (n : ℕ) : HasLaw (fun x : ℕ → E => x n) ν (iidSequenceLaw ν) :=
    ⟨(measurable_pi_apply n).aemeasurable, iidSequenceLaw_map_apply ν n⟩
  have hid (n : ℕ) : IdentDistrib (fun x : ℕ → E => x n) (fun x => x 0)
      (iidSequenceLaw ν) (iidSequenceLaw ν) :=
    ⟨(hc n).aemeasurable, (hc 0).aemeasurable, (hc n).map_eq.trans (hc 0).map_eq.symm⟩
  have hs := strong_law_ae (fun n (x : ℕ → E) => x n)
    ((hc 0).integrable hint)
    (fun i j hij => (iidSequenceLaw_independent ν).indepFun hij) hid
  have he : (∫ x : ℕ → E, x 0 ∂iidSequenceLaw ν) = ∫ x, x ∂ν := by
    simpa only [Function.comp_def, id_eq] using (hc 0).integral_comp hint.aestronglyMeasurable
  rw [he, ← hX.map_eq] at hs
  exact ae_of_ae_map hX.aemeasurable hs

end ProbabilityTheory.HasLaw
