/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Sequence.IID.Basic
public import Mathlib.Probability.StrongLaw

namespace BranchProc

/-!
# Strong law for a process identified with the canonical iid law

## Public declarations

* `BranchProc.ProbabilityTheory.HasLaw.ae_tendsto_average`: an observed Banach-valued sequence
  with native law `ν^ℕ` and integrable identity under `ν` has empirical
  means tending almost surely to `∫ x dν`. Independence and the probability
  property of its underlying measure are derived from its law.

* `BranchProc.ProbabilityTheory.HasLaw.ae_eventually_sum_ge_mul_nat_of_integrable_negativePart`:
  an integrable negative part alone gives an eventual deterministic linear
  lower bound for the partial sums; the positive first moment may be infinite.

This transports Mathlib's `strong_law_ae`, without another proof of the
strong law or another sequence-law construction. It is independent of
branching processes and state-space regularity of the underlying sample space.
-/

@[expose] public section
namespace ProbabilityTheory.HasLaw
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasLaw
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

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

/-- Integrability of the negative part alone gives a deterministic linear
lower bound for iid partial sums, even with infinite positive first moment. -/
theorem ae_eventually_sum_ge_mul_nat_of_integrable_negativePart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (iidSequenceLaw ν) P)
    (hi : Integrable (fun x : ℝ => min x 0) ν) :
    ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in atTop,
      ((∫ x : ℝ, min x 0 ∂ν) - 1) * (n : ℝ) ≤ ∑ k ∈ Finset.range n, X ω k := by
  have hm : Measurable (fun x : ℝ => min x 0) := by fun_prop
  have hraw : Integrable id (ν.map (fun x : ℝ => min x 0)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hi
  have hcoord : Measurable (fun ξ : ℕ → ℝ => fun n => min (ξ n) 0) :=
    measurable_pi_iff.mpr (fun n => (measurable_pi_apply n).min measurable_const)
  have hLaw : HasLaw (fun ω n => min (X ω n) 0)
      (iidSequenceLaw (ν.map (fun x : ℝ => min x 0))) P := by
    refine ⟨hcoord.comp_aemeasurable hX.aemeasurable, ?_⟩
    rw [← iidSequenceLaw_map_coordinatewise ν _ hm, ← hX.map_eq,
      AEMeasurable.map_map_of_aemeasurable hcoord.aemeasurable hX.aemeasurable]
    rfl
  have ht := BranchProc.ProbabilityTheory.HasLaw.ae_tendsto_average (hX := hLaw) hraw
  have he : (∫ x : ℝ, x ∂ν.map (fun x : ℝ => min x 0)) = ∫ x : ℝ, min x 0 ∂ν :=
    integral_map (f := fun x : ℝ => x) hm.aemeasurable measurable_id.aestronglyMeasurable
  rw [he] at ht
  filter_upwards [ht] with ω hω
  filter_upwards [(tendsto_order.mp hω).1 ((∫ x : ℝ, min x 0 ∂ν)-1) (by linarith),
    eventually_gt_atTop 0] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb : ((∫ x : ℝ, min x 0 ∂ν)-1) * (n : ℝ) ≤
      ∑ k ∈ Finset.range n, min (X ω k) 0 := by
    have hh : (∫ x : ℝ, min x 0 ∂ν)-1 <
        (∑ k ∈ Finset.range n, min (X ω k) 0) / (n : ℝ) := by
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hn
    exact ((lt_div_iff₀ hnR).mp hh).le
  exact hb.trans (Finset.sum_le_sum (fun k _ => min_le_left _ _))

end ProbabilityTheory.HasLaw
