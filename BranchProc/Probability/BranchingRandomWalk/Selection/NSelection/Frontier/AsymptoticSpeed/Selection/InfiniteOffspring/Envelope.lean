/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Environment.Basic
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Run
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Algebra.Order.Chebyshev

namespace BranchProc
/-!
# Moments of the existing finite-batch leftmost-child envelope

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed`:
* `measurable_infiniteOffspringBatchSlotZeroNorm` proves measurability of
  D(b)=max_i |value'(b_i,0)|, for N>0.
* `integrable_infiniteOffspringBatchSlotZeroNorm` derives D in L1 under the
  existing generationBatchLaw from the one-child first moment.

* `infiniteOffspringBatchSlotZeroNorm_sq_le` gives D(b)^2<=sum_i Xi_i^2.
* `integrable_sq_infiniteOffspringBatchSlotZeroNorm` and
  `integral_sq_infiniteOffspringBatchSlotZeroNorm_le` derive square integrability
  and E[D_N^2]<=N E[Xi_0^2] from the one-child square moment.

* `integrable_sq_sum_infiniteOffspringBatchSlotZeroNorm` and
  `integral_sq_sum_infiniteOffspringBatchSlotZeroNorm_le` give the H-step
  envelope square moment <=H^2*N E[Xi_0^2], using native finite-sum Cauchy–Schwarz.

The object is the existing run envelope, not a second batch or population.
These facts do not require normalized offspring, ordered slots or nonempty
families; those assumptions identify slot zero as a physical leftmost child.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection

/-- The finite-generation envelope is measurable in the offspring batch. -/
theorem measurable_infiniteOffspringBatchSlotZeroNorm {N : ℕ} (hN : 0 < N) :
    Measurable (infiniteOffspringBatchSlotZeroNorm hN : GenerationBatch N → ℝ) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  let f : Fin N → GenerationBatch N → ℝ := fun i batch => |value' (batch i) 0|
  have hcoord (i : Fin N) :
      Measurable (f i) := by
    apply Measurable.abs
    exact (value'_measurable 0).comp (measurable_pi_apply i)
  have hsup := Finset.measurable_sup' hne (fun i hi => hcoord i)
  have heq : Finset.univ.sup' hne f =
      fun batch => Finset.univ.sup' hne (fun i => |value' (batch i) 0|) := by
    funext batch
    rw [Finset.sup'_apply hne f batch]
  change Measurable (fun batch : GenerationBatch N =>
    Finset.univ.sup' hne (fun i => |value' (batch i) 0|))
  rw [← heq]
  exact hsup

/-- An integrable leftmost-child displacement gives an integrable envelope
for a finite generation batch. -/
theorem integrable_infiniteOffspringBatchSlotZeroNorm {N : ℕ}
    (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ) :
    Integrable (infiniteOffspringBatchSlotZeroNorm hN)
      (generationBatchLaw μ N) := by
  let g : Step ℕ ℝ → ℝ := fun ξ => |value' ξ 0|
  have hsum : Integrable (fun batch : GenerationBatch N => ∑ i : Fin N, g (batch i))
      (generationBatchLaw μ N) := by
    apply integrable_finsetSum Finset.univ
    intro i hi
    have hmap : Integrable g
        ((generationBatchLaw μ N).map (fun batch => batch i)) := by
      rw [generationBatchLaw_parent_marginal μ i]
      exact hslot
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hmap
  have henvMeas : Measurable (infiniteOffspringBatchSlotZeroNorm hN) :=
    measurable_infiniteOffspringBatchSlotZeroNorm hN
  apply hsum.mono' henvMeas.aestronglyMeasurable
  filter_upwards [] with batch
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · calc
      infiniteOffspringBatchSlotZeroNorm hN batch ≤ ∑ i : Fin N, g (batch i) := by
        apply Finset.sup'_le
        intro i hi
        exact Finset.single_le_sum
          (f := fun j : Fin N => |value' (batch j) 0|)
          (fun j hj => abs_nonneg _) (Finset.mem_univ i)
      _ = ∑ i : Fin N, |value' (batch i) 0| := rfl
  · exact le_trans (abs_nonneg _) <|
      Finset.le_sup' (fun i : Fin N => |value' (batch i) 0|) (Finset.mem_univ ⟨0, hN⟩)


/-- The maximum square is bounded by the sum of parent squares; no cross moment
or independence between parent marks is needed for this pointwise fact. -/
theorem infiniteOffspringBatchSlotZeroNorm_sq_le (hN : 0 < N)
    (batch : GenerationBatch N) :
    (infiniteOffspringBatchSlotZeroNorm hN batch)^2 ≤
      ∑ i : Fin N, (value' (batch i) 0)^2 := by
  obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨(⟨0,hN⟩ : Fin N)⟩)
    (fun i => |value' (batch i) 0|)
  change (Finset.univ.sup' _ _ )^2 ≤ _
  rw [heq,sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (value' (batch j) 0)) hi

private theorem integrable_parent_square {N : ℕ}
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (i : Fin N) :
    Integrable (fun batch : GenerationBatch N => (value' (batch i) 0)^2)
      (generationBatchLaw μ N) := by
  have hm : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2)
      ((generationBatchLaw μ N).map (fun batch => batch i)) := by
    rw [generationBatchLaw_parent_marginal μ i]
    exact hs
  exact (integrable_map_measure hm.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hm

/-- The original one-child square moment suffices for the batch envelope. -/
theorem integrable_sq_infiniteOffspringBatchSlotZeroNorm {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) :
    Integrable (fun batch => (infiniteOffspringBatchSlotZeroNorm hN batch)^2)
      (generationBatchLaw μ N) := by
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin N))
    (fun i _ => integrable_parent_square μ hs i)
  apply hsum.mono' ((measurable_infiniteOffspringBatchSlotZeroNorm hN).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun batch => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact infiniteOffspringBatchSlotZeroNorm_sq_le hN batch

/-- E[D_N^2]<=N E[Xi_0^2], under exactly the one-child square moment. -/
theorem integral_sq_infiniteOffspringBatchSlotZeroNorm_le {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) :
    (∫ batch, (infiniteOffspringBatchSlotZeroNorm hN batch)^2 ∂generationBatchLaw μ N) ≤
      N * ∫ ξ, (value' ξ 0)^2 ∂μ := by
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin N))
    (fun i _ => integrable_parent_square μ hs i)
  have he (i : Fin N) :
      (∫ batch : GenerationBatch N, (value' (batch i) 0)^2 ∂generationBatchLaw μ N) =
      ∫ ξ, (value' ξ 0)^2 ∂μ := by
    calc
      _ = ∫ ξ : Step ℕ ℝ, (value' ξ 0)^2
          ∂((generationBatchLaw μ N).map (fun batch => batch i)) :=
        (integral_map (μ := generationBatchLaw μ N) (measurable_pi_apply i).aemeasurable
          (((value'_measurable 0).pow_const 2).aestronglyMeasurable)).symm
      _ = _ := by rw [generationBatchLaw_parent_marginal μ i]
  calc
    _ ≤ ∫ batch : GenerationBatch N, ∑ i : Fin N, (value' (batch i) 0)^2
        ∂generationBatchLaw μ N :=
      integral_mono_ae (integrable_sq_infiniteOffspringBatchSlotZeroNorm hN μ hs) hsum
        (Filter.Eventually.of_forall (infiniteOffspringBatchSlotZeroNorm_sq_le hN))
    _ = ∑ i : Fin N, ∫ batch : GenerationBatch N, (value' (batch i) 0)^2
        ∂generationBatchLaw μ N := integral_finsetSum _ (fun i _ => integrable_parent_square μ hs i)
    _ = _ := by simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]


private theorem integrable_row_square {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (t : ℕ) :
    Integrable (fun rows : GenerationEnvironment N =>
      (infiniteOffspringBatchSlotZeroNorm hN (rows t))^2) (generationEnvironmentLaw μ N) := by
  have hi : Integrable (fun batch => (infiniteOffspringBatchSlotZeroNorm hN batch)^2)
      ((generationEnvironmentLaw μ N).map (fun rows => rows t)) := by
    rw [generationEnvironmentLaw_generation_marginal]
    exact integrable_sq_infiniteOffspringBatchSlotZeroNorm hN μ hs
  exact (integrable_map_measure hi.aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp hi

/-- The full-horizon sum of the existing batch envelopes is square integrable. -/
theorem integrable_sq_sum_infiniteOffspringBatchSlotZeroNorm {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (H : ℕ) :
    Integrable (fun rows : GenerationEnvironment N =>
      (∑ t ∈ Finset.range H, infiniteOffspringBatchSlotZeroNorm hN (rows t))^2)
      (generationEnvironmentLaw μ N) := by
  have hi := (integrable_finsetSum (Finset.range H)
    (fun t _ => integrable_row_square hN μ hs t)).const_mul (H : ℝ)
  have hm : Measurable (fun rows : GenerationEnvironment N =>
      ∑ t ∈ Finset.range H, infiniteOffspringBatchSlotZeroNorm hN (rows t)) :=
    Finset.measurable_sum _ (fun t _ =>
      (measurable_infiniteOffspringBatchSlotZeroNorm hN).comp (measurable_pi_apply t))
  apply hi.mono' (hm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun rows => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range H)
        (f := fun t => infiniteOffspringBatchSlotZeroNorm hN (rows t)))

/-- The H-step envelope has second moment at most H^2*N times the original
leftmost-child second moment; no centering or cross moment is needed. -/
theorem integral_sq_sum_infiniteOffspringBatchSlotZeroNorm_le {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (H : ℕ) :
    (∫ rows : GenerationEnvironment N,
      (∑ t ∈ Finset.range H, infiniteOffspringBatchSlotZeroNorm hN (rows t))^2
      ∂generationEnvironmentLaw μ N) ≤ (H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ := by
  have hi := integrable_finsetSum (Finset.range H)
    (fun t _ => integrable_row_square hN μ hs t)
  have hr (t : ℕ) :
      (∫ rows : GenerationEnvironment N, (infiniteOffspringBatchSlotZeroNorm hN (rows t))^2
        ∂generationEnvironmentLaw μ N) ≤ N * ∫ ξ, (value' ξ 0)^2 ∂μ := by
    calc
      _ = ∫ batch, (infiniteOffspringBatchSlotZeroNorm hN batch)^2
          ∂((generationEnvironmentLaw μ N).map (fun rows => rows t)) :=
        (integral_map (μ := generationEnvironmentLaw μ N) (measurable_pi_apply t).aemeasurable
          (((measurable_infiniteOffspringBatchSlotZeroNorm hN).pow_const 2).aestronglyMeasurable)).symm
      _ = _ := by rw [generationEnvironmentLaw_generation_marginal]
      _ ≤ _ := integral_sq_infiniteOffspringBatchSlotZeroNorm_le hN μ hs
  calc
    _ ≤ ∫ rows : GenerationEnvironment N, (H : ℝ)*
        (∑ t ∈ Finset.range H, (infiniteOffspringBatchSlotZeroNorm hN (rows t))^2)
        ∂generationEnvironmentLaw μ N :=
      integral_mono_ae (integrable_sq_sum_infiniteOffspringBatchSlotZeroNorm hN μ hs H)
        (hi.const_mul _) (Filter.Eventually.of_forall fun rows => by
          simpa only [Finset.card_range] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.range H)
              (f := fun t => infiniteOffspringBatchSlotZeroNorm hN (rows t))))
    _ = (H : ℝ)*∑ t ∈ Finset.range H, ∫ rows : GenerationEnvironment N,
        (infiniteOffspringBatchSlotZeroNorm hN (rows t))^2 ∂generationEnvironmentLaw μ N := by
      rw [integral_const_mul,integral_finsetSum _ (fun t _ => integrable_row_square hN μ hs t)]
    _ ≤ (H : ℝ)*∑ _t ∈ Finset.range H, (N : ℝ)*∫ ξ, (value' ξ 0)^2 ∂μ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => hr t)) (Nat.cast_nonneg H)
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
end
