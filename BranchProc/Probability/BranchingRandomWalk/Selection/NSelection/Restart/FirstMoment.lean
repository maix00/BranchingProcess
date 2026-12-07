/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.StoppedBatch
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Envelope

/-!
# Integrability of the actual clipped-cycle displacement

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped`:

* `displacement_integrable`: the actual reset displacement is integrable
  from the extreme-child absolute first moment, without a square moment.
* `event_integral_abs_displacement_le` bounds E[|D|;A] by
  H*b*P(A)+H*N*E[(|Xi_0|-b)_+] for every real cutoff b and every event A.
  This is not yet a uniform vanishing-error estimate as N grows.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19. This weakens the moment input for the
same-cycle IID speed comparison, not the final stable speed theorem: the
rare-failure expectation still needs its own uniform bound. For a raw StepLaw,
`integrable_sortedPotentialImage_firstSlot_abs` already derives this hypothesis
from the one-sided first moment and the exponential normalization.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal
variable {N : ℕ}

theorem displacement_integrable (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ) (H : ℕ) (c : ℝ) :
    Integrable (fun rows => (mark hN H c rows).2)
      (generationEnvironmentLaw μ N) := by
  have henv := integrable_infiniteOffspringBatchSlotZeroNorm hN μ hslot
  have hrow (t : ℕ) : Integrable
      (fun rows : GenerationEnvironment N => infiniteOffspringBatchSlotZeroNorm hN (rows t))
      (generationEnvironmentLaw μ N) := by
    have hm : Integrable (infiniteOffspringBatchSlotZeroNorm hN)
        ((generationEnvironmentLaw μ N).map (fun rows => rows t)) := by
      rw [generationEnvironmentLaw_generation_marginal μ N t]
      exact henv
    exact (integrable_map_measure hm.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp hm
  have hsum := integrable_finsetSum (Finset.range H) (fun t _ => hrow t)
  have hm : Measurable (fun rows => (mark hN H c rows).2) :=
    measurable_snd.comp ((mark_measurable_stopped hN H c).mono
      (duration_isStoppingTime hN H c).measurableSpace_le le_rfl)
  apply hsum.mono' hm.aestronglyMeasurable
  filter_upwards [generationEnvironmentLaw_ae_allGood μ hfinite hn N,
    generationEnvironmentLaw_ae_allOrderedFirst μ ho hn N] with rows hg hf
  simpa only [Real.norm_eq_abs] using abs_mark_snd_le hN H c rows hg
    (fun t i => (hf t i).1) (fun t i => (hf t i).2)

/-- A marginal-tail cost bound for the same actual reset displacement.
It uses no independence of the event and no square moment. -/
theorem event_integral_abs_displacement_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    (H : ℕ) (c b : ℝ) (A : Set (GenerationEnvironment N)) :
    (∫ rows in A, |(mark hN H c rows).2| ∂generationEnvironmentLaw μ N) ≤
      (H : ℝ)*b*(generationEnvironmentLaw μ N).real A +
        (H : ℝ)*N*(∫ ξ, max (|value' ξ 0|-b) 0 ∂μ) := by
  classical
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let e := fun ξ : Step ℕ ℝ => max (|value' ξ 0|-b) 0
  let F := fun rows : GenerationEnvironment N => ∑ t ∈ Finset.range H, ∑ i : Fin N, e (rows t i)
  have heint : Integrable e μ := (hslot.sub (integrable_const b)).pos_part
  have hem : Measurable e := (((value'_measurable 0).abs).sub measurable_const).max measurable_const
  have hlaw (t : ℕ) (i : Fin N) : HasLaw (fun rows : GenerationEnvironment N => rows t i) μ P := by
    refine ⟨((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable,?_⟩
    change (generationEnvironmentLaw μ N).map
      ((fun batch : GenerationBatch N => batch i) ∘ (fun rows : GenerationEnvironment N => rows t)) = μ
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply t),
      generationEnvironmentLaw_generation_marginal μ N t,generationBatchLaw_parent_marginal μ i]
  have heI (t : ℕ) (i : Fin N) : Integrable (fun rows => e (rows t i)) P :=
    (hlaw t i).integrable_comp heint
  have heMean (t : ℕ) (i : Fin N) : (∫ rows, e (rows t i) ∂P) = ∫ ξ, e ξ ∂μ :=
    (hlaw t i).integral_comp hem.aestronglyMeasurable
  have hTI (t : ℕ) : Integrable (fun rows => ∑ i : Fin N, e (rows t i)) P :=
    integrable_finsetSum Finset.univ (fun i _ => heI t i)
  have hFI : Integrable F P := integrable_finsetSum (Finset.range H) (fun t _ => hTI t)
  have hTM (t : ℕ) : (∫ rows, ∑ i : Fin N, e (rows t i) ∂P) = (N : ℝ)*(∫ ξ, e ξ ∂μ) := by
    rw [integral_finsetSum Finset.univ (fun i _ => heI t i)]
    simp_rw [heMean]
    simp
  have hFM : (∫ rows, F rows ∂P) = (H : ℝ)*N*(∫ ξ, e ξ ∂μ) := by
    change (∫ rows, ∑ t ∈ Finset.range H, ∑ i : Fin N, e (rows t i) ∂P) = _
    rw [integral_finsetSum (Finset.range H) (fun t _ => hTI t)]
    simp_rw [hTM]
    simp [mul_assoc]
  have hFnon (rows) : 0 ≤ F rows :=
    Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun i _ => le_max_right _ _))
  have hdom : ∀ᵐ rows ∂P, |(mark hN H c rows).2| ≤ (H : ℝ)*b+F rows := by
    filter_upwards [generationEnvironmentLaw_ae_allGood μ hfinite hn N,
      generationEnvironmentLaw_ae_allOrderedFirst μ ho hn N] with rows hg hf
    have hmark := abs_mark_snd_le hN H c rows hg
      (fun t i => (hf t i).1) (fun t i => (hf t i).2)
    have hrow (t : ℕ) : infiniteOffspringBatchSlotZeroNorm hN (rows t) ≤
        b+∑ i : Fin N, e (rows t i) := by
      apply Finset.sup'_le
      intro i hi
      have hsingle := Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => show 0 ≤ e (rows t j) from le_max_right _ _)
        (Finset.mem_univ i)
      have he := le_max_left (|value' (rows t i) 0|-b) 0
      change max (|value' (rows t i) 0|-b) 0 ≤ _ at hsingle
      linarith
    calc
      _ ≤ ∑ t ∈ Finset.range H, infiniteOffspringBatchSlotZeroNorm hN (rows t) := hmark
      _ ≤ ∑ t ∈ Finset.range H, (b+∑ i : Fin N, e (rows t i)) :=
        Finset.sum_le_sum (fun t _ => hrow t)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [F,nsmul_eq_mul]
  have hDI := (displacement_integrable hN μ hfinite hn ho hslot H c).abs
  calc
    _ ≤ ∫ rows in A, (H : ℝ)*b+F rows ∂P :=
      integral_mono_ae hDI.integrableOn ((integrable_const _).add hFI).integrableOn
        (ae_restrict_of_ae hdom)
    _ = (H : ℝ)*b*P.real A+(∫ rows in A, F rows ∂P) := by
      rw [integral_add (integrable_const _) hFI.integrableOn,setIntegral_const]
      simp only [smul_eq_mul,mul_comm (P.real A)]
    _ ≤ (H : ℝ)*b*P.real A+(∫ rows, F rows ∂P) :=
      add_le_add_right (integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hFnon) hFI) _
    _ = _ := by rw [hFM]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
