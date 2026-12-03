/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Basic
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow.PathLawTransfer
import BranchProc.Probability.Kernel.Step.Noise.Retention
import BranchProc.Probability.Kernel.Survival.Return.NoiseRestriction
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow.Iteration

namespace BranchProc

/-!
# Marked return blocks from a functional path limit

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_returnBlockProbability_ge_of_pathLawLimit`:
  if a normalized unmarked block path converges in law, the limiting open
  corridor and seven return-window masses exceed `p>0`, and
  `bₙν{mark>thresholdₙ}→0`, then eventually every state in the return core
  has marked return mass at least `p/2`.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_corridorProbability_ge_pow_of_pathLawLimit`:
  under the same hypotheses, simultaneously for all total horizons H and
  every initial state in that core, the marked corridor probability is at
  least `(p/2)^(⌊H/bₙ⌋+1)`.

The block path includes its actual endpoint, and the global mark threshold
is unchanged on shorter blocks. The joint observation law is kept intact;
its displacement and mark need not be independent. The only analytic input
is the displayed functional convergence and strict limiting open-event mass;
there is no variance, stable index or boundary-nullity premise.

This connects the existing open-set Portmanteau and return-window geometry
with the local rare-noise loss and return product in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, (2.7)–(2.8). It is a block lemma, not the full
sharp stable small-deviation rate of that result.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow
open scoped _root_.ENNReal _root_.Topology

set_option backward.isDefEq.respectTransparency false

section
variable (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (blockLength : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (RandomWalk.normalizedStepBlockCadlagPathIcc scale blockLength)
      atTop Z (fun _ => iidSequenceLaw (ν.map Prod.fst)) P)
    (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (hblock : ∀ᶠ n in atTop, 0 < blockLength n)
    {lower upper ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hbelow : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      ENNReal.ofReal p < P.map Z
        (Skorokhod.rangeInOpenIntervalEndsIn
          (lower + 4 * ε) (upper - 4 * ε)
          (((i : ℝ) - 1) * ε) (((i : ℝ) + 1) * ε)))

include hlimit hscale hblock hε hp hlower hupper hbelow

private lemma eventually_unmarkedReturnRow_ge :
    ∀ᶠ n in atTop, ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
      p ≤ (Kernel.returnKernel
        (Kernel.ofPartialStep ν (killedMarkedStep (lower * scale n) (upper * scale n) 0)
          (killedMarkedStep_measurable _ _ _))
        (Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n))) measurableSet_Icc
        (blockLength n) x Set.univ).toReal := by
  have hbands := eventually_forall_endpointWindowReturnBlockProbability_ge_of_pathLawLimit
    (ν.map Prod.fst) scale blockLength Z hlimit hscale hblock
    (Finset.Icc (-3 : ℤ) 3) hlower hupper (ENNReal.ofReal p) hbelow
  filter_upwards [hbands, hscale] with n hn hs
  have hrow := returnKernel_apply_univ_lower_of_endpointWindowReturnEvents
    (ν.map Prod.fst) (mul_pos hε hs) (mul_pos hε hs) (by linarith [mul_pos hε hs])
    (blockLength n) (ENNReal.ofReal p) hn
  have hkernel : killedIncrementKernel (ν.map Prod.fst)
      (Set.Icc (lower * scale n) (upper * scale n)) measurableSet_Icc =
      Kernel.ofPartialStep ν (killedMarkedStep (lower * scale n) (upper * scale n) 0)
        (killedMarkedStep_measurable _ _ _) := by
    rw [killedIncrementKernel_eq_ofPartialStep,
      Kernel.ofPartialStep_map_noise ν Prod.fst measurable_fst]
    congr 1
    funext x z
    simp only [killedMarkedStep, sub_zero]
  intro x
  have h := hrow x
  change ENNReal.ofReal p ≤ Kernel.returnKernel
    (killedIncrementKernel (ν.map Prod.fst)
      (Set.Icc (lower * scale n) (upper * scale n)) measurableSet_Icc)
    _ _ _ x Set.univ at h
  rw [hkernel] at h
  simpa only [ENNReal.toReal_ofReal hp.le] using
    ENNReal.toReal_mono (measure_ne_top _ _) h

/-- The endpoint-return part of Mallein arXiv:1503.03762v2 Lemma 2.6:
strict open limiting masses survive the global mark cutoff, uniformly in
the initial return-core state. The finite block includes its terminal step. -/
theorem eventually_returnBlockProbability_ge_of_pathLawLimit
    (threshold : ℕ → ℝ)
    (herror : Tendsto (fun n => (blockLength n : ℝ) *
      ν.real {z | threshold n < z.2}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
      ENNReal.ofReal (p / 2) ≤ iidSequenceLaw ν
        (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
          (threshold n) (blockLength n) x
          (Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)))) := by
  have hrow := eventually_unmarkedReturnRow_ge ν scale blockLength Z hlimit
    hscale hblock hε hp hlower hupper hbelow
  have hretain := Kernel.eventually_pow_restrictNoise_ge_sub ν
    (fun n => killedMarkedStep (lower * scale n) (upper * scale n) 0)
    (fun _ => killedMarkedStep_measurable _ _ _)
    (fun n => {z | z.2 ≤ threshold n})
    (fun _ => measurableSet_le measurable_snd measurable_const)
    (by simpa only [Set.compl_ofPred, not_le] using herror)
    (show 0 < p / 2 by positivity)
  filter_upwards [hrow, hretain] with n hr hn
  intro x
  have hrx := hr x
  rw [Kernel.returnKernel_apply_univ] at hrx
  have h := hn (blockLength n) le_rfl (x : ℝ)
    (Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n))) measurableSet_Icc
  have hret : ENNReal.ofReal (p / 2) ≤
      (Kernel.ofPartialStep ν
        (Kernel.restrictNoise (killedMarkedStep (lower * scale n) (upper * scale n) 0)
          {z | z.2 ≤ threshold n})
        (Kernel.measurable_restrictNoise _ (killedMarkedStep_measurable _ _ _)
          (measurableSet_le measurable_snd measurable_const)) ^ blockLength n) x
        (Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n))) := by
    apply ENNReal.ofReal_le_of_le_toReal
    linarith
  rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw ν _ _ measurableSet_Icc] at hret
  simpa only [endsInPrefix_restrictNoise_killedMarkedStep_iff, Set.ofPred_mem_eq] using hret

/-- The return-product part of Mallein arXiv:1503.03762v2 Lemma 2.6:
a single common eventual index works for every total horizon, with the same
original mark threshold on every return block. -/
theorem eventually_corridorProbability_ge_pow_of_pathLawLimit
    (threshold : ℕ → ℝ)
    (herror : Tendsto (fun n => (blockLength n : ℝ) *
      ν.real {z | threshold n < z.2}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ total : ℕ,
      ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
      ENNReal.ofReal (p / 2) ^ (total / blockLength n + 1) ≤ iidSequenceLaw ν
        (corridorEvent (lower * scale n) (upper * scale n) 0 (threshold n) total x) := by
  have hrow := eventually_unmarkedReturnRow_ge ν scale blockLength Z hlimit
    hscale hblock hε hp hlower hupper hbelow
  have h := Kernel.eventually_pow_le_survival_restrictNoise_of_error_tendsto ν
    (fun n => killedMarkedStep (lower * scale n) (upper * scale n) 0)
    (fun _ => killedMarkedStep_measurable _ _ _)
    (fun n => Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)))
    (fun _ => measurableSet_Icc) (fun n => {z | z.2 ≤ threshold n})
    (fun _ => measurableSet_le measurable_snd measurable_const) hp
    (by simpa only [Set.compl_ofPred, not_le] using herror) hblock hrow
  simpa only [survivesPrefix_killedMarkedStep_iff, corridorEvent,
    Set.mem_ofPred_eq] using h

end
end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
