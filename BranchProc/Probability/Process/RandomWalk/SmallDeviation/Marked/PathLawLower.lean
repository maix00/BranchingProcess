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
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow.Lemmas.IndexSelection

namespace BranchProc

/-!
# Marked transition and return blocks from a functional path limit

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_transitionBlockProbability_ge_of_pathLawLimit`:
  the same finite-window transfer for different initial and terminal core
  centers, uniform over the initial core; marks may be correlated with steps.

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

private lemma eventually_unmarkedTransitionRow_ge
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (blockLength : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (RandomWalk.normalizedStepBlockCadlagPathIcc scale blockLength)
      atTop Z (fun _ => iidSequenceLaw (ν.map Prod.fst)) P)
    (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (hblock : ∀ᶠ n in atTop, 0 < blockLength n)
    {lower upper sourceCenter targetCenter ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hlower : lower - sourceCenter + 4 * ε < 0)
    (hupper : 0 < upper - sourceCenter - 4 * ε)
    (hbelow : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      ENNReal.ofReal p < P.map Z
        (Skorokhod.rangeInOpenIntervalEndsIn
          (lower - sourceCenter + 4 * ε) (upper - sourceCenter - 4 * ε)
          (targetCenter - sourceCenter + ((i : ℝ) - 1) * ε)
          (targetCenter - sourceCenter + ((i : ℝ) + 1) * ε))) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Icc ((sourceCenter - 3 * ε) * scale n)
        ((sourceCenter + 3 * ε) * scale n),
      p ≤ ((Kernel.ofPartialStep ν
        (killedMarkedStep (lower * scale n) (upper * scale n) 0)
        (killedMarkedStep_measurable _ _ _) ^ blockLength n) x
        (Set.Icc ((targetCenter - 3 * ε) * scale n)
          ((targetCenter + 3 * ε) * scale n))).toReal := by
  let corridor := fun i : ℤ => Skorokhod.rangeInOpenIntervalEndsIn
    (lower - sourceCenter + 4 * ε) (upper - sourceCenter - 4 * ε)
    (targetCenter - sourceCenter + ((i : ℝ) - 1) * ε)
    (targetCenter - sourceCenter + ((i : ℝ) + 1) * ε)
  have hbands : ∀ᶠ n in atTop, ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      ENNReal.ofReal p ≤ normalizedStepBlockPathLaw (ν.map Prod.fst)
        scale blockLength n (corridor i) := by
    apply (Finset.Icc (-3 : ℤ) 3).eventually_all.2
    intro i hi
    have hport :=
      BranchProc.ProbabilityTheory.MeasureTheory.TendstoInDistribution.measure_skorokhodCorridorEndsIn_le_liminf
        hlimit
      (lower - sourceCenter + 4 * ε) (upper - sourceCenter - 4 * ε)
      (targetCenter - sourceCenter + ((i : ℝ) - 1) * ε)
      (targetCenter - sourceCenter + ((i : ℝ) + 1) * ε)
    have hstrict : ENNReal.ofReal p < atTop.liminf
        (fun n => normalizedStepBlockPathLaw (ν.map Prod.fst) scale blockLength n (corridor i)) :=
      (hbelow i hi).trans_le (by simpa [corridor, normalizedStepBlockPathLaw] using hport)
    have hbounded : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n => normalizedStepBlockPathLaw (ν.map Prod.fst) scale blockLength n (corridor i)) :=
      Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => bot_le)
    exact (eventually_lt_of_lt_liminf hstrict hbounded).mono fun _ h => h.le
  filter_upwards [hbands, hscale, hblock] with n hn hs hb
  intro x hx
  have hx' : x - sourceCenter * scale n ∈
      Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)) := by
    constructor <;> nlinarith only [hx.1, hx.2]
  obtain ⟨i, hi, hnear⟩ := exists_nearbyEndpointWindowIndex (mul_pos hε hs) hx'
  have hkernel : killedIncrementKernel (ν.map Prod.fst)
      (Set.Icc (lower * scale n) (upper * scale n)) measurableSet_Icc =
      Kernel.ofPartialStep ν (killedMarkedStep (lower * scale n) (upper * scale n) 0)
        (killedMarkedStep_measurable _ _ _) := by
    rw [killedIncrementKernel_eq_ofPartialStep, Kernel.ofPartialStep_map_noise ν Prod.fst measurable_fst]
    congr 1
    funext y z
    simp only [killedMarkedStep, sub_zero]
  apply (le_of_eq (ENNReal.toReal_ofReal hp.le).symm).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← hkernel, killedIncrementKernel_pow_apply_eq_staysIn_endsIn
    _ _ _ _ measurableSet_Icc]
  refine (hn i hi).trans ?_
  rw [normalizedStepBlockPathLaw_apply_shiftedCorridorEndsIn
    _ _ _ _ hb hs hlower hupper]
  apply measure_mono
  rintro increment ⟨hpath, hend⟩
  have hsum (k : Fin (blockLength n + 1)) :
      Fin.partialSum (Combinatorics.Sequence.blockCoordinates 0 (blockLength n) increment) k =
        AdditivePath.displacement k.val increment := by
    rw [partialSum_blockCoordinates, AdditivePath.blockSum_eq_displacement_natAdd]
    simp
  constructor
  · intro k
    have hk := hpath k.succ
    rw [hsum] at hk
    simp only [Fin.val_succ] at hk
    constructor <;> nlinarith only [hk.1, hk.2, hx.1, hx.2, mul_pos hε hs]
  · rw [hsum] at hend
    simp only [Fin.val_last] at hend
    constructor
    · have h := (lt_div_iff₀ hs).1 hend.1
      nlinarith only [h, hnear.1, mul_pos hε hs]
    · have h := (div_lt_iff₀ hs).1 hend.2
      nlinarith only [h, hnear.2, mul_pos hε hs]

/-- A functional limit transfers seven endpoint-window masses to marked
transitions between possibly different initial and terminal cores. This is
Mallein v2 Lemma 2.6's finite-window and cutoff step, pp. 6–7, (2.8),
with both core centers explicit. -/
theorem eventually_transitionBlockProbability_ge_of_pathLawLimit
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (blockLength : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (RandomWalk.normalizedStepBlockCadlagPathIcc scale blockLength)
      atTop Z (fun _ => iidSequenceLaw (ν.map Prod.fst)) P)
    (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (hblock : ∀ᶠ n in atTop, 0 < blockLength n)
    {lower upper sourceCenter targetCenter ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hlower : lower - sourceCenter + 4 * ε < 0)
    (hupper : 0 < upper - sourceCenter - 4 * ε)
    (hbelow : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      ENNReal.ofReal p < P.map Z
        (Skorokhod.rangeInOpenIntervalEndsIn
          (lower - sourceCenter + 4 * ε) (upper - sourceCenter - 4 * ε)
          (targetCenter - sourceCenter + ((i : ℝ) - 1) * ε)
          (targetCenter - sourceCenter + ((i : ℝ) + 1) * ε)))
    (threshold : ℕ → ℝ)
    (herror : Tendsto (fun n => (blockLength n : ℝ) *
      ν.real {z | threshold n < z.2}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Icc ((sourceCenter - 3 * ε) * scale n)
        ((sourceCenter + 3 * ε) * scale n),
      ENNReal.ofReal (p / 2) ≤ iidSequenceLaw ν
        (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
          (threshold n) (blockLength n) x
          (Set.Icc ((targetCenter - 3 * ε) * scale n)
            ((targetCenter + 3 * ε) * scale n))) := by
  have hrow := eventually_unmarkedTransitionRow_ge ν scale blockLength Z hlimit
    hscale hblock hε hp hlower hupper hbelow
  have hretain := Kernel.eventually_pow_restrictNoise_ge_sub ν
    (fun n => killedMarkedStep (lower * scale n) (upper * scale n) 0)
    (fun _ => killedMarkedStep_measurable _ _ _)
    (fun n => {z | z.2 ≤ threshold n})
    (fun _ => measurableSet_le measurable_snd measurable_const)
    (by simpa only [Set.compl_ofPred, not_le] using herror)
    (show 0 < p / 2 by positivity)
  filter_upwards [hrow, hretain] with n hr hn
  intro x hx
  have h := hn (blockLength n) le_rfl x
    (Set.Icc ((targetCenter - 3 * ε) * scale n)
      ((targetCenter + 3 * ε) * scale n)) measurableSet_Icc
  have hret : ENNReal.ofReal (p / 2) ≤
      (Kernel.ofPartialStep ν
        (Kernel.restrictNoise (killedMarkedStep (lower * scale n) (upper * scale n) 0)
          {z | z.2 ≤ threshold n})
        (Kernel.measurable_restrictNoise _ (killedMarkedStep_measurable _ _ _)
          (measurableSet_le measurable_snd measurable_const)) ^ blockLength n) x
        (Set.Icc ((targetCenter - 3 * ε) * scale n)
          ((targetCenter + 3 * ε) * scale n)) := by
    apply ENNReal.ofReal_le_of_le_toReal
    linarith [hr x hx]
  rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw ν _ _ measurableSet_Icc] at hret
  simpa only [endsInPrefix_restrictNoise_killedMarkedStep_iff, Set.ofPred_mem_eq] using hret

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
  have hrow := eventually_unmarkedTransitionRow_ge ν scale blockLength Z hlimit
    hscale hblock hε hp (sourceCenter := 0) (targetCenter := 0)
    (by simpa only [sub_zero] using hlower) (by simpa only [sub_zero] using hupper)
    (by simpa only [sub_zero, zero_add] using hbelow)
  filter_upwards [hrow] with n hn
  intro x
  rw [Kernel.returnKernel_apply_univ]
  have hcore : Set.Icc (((0 : ℝ) - 3 * ε) * scale n) ((0 + 3 * ε) * scale n) =
      Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)) := by
    congr 1 <;> ring
  have hx : (x : ℝ) ∈ Set.Icc ((0 - 3 * ε) * scale n) ((0 + 3 * ε) * scale n) :=
    hcore.symm ▸ x.property
  simpa only [hcore] using hn (x : ℝ) hx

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
  have h := eventually_transitionBlockProbability_ge_of_pathLawLimit ν scale blockLength Z hlimit
    hscale hblock hε hp (sourceCenter := 0) (targetCenter := 0)
    (by simpa only [sub_zero] using hlower) (by simpa only [sub_zero] using hupper)
    (by simpa only [sub_zero, zero_add] using hbelow) threshold herror
  filter_upwards [h] with n hn
  intro x
  have hcore : Set.Icc (((0 : ℝ) - 3 * ε) * scale n) ((0 + 3 * ε) * scale n) =
      Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)) := by
    congr 1 <;> ring
  simpa only [hcore] using hn (x : ℝ) (hcore.symm ▸ x.property)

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
