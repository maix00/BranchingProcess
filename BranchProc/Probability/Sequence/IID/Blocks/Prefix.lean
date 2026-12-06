/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.Block
public import BranchProc.Probability.Sequence.Filtration
public import BranchProc.Probability.Sequence.IID.Basic

import BranchProc.Probability.Sequence.IID.Blocks.Consecutive

namespace BranchProc

/-!
# Independent finite prefixes and following IID blocks

## Public declarations

- `iidSequenceLaw_measure_prefix_inter_tail_eq_mul`: independence of a prefix event and the complete shifted IID tail.

- `BranchProc.ProbabilityTheory.iidSequenceLaw_measure_prefix_inter_block_eq_mul`:
  if $A$ is measurable from the first $m$ coordinates and $B$ is a
  measurable event of the next $r$ coordinates, then
  $\mathbb P(A\cap B)=\mathbb P(A)\mathbb P(B_0)$, where $B_0$
  is the same block event at the origin.

- `BranchProc.ProbabilityTheory.iidSequenceLaw_measure_blockPair_preimage_ge`:
  for measurable `A` in the first `m` coordinates and measurable
  `C ⊆ (Fin m → E) × (Fin r → E)`, if every `C`-section at `u ∈ A` has measure
  at least `s`, then the pair `(f, g)` of the two consecutive blocks lies in
  `C` with probability at least `P(A) · s`. No single event contained in every
  section is required.

This is the deterministic-prefix specialization of independent IID
coordinate blocks. It abstracts the independent-block factorization in the
proof of equation (3.1) in Lemma 3.1, pp. 482--483, of Erwin Bolthausen,
*On a Functional Central Limit Theorem for Random Walks Conditioned to Stay
Positive*, Ann. Probab. 4(3) (1976), 480--485, DOI 10.1214/aop/1176996098.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- An event determined by the first `start` IID coordinates factors
from an event of the next `length` coordinates. This abstracts the
independent-block factorization in the proof of equation (3.1) in Lemma 3.1,
pp. 482--483, of Erwin Bolthausen, *On a Functional Central Limit Theorem for
Random Walks Conditioned to Stay Positive*, Ann. Probab. 4(3) (1976),
480--485, DOI 10.1214/aop/1176996098. -/
theorem iidSequenceLaw_measure_prefix_inter_block_eq_mul
    {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (start length : ℕ) (pastSet : Set (ℕ → E))
    (hprefix : MeasurableSet[sequencePrefixFiltration (E := E) start] pastSet)
    (event : Set (Fin length → E)) (hevent : MeasurableSet event) :
    (iidSequenceLaw ν)
        (pastSet ∩
          (Combinatorics.Sequence.blockCoordinates start length) ⁻¹' event) =
      (iidSequenceLaw ν) pastSet *
        (iidSequenceLaw ν)
          ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹' event) := by
  let past := Combinatorics.Sequence.blockCoordinates (E := E) 0 start
  let future := Combinatorics.Sequence.blockCoordinates (E := E) start length
  have hpast : MeasurableSet[MeasurableSpace.comap past inferInstance] pastSet := by
    rw [show MeasurableSpace.comap past inferInstance =
      sequencePrefixFiltration (E := E) start by
        exact (sequencePrefixFiltration_eq_comap_blockCoordinates start).symm]
    exact hprefix
  obtain ⟨pastEvent, hpastEvent, hpastPreimage⟩ :=
    (MeasurableSpace.measurableSet_comap).1 hpast
  have hindep := indepFun_blockCoordinates_blockCoordinates ν 0 start length
  have hfactor := hindep.measure_inter_preimage_eq_mul
    pastEvent event hpastEvent hevent
  have hfuture :
      (iidSequenceLaw ν) (future ⁻¹' event) =
        (iidSequenceLaw ν)
          ((Combinatorics.Sequence.blockCoordinates 0 length) ⁻¹' event) := by
    calc
      _ = ((iidSequenceLaw ν).map future) event :=
        (Measure.map_apply (μ := iidSequenceLaw ν)
          (measurable_blockCoordinates start length) hevent).symm
      _ = ((iidSequenceLaw ν).map
          (Combinatorics.Sequence.blockCoordinates 0 length)) event := by
        rw [iidSequenceLaw_map_blockCoordinates]
      _ = _ := Measure.map_apply (μ := iidSequenceLaw ν)
        (measurable_blockCoordinates 0 length) hevent
  simpa only [past, future, Nat.zero_add, ← hpastPreimage, hfuture]
    using hfactor

/-- A prefix-measurable event and a measurable event of the entire subsequent
IID sequence have product probability. -/
theorem iidSequenceLaw_measure_prefix_inter_tail_eq_mul {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (n : ℕ) (A B : Set (ℕ → E))
    (hA : MeasurableSet[sequencePrefixFiltration (E := E) n] A)
    (hB : MeasurableSet B) :
    iidSequenceLaw ν (A ∩ (fun sequence k => sequence (n+k)) ⁻¹' B) =
      iidSequenceLaw ν A * iidSequenceLaw ν B := by
  rw [sequencePrefixFiltration_eq_comap_blockCoordinates] at hA
  obtain ⟨C,hC,hpre⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have h := (indepFun_blockCoordinates_natAdd ν 0 n).measure_inter_preimage_eq_mul
    C B hC hB
  simp only [Nat.zero_add,hpre] at h
  have htail : iidSequenceLaw ν ((fun sequence k => sequence (n+k)) ⁻¹' B) =
      iidSequenceLaw ν B := by
    rw [← Measure.map_apply (Measurable.of_eval fun k => measurable_pi_apply (n+k)) hB,
      iidSequenceLaw_map_natAdd]
  rw [htail] at h
  exact h

/-- A measurable set `C` of two consecutive finite blocks of an IID sequence
has probability at least the probability of a prefix set `A` times any lower
bound on the `C`-sections over `A`. The second block is independent of the
prefix block, so no event common to all sections is needed; a common event
would be strictly stronger and may be empty. -/
theorem iidSequenceLaw_measure_blockPair_preimage_ge
    {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    {p r : ℕ}
    (A : Set (Fin p → E)) (C : Set ((Fin p → E) × (Fin r → E)))
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (s : ℝ≥0∞)
    (hs : ∀ u ∈ A, s ≤ Measure.pi (fun _ : Fin r => ν) (Prod.mk u ⁻¹' C)) :
    Measure.pi (fun _ : Fin p => ν) A * s ≤
      iidSequenceLaw ν ((fun ω => (Combinatorics.Sequence.blockCoordinates (E := E) 0 p ω,
        Combinatorics.Sequence.blockCoordinates (E := E) p r ω)) ⁻¹' C) := by
  classical
  let f := Combinatorics.Sequence.blockCoordinates (E := E) 0 p
  let g := Combinatorics.Sequence.blockCoordinates (E := E) p r
  have hmapf : (iidSequenceLaw ν).map f = Measure.pi (fun _ : Fin p => ν) := by
    have hcoords : f = (fun sequence : ℕ → E => fun i : Fin p => sequence i.val) := by
      funext sequence i
      simp [f, Combinatorics.Sequence.blockCoordinates]
    rw [hcoords, iidSequenceLaw_map_finPrefix]
  have hmapg : (iidSequenceLaw ν).map g = Measure.pi (fun _ : Fin r => ν) := by
    rw [show g = Combinatorics.Sequence.blockCoordinates (E := E) p r from rfl,
      iidSequenceLaw_map_blockCoordinates ν p r]
    have hcoords : Combinatorics.Sequence.blockCoordinates (E := E) 0 r =
        (fun sequence : ℕ → E => fun i : Fin r => sequence i.val) := by
      funext sequence i
      simp [Combinatorics.Sequence.blockCoordinates]
    rw [hcoords, iidSequenceLaw_map_finPrefix]
  have hindep : IndepFun f g (iidSequenceLaw ν) := by
    simpa [f, g, Nat.zero_add] using indepFun_blockCoordinates_blockCoordinates ν 0 p r
  have hmap : (iidSequenceLaw ν).map (fun ω => (f ω, g ω)) =
      ((iidSequenceLaw ν).map f).prod ((iidSequenceLaw ν).map g) :=
    hindep.map_prod_eq_prod_map_map (measurable_blockCoordinates 0 p).aemeasurable
      (measurable_blockCoordinates p r).aemeasurable
  have hpair : Measurable (fun ω : ℕ → E => (f ω, g ω)) :=
    (measurable_blockCoordinates 0 p).prodMk (measurable_blockCoordinates p r)
  have hprod : ((iidSequenceLaw ν).map f).prod ((iidSequenceLaw ν).map g) C =
      ∫⁻ u, Measure.pi (fun _ : Fin r => ν) (Prod.mk u ⁻¹' C)
        ∂Measure.pi (fun _ : Fin p => ν) := by
    rw [hmapf, hmapg, Measure.prod_apply hC]
  have hmono : ∀ u, A.indicator (fun _ => s) u ≤
      Measure.pi (fun _ : Fin r => ν) (Prod.mk u ⁻¹' C) := by
    intro u
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu]
      exact hs u hu
    · rw [Set.indicator_of_notMem hu]
      exact zero_le
  have hL : (iidSequenceLaw ν) ((fun ω => (f ω, g ω)) ⁻¹' C) =
      ((iidSequenceLaw ν).map f).prod ((iidSequenceLaw ν).map g) C := by
    rw [← Measure.map_apply hpair hC, hmap]
  rw [hL, hprod]
  calc Measure.pi (fun _ : Fin p => ν) A * s
      = ∫⁻ u, A.indicator (fun _ => s) u ∂Measure.pi (fun _ : Fin p => ν) := by
        rw [lintegral_indicator_const hA]
        simp [mul_comm]
    _ ≤ ∫⁻ u, Measure.pi (fun _ : Fin r => ν) (Prod.mk u ⁻¹' C)
          ∂Measure.pi (fun _ : Fin p => ν) := lintegral_mono hmono

end ProbabilityTheory

end
