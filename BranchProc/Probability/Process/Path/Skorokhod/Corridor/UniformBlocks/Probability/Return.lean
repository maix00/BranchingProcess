/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Gluing
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.RationalCoordinate
import BranchProc.Algebra.Order.Monoid.Recurrence
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Feedback.Probability
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Probability.Independence

namespace BranchProc

/-!
# Corridor blocks returning to an interior core

## Public declarations

Let \(E_j^{\mathrm{ret}}\) be rationalUniformPrefixCorridorReturnEvent with
\(m=j\): the first \(j\) uniform blocks stay in the corridor and the value
at the current block endpoint lies in the fixed interior core.

- HasIndepIncrements.measure_prefixCorridorReturn_succ_ge_mul: a finite
  disjoint endpoint-bin cover and a lower bound \(c\) on every translated
  block-return probability imply
  \[
    c\,\mathbb P(E_j^{\mathrm{ret}})
      \le\mathbb P(E_{j+1}^{\mathrm{ret}}).
  \]
- HasIndepIncrements.measure_prefixCorridorReturn_succ_ge_mul_of_glue:
  the same recurrence holds for arbitrary measurable next-block events when
  a deterministic gluing implication places each successful concatenation
  in the next prefix event.
- HasIndepIncrements.pow_le_measure_prefixCorridorReturn_of_bins:
  applying the recurrence over all blocks gives
  \[
    c^N\le\mathbb P(E_N^{\mathrm{ret}}).
  \]

The return condition keeps the observed endpoint away from the outer corridor
boundary. The recurrence uses no stable law, stationarity, zero start, path
regularity or moment condition. It is the finite-bin assembly in Mogul'skii
(1974), Lemma 3 (33), pp. 761--762, reused in Theorem 4, §5;
DOI:10.1137/1119081.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

theorem HasIndepIncrements.measure_prefixCorridorReturn_succ_ge_mul
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (blocks : ℕ) (hblocks : 0 < blocks) (j : Fin blocks)
    (lower upper coreLower coreUpper : ℝ) (I : ι → Set ℝ)
    (binLower binUpper : ι → ℝ) (c : ENNReal)
    (hI : ∀ i, MeasurableSet (I i))
    (hdisj : Pairwise (fun i k => Disjoint (I i) (I k)))
    (hbin : ∀ i b, b ∈ I i → binLower i ≤ b ∧ b ≤ binUpper i)
    (hcover : ∀ ω ∈ rationalUniformPrefixCorridorReturnEvent X
      lower upper coreLower coreUpper hblocks j.val,
      ∃ i, rationalUniformPrefixPath X blocks j.val hblocks ω ⊤ ∈ I i)
    (hc : ∀ i, c ≤ P ((fun ω q =>
      rationalUniformBlockProcessFromTime X hblocks j q ω) ⁻¹'
        rationalCoordinateCorridorReturn
          (lower - binLower i) (upper - binUpper i)
          (coreLower - binLower i) (coreUpper - binUpper i))) :
    c * P (rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks j.val) ≤
      P (rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks (j.val + 1)) := by
  let U : ι → Set (↑RationalCoordinate.UnitInterval → ℝ) :=
    fun i => (rationalUniformPrefixCorridorSet lower upper hblocks j.val ∩
      {x | x ⊤ ∈ Set.Ioo coreLower coreUpper}) ∩ {x | x ⊤ ∈ I i}
  let V : ι → Set (↑RationalCoordinate.UnitInterval → ℝ) :=
    fun i => rationalCoordinateCorridorReturn
      (lower - binLower i) (upper - binUpper i)
      (coreLower - binLower i) (coreUpper - binUpper i)
  have hU : ∀ i, MeasurableSet (U i) := by
    intro i
    exact ((measurableSet_rationalUniformPrefixCorridorSet lower upper hblocks j.val).inter
      (measurableSet_Ioo.preimage (measurable_pi_apply ⊤))).inter
      ((hI i).preimage (measurable_pi_apply ⊤))
  have hV : ∀ i, MeasurableSet (V i) := by
    intro i
    exact measurableSet_rationalCoordinateCorridorReturn _ _ _ _
  have hUdisj : Pairwise (fun i k => Disjoint (U i) (U k)) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro x hxi hxk
    exact Set.disjoint_left.mp (hdisj hik) hxi.2 hxk.2
  have hunion :
      (⋃ i, rationalUniformPrefixPath X blocks j.val hblocks ⁻¹' U i) =
        rationalUniformPrefixCorridorReturnEvent X
          lower upper coreLower coreUpper hblocks j.val := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, U,
      rationalUniformPrefixCorridorReturnEvent,
      rationalUniformPrefixCorridorEvent_eq_preimage]
    constructor
    · rintro ⟨i, ⟨hprefix, hcore⟩, _⟩
      exact ⟨hprefix, hcore⟩
    · rintro ⟨hprefix, hcore⟩
      have hpast : ω ∈ rationalUniformPrefixCorridorReturnEvent X
          lower upper coreLower coreUpper hblocks j.val := by
        exact ⟨by rw [rationalUniformPrefixCorridorEvent_eq_preimage]; exact hprefix,
          hcore⟩
      obtain ⟨i, hi⟩ := hcover ω hpast
      exact ⟨i, ⟨hprefix, hcore⟩, hi⟩
  have hfactor :=
    ProbabilityTheory.HasIndepIncrements.measure_rationalPrefixFiniteChoiceNextBlock_ge_mul
      h hmeas
      blocks hblocks j U V c hU hV hUdisj hc
  rw [hunion] at hfactor
  have hglue :
      (⋃ i, (rationalUniformPrefixPath X blocks j.val hblocks ⁻¹' U i) ∩
        ((fun ω q => rationalUniformBlockProcessFromTime X hblocks j q ω) ⁻¹' V i)) ⊆
      rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks (j.val + 1) := by
    intro ω hω
    obtain ⟨i, hprefix, hnext⟩ := Set.mem_iUnion.mp hω
    have hpast : ω ∈ rationalUniformPrefixCorridorEvent X lower upper hblocks j.val := by
      rw [rationalUniformPrefixCorridorEvent_eq_preimage]
      exact hprefix.1.1
    have hlimits := hbin i _ hprefix.2
    have hnew : ∀ q : ↑RationalCoordinate.UnitInterval,
        lower < X (rationalUniformBlockAbsoluteTime hblocks j q) ω - X 0 ω ∧
          X (rationalUniformBlockAbsoluteTime hblocks j q) ω - X 0 ω < upper := by
      apply rationalUniformBlockProcess_corridor_of_prefix_bin X hblocks j ω
        lower upper (binLower i) (binUpper i) hlimits.1 hlimits.2
      intro q
      have hq := Set.mem_iInter.mp hnext.1 q
      simpa [V, rationalCoordinateCorridor, rationalUniformBlockProcessFromTime,
        rationalTubeBlockIncrement, rationalUniformBlockAbsoluteTime] using hq
    have hreturn : rationalUniformPrefixPath X blocks (j.val + 1) hblocks ω ⊤ ∈
        Set.Ioo coreLower coreUpper := by
      have hend := hnext.2
      change coreLower - binLower i <
        rationalUniformBlockProcessFromTime X hblocks j ⊤ ω ∧
        rationalUniformBlockProcessFromTime X hblocks j ⊤ ω <
          coreUpper - binUpper i at hend
      rw [rationalUniformPrefixPath_top_succ X hblocks j ω]
      change coreLower < _ ∧ _ < coreUpper
      have hblockEq : rationalTubeBlockIncrement hblocks j
          (fun t => X (RationalCoordinate.toNNReal t) ω) ⊤ =
          rationalUniformBlockProcessFromTime X hblocks j ⊤ ω := rfl
      rw [hblockEq]
      constructor <;> linarith
    change ω ∈ rationalUniformPrefixCorridorEvent X lower upper hblocks (j.val + 1) ∩
      {ω | rationalUniformPrefixPath X blocks (j.val + 1) hblocks ω ⊤ ∈
        Set.Ioo coreLower coreUpper}
    rw [rationalUniformPrefixCorridorEvent_succ X lower upper hblocks j]
    exact ⟨⟨hpast, fun q => hnew q⟩, hreturn⟩
  exact hfactor.trans (measure_mono hglue)

/-- Endpoint bins with arbitrary measurable next-block events give a core
return recurrence whenever a deterministic gluing argument places each
successful concatenation back in the next prefix event. This keeps the
probability partition independent of the endpoint topology (`Ioo`, `Ioc`, or
another measurable window). -/
theorem HasIndepIncrements.measure_prefixCorridorReturn_succ_ge_mul_of_glue
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (blocks : ℕ) (hblocks : 0 < blocks) (j : Fin blocks)
    (lower upper coreLower coreUpper : ℝ)
    (I : ι → Set ℝ)
    (V : ι → Set (↑RationalCoordinate.UnitInterval → ℝ))
    (c : ENNReal)
    (hI : ∀ i, MeasurableSet (I i))
    (hV : ∀ i, MeasurableSet (V i))
    (hdisj : Pairwise (fun i k => Disjoint (I i) (I k)))
    (hcover : ∀ ω ∈ rationalUniformPrefixCorridorReturnEvent X
      lower upper coreLower coreUpper hblocks j.val,
      ∃ i, rationalUniformPrefixPath X blocks j.val hblocks ω ⊤ ∈ I i)
    (hc : ∀ i, c ≤ P ((fun ω q =>
      rationalUniformBlockProcessFromTime X hblocks j q ω) ⁻¹' V i))
    (hglue : ∀ ω i,
      ω ∈ rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks j.val →
      rationalUniformPrefixPath X blocks j.val hblocks ω ⊤ ∈ I i →
      (fun q => rationalUniformBlockProcessFromTime X hblocks j q ω) ∈ V i →
      ω ∈ rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks (j.val + 1)) :
    c * P (rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks j.val) ≤
      P (rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks (j.val + 1)) := by
  let U : ι → Set (↑RationalCoordinate.UnitInterval → ℝ) :=
    fun i => (rationalUniformPrefixCorridorSet lower upper hblocks j.val ∩
      {x | x ⊤ ∈ Set.Ioo coreLower coreUpper}) ∩ {x | x ⊤ ∈ I i}
  have hU : ∀ i, MeasurableSet (U i) := by
    intro i
    exact ((measurableSet_rationalUniformPrefixCorridorSet lower upper
      hblocks j.val).inter
      (measurableSet_Ioo.preimage (measurable_pi_apply ⊤))).inter
      ((hI i).preimage (measurable_pi_apply ⊤))
  have hUdisj : Pairwise (fun i k => Disjoint (U i) (U k)) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro x hxi hxk
    exact Set.disjoint_left.mp (hdisj hik) hxi.2 hxk.2
  have hunion :
      (⋃ i, rationalUniformPrefixPath X blocks j.val hblocks ⁻¹' U i) =
        rationalUniformPrefixCorridorReturnEvent X
          lower upper coreLower coreUpper hblocks j.val := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, U,
      rationalUniformPrefixCorridorReturnEvent,
      rationalUniformPrefixCorridorEvent_eq_preimage,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨i, ⟨⟨hprefix, hcore⟩, hbin⟩⟩
      exact ⟨hprefix, hcore⟩
    · rintro ⟨hprefix, hcore⟩
      have hpast : ω ∈ rationalUniformPrefixCorridorReturnEvent X
          lower upper coreLower coreUpper hblocks j.val :=
        ⟨by rw [rationalUniformPrefixCorridorEvent_eq_preimage]; exact hprefix,
          hcore⟩
      obtain ⟨i, hi⟩ := hcover ω hpast
      exact ⟨i, ⟨⟨hprefix, hcore⟩, hi⟩⟩
  have hfactor :=
    ProbabilityTheory.HasIndepIncrements.measure_rationalPrefixFiniteChoiceNextBlock_ge_mul
      h hmeas
      blocks hblocks j U V c hU hV hUdisj hc
  rw [hunion] at hfactor
  apply hfactor.trans
  apply measure_mono
  intro ω hω
  obtain ⟨i, hprefix, hnext⟩ := Set.mem_iUnion.mp hω
  change rationalUniformPrefixPath X blocks j.val hblocks ω ∈ U i at hprefix
  simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq] at hprefix
  have hpastprefix : ω ∈ rationalUniformPrefixCorridorEvent X lower upper
      hblocks j.val := by
    rw [rationalUniformPrefixCorridorEvent_eq_preimage]
    exact hprefix.1.1
  have hpast : ω ∈ rationalUniformPrefixCorridorReturnEvent X
      lower upper coreLower coreUpper hblocks j.val := by
    exact ⟨hpastprefix, hprefix.1.2⟩
  exact hglue ω i hpast hprefix.2 hnext

/-- The finite-bin version of the full core-return block lower bound. -/
theorem HasIndepIncrements.pow_le_measure_prefixCorridorReturn_of_bins
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (blocks : ℕ) (hblocks : 0 < blocks)
    (lower upper coreLower coreUpper : ℝ)
    (hcore : coreLower < 0 ∧ 0 < coreUpper)
    (I : Fin blocks → ι → Set ℝ)
    (binLower binUpper : Fin blocks → ι → ℝ) (c : ENNReal)
    (hI : ∀ j i, MeasurableSet (I j i))
    (hdisj : ∀ j, Pairwise (fun i k => Disjoint (I j i) (I j k)))
    (hbin : ∀ j i b, b ∈ I j i → binLower j i ≤ b ∧ b ≤ binUpper j i)
    (hcover : ∀ j ω,
      ω ∈ rationalUniformPrefixCorridorReturnEvent X
        lower upper coreLower coreUpper hblocks j.val →
      ∃ i, rationalUniformPrefixPath X blocks j.val hblocks ω ⊤ ∈ I j i)
    (hc : ∀ j i, c ≤ P ((fun ω q =>
      rationalUniformBlockProcessFromTime X hblocks j q ω) ⁻¹'
        rationalCoordinateCorridorReturn
          (lower - binLower j i) (upper - binUpper j i)
          (coreLower - binLower j i) (coreUpper - binUpper j i))) :
    c ^ blocks ≤ P (rationalUniformPrefixCorridorReturnEvent X
      lower upper coreLower coreUpper hblocks blocks) := by
  apply IsOrderedMonoid.pow_le_of_mul_le_succ
    (fun m => P (rationalUniformPrefixCorridorReturnEvent X
      lower upper coreLower coreUpper hblocks m)) blocks c
    (by simp [rationalUniformPrefixCorridorReturnEvent_zero, hcore])
  intro j hj
  let j : Fin blocks := ⟨j, hj⟩
  exact BranchProc.ProbabilityTheory.HasIndepIncrements.measure_prefixCorridorReturn_succ_ge_mul (h := h) hmeas blocks hblocks j
    lower upper coreLower coreUpper (I j) (binLower j) (binUpper j) c
    (hI j) (hdisj j) (hbin j) (hcover j) (hc j)

end ProbabilityTheory
