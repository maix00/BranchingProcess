/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.EndpointBlocks
public import BranchProc.Probability.Process.StationaryIncrements.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Probability.Return
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Cover
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.Segment
import BranchProc.Probability.Process.IndepIncrements.TimeChange
import BranchProc.Algebra.Order.Monoid.Recurrence
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Gluing
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Probability.Stationarity
import Mathlib.Order.CompleteLattice.Lemmas

namespace BranchProc

/-!
# Endpoint-window block lower bounds

## Public declarations

- `BranchProc.ProbabilityTheory.Corridor.EndpointBlocks.shift` and
  `BranchProc.ProbabilityTheory.Corridor.EndpointBlocks.rationalEvent` describe the
  seven endpoint windows `(i−1)εa < X_end ≤ (i+1)εa`, `i∈{−3,…,3}`,
  within the corridor `(-a,a)`.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor`:
  a unit horizon of `N` equal blocks has corridor probability at least
  the `N`th power of the minimum of those seven block-return probabilities,
  with the outer corridor enlarged by the factor `1+4ε`.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover`:
  any `N` complete blocks covering `T` give the same `N`th-power lower bound
  on the full horizon `T`, including its terminal partial block.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_horizon`:
  for any `c>0`, the same lower bound uses `⌊1/c⌋+1` blocks of duration
  `c`; their total horizon exceeds one and is then restricted to one.

The process has measurable coordinates, stationary independent increments,
and a.s. càdlàg paths. No zero start, stable law or moment is required;
`c≤1` is unnecessary. This is Mogul'skii (1974), Lemma 3 (33),
pp. 761--762, reused in Theorem 4, §5; *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755--765; English translation, *Theory of
Probability and Its Applications* 19(4) (1975), 726--736,
DOI:10.1137/1119081. The proof retains the source endpoint-bin argument.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

/-- Probability of one prescribed endpoint window on the first block of a
uniform partition. Keeping this abbreviation separate avoids unfolding the
path event while selecting a term from the finite infimum. -/
private def rationalBlockEndpointProbability
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (blocks : ℕ) (hblocks : 0 < blocks) (a ε : ℝ) (i : Fin 7) : ENNReal :=
  P ((fun ω s => rationalUniformBlockProcessFromTime X hblocks
    ⟨0, hblocks⟩ s ω) ⁻¹' Corridor.EndpointBlocks.rationalEvent a ε i)

/-- Five disjoint endpoint bins cover the invariant core `(-2d,2d)`. -/
private noncomputable def blockEndpointBin (d : ℝ) (i : Fin 5) : Set ℝ :=
  Set.Ioo (-2 * d) (2 * d) ∩
    Set.Ioc (((i.val : ℝ) - 5 / 2) * d) (((i.val : ℝ) - 3 / 2) * d)

private lemma mem_blockEndpointBin_iff {d x : ℝ} (i : Fin 5) :
    x ∈ blockEndpointBin d i ↔
      -2 * d < x ∧ x < 2 * d ∧
        (((i.val : ℝ) - 5 / 2) * d < x ∧
          x ≤ ((i.val : ℝ) - 3 / 2) * d) := by
  change x ∈ Set.Ioo (-2 * d) (2 * d) ∩
    Set.Ioc (((i.val : ℝ) - 5 / 2) * d) (((i.val : ℝ) - 3 / 2) * d) ↔ _
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hwindow⟩
    exact ⟨hlo, hhi, hwindow⟩
  · rintro ⟨hlo, hhi, hwindow⟩
    exact ⟨⟨hlo, hhi⟩, hwindow⟩

private lemma blockEndpointBin_measurable (d : ℝ) (i : Fin 5) :
    MeasurableSet (blockEndpointBin d i) := by
  exact measurableSet_Ioo.inter measurableSet_Ioc

private lemma blockEndpointBin_disjoint (d : ℝ) :
    Pairwise (fun i j : Fin 5 => Disjoint (blockEndpointBin d i)
      (blockEndpointBin d j)) := by
  classical
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hxi' := (mem_blockEndpointBin_iff i).mp hxi
  have hxj' := (mem_blockEndpointBin_iff j).mp hxj
  have hd : 0 < d := by nlinarith [hxi'.1, hxi'.2.1]
  have hij' : i.val < j.val ∨ j.val < i.val := by omega
  rcases hij' with hlt | hlt
  · have hindex : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hlt)
    have hstep : ((i.val : ℝ) - 3 / 2) * d ≤
        ((j.val : ℝ) - 5 / 2) * d := by
      nlinarith
    have hcontr : ((i.val : ℝ) - 3 / 2) * d < x :=
      lt_of_le_of_lt hstep hxj'.2.2.1
    exact (not_lt_of_ge hxi'.2.2.2) hcontr
  · have hindex : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hlt)
    have hstep : ((j.val : ℝ) - 3 / 2) * d ≤
        ((i.val : ℝ) - 5 / 2) * d := by
      nlinarith
    have hcontr : ((j.val : ℝ) - 3 / 2) * d < x :=
      lt_of_le_of_lt hstep hxi'.2.2.1
    exact (not_lt_of_ge hxj'.2.2.2) hcontr

private lemma blockEndpointBin_cover {d : ℝ} (hd : 0 < d) :
    Set.Ioo (-2 * d) (2 * d) ⊆ ⋃ i : Fin 5, blockEndpointBin d i := by
  intro x hx
  by_cases h₀ : x ≤ -(3 / 2) * d
  · refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
    apply (mem_blockEndpointBin_iff ⟨0, by omega⟩).2
    constructor
    · exact hx.1
    constructor
    · exact hx.2
    constructor
    · nlinarith [hx.1, hd]
    · simpa using h₀
  · by_cases h₁ : x ≤ -(1 / 2) * d
    · refine Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, ?_⟩
      apply (mem_blockEndpointBin_iff ⟨1, by omega⟩).2
      constructor
      · exact hx.1
      constructor
      · exact hx.2
      constructor <;> norm_num at * <;> nlinarith [hd]
    · by_cases h₂ : x ≤ (1 / 2) * d
      · refine Set.mem_iUnion.mpr ⟨⟨2, by omega⟩, ?_⟩
        apply (mem_blockEndpointBin_iff ⟨2, by omega⟩).2
        constructor
        · exact hx.1
        constructor
        · exact hx.2
        constructor <;> norm_num at * <;> nlinarith [hd]
      · by_cases h₃ : x ≤ (3 / 2) * d
        · refine Set.mem_iUnion.mpr ⟨⟨3, by omega⟩, ?_⟩
          apply (mem_blockEndpointBin_iff ⟨3, by omega⟩).2
          constructor
          · exact hx.1
          constructor
          · exact hx.2
          constructor <;> norm_num at * <;> nlinarith [hd]
        · refine Set.mem_iUnion.mpr ⟨⟨4, by omega⟩, ?_⟩
          apply (mem_blockEndpointBin_iff ⟨4, by omega⟩).2
          constructor
          · exact hx.1
          constructor
          · exact hx.2
          constructor <;> norm_num at * <;> nlinarith [hd]

set_option maxHeartbeats 1000000 in
/-- Seven endpoint windows produce a lower bound for a whole unit-time
corridor. The proof uses five endpoint bins, with no positivity assumption on
the minimum block probability. -/
theorem HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (blocks : ℕ) (hblocks : 0 < blocks) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) :
    (⨅ i : Fin 7, P ((fun ω q => rationalUniformBlockProcessFromTime X
        hblocks ⟨0, hblocks⟩ q ω) ⁻¹' Corridor.EndpointBlocks.rationalEvent a ε i)) ^ blocks ≤
      P (fullSegmentCorridorEvent X 0 1
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := by
  let d : ℝ := ε * a
  let coreLower : ℝ := -2 * d
  let coreUpper : ℝ := 2 * d
  let innerLower : ℝ := -(a * (1 + 2 * ε))
  let innerUpper : ℝ := a * (1 + 2 * ε)
  let V : Fin 5 → Set (↑RationalCoordinate.UnitInterval → ℝ) :=
    fun i => Corridor.EndpointBlocks.rationalEvent a ε ⟨i.val + 1, by omega⟩
  let blockProbability : Fin 7 → ENNReal :=
    rationalBlockEndpointProbability (X := X) (P := P) blocks hblocks a ε
  let q : ENNReal := ⨅ i : Fin 7, blockProbability i
  have hd : 0 < d := mul_pos hε ha
  have hcore : coreLower < 0 ∧ 0 < coreUpper := by
    constructor <;> dsimp [coreLower, coreUpper] <;> nlinarith
  have hzero : 1 ≤ P (rationalUniformPrefixCorridorReturnEvent X
      innerLower innerUpper coreLower coreUpper hblocks 0) := by
    simp [rationalUniformPrefixCorridorReturnEvent_zero, hcore]
  have hprefix : q ^ blocks ≤ P (rationalUniformPrefixCorridorReturnEvent X
      innerLower innerUpper coreLower coreUpper hblocks blocks) := by
    apply IsOrderedMonoid.pow_le_of_mul_le_succ
      (fun m => P (rationalUniformPrefixCorridorReturnEvent X
        innerLower innerUpper coreLower coreUpper hblocks m)) blocks q hzero
    intro j hj
    let j : Fin blocks := ⟨j, hj⟩
    apply BranchProc.ProbabilityTheory.HasIndepIncrements.measure_prefixCorridorReturn_succ_ge_mul_of_glue (h := h) hmeas
      blocks hblocks j innerLower innerUpper coreLower coreUpper
      (blockEndpointBin d) V q
    · exact blockEndpointBin_measurable d
    · intro i
      exact Skorokhod.measurableSet_rationalCoordinateCorridorIocReturnWithMargin
        (-a) a
          ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * ε * a)
          ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * ε * a)
    · exact blockEndpointBin_disjoint d
    · intro ω hω
      exact Set.mem_iUnion.mp (blockEndpointBin_cover hd hω.2)
    · intro i
      have hlaw := BranchProc.ProbabilityTheory.HasIndepIncrements.rationalUniformBlockProcess_identDistrib (h := h)
        hstationary blocks hblocks j ⟨0, hblocks⟩
      have hprob := hlaw.measure_mem_eq
        (Skorokhod.measurableSet_rationalCoordinateCorridorIocReturnWithMargin
          (-a) a
          ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * ε * a)
          ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * ε * a))
      have hprob' : P ((fun ω s => rationalUniformBlockProcessFromTime X hblocks j s ω) ⁻¹'
          Corridor.EndpointBlocks.rationalEvent a ε ⟨i.val + 1, by omega⟩) =
          blockProbability ⟨i.val + 1, by omega⟩ := by
        change P ((fun ω s => rationalUniformBlockProcessFromTime X hblocks j s ω) ⁻¹'
            Corridor.EndpointBlocks.rationalEvent a ε ⟨i.val + 1, by omega⟩) =
          P ((fun ω s => rationalUniformBlockProcessFromTime X hblocks
            ⟨0, hblocks⟩ s ω) ⁻¹'
              Corridor.EndpointBlocks.rationalEvent a ε ⟨i.val + 1, by omega⟩)
        exact hprob
      have hle : q ≤ blockProbability ⟨i.val + 1, by omega⟩ := by
        exact iInf_le (fun k : Fin 7 => blockProbability k) ⟨i.val + 1, by omega⟩
      calc
        q ≤ blockProbability ⟨i.val + 1, by omega⟩ := hle
        _ = P ((fun ω s => rationalUniformBlockProcessFromTime X hblocks
            j s ω) ⁻¹' Corridor.EndpointBlocks.rationalEvent a ε ⟨i.val + 1, by omega⟩) := hprob'.symm
    · intro ω i hpast hbin hnext
      have hxcore : rationalUniformPrefixPath X blocks j.val hblocks ω ⊤ ∈
          Set.Ioo coreLower coreUpper := hpast.2
      have hxbin := (mem_blockEndpointBin_iff i).mp hbin
      have hlocal : (fun s => rationalUniformBlockProcessFromTime X hblocks j s ω) ∈
          Skorokhod.rationalCoordinateCorridorIocReturnWithMargin
            (-a) a
              ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * ε * a)
              ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * ε * a) := by
        simpa [V, Corridor.EndpointBlocks.rationalEvent] using hnext
      rcases hlocal with ⟨⟨margin, hmargin, hpath⟩, hend⟩
      have hblock : ∀ s : ↑RationalCoordinate.UnitInterval,
          innerLower - coreLower <
              rationalTubeBlockIncrement hblocks j
                (fun t => X (RationalCoordinate.toNNReal t) ω) s ∧
            rationalTubeBlockIncrement hblocks j
                (fun t => X (RationalCoordinate.toNNReal t) ω) s < innerUpper - coreUpper := by
        intro s
        have hlocal' := hpath s
        constructor
        · have heq : innerLower - coreLower = -a := by
            simp [innerLower, coreLower, d]
            ring
          rw [heq]
          have hproc := hlocal'.1
          simpa [rationalUniformBlockProcessFromTime, rationalTubeBlockIncrement,
            rationalUniformBlockAbsoluteTime, RationalCoordinate.toNNReal_bot] using
              (show -a < rationalUniformBlockProcessFromTime X hblocks j s ω by
                linarith [hlocal'.1, hmargin])
        · have heq : innerUpper - coreUpper = a := by
            simp [innerUpper, coreUpper, d]
            ring
          rw [heq]
          have hproc := hlocal'.2
          simpa [rationalUniformBlockProcessFromTime, rationalTubeBlockIncrement,
            rationalUniformBlockAbsoluteTime, RationalCoordinate.toNNReal_bot] using
              (show rationalUniformBlockProcessFromTime X hblocks j s ω < a by
                linarith [hlocal'.2, hmargin])
      have hnew := rationalUniformBlockProcess_corridor_of_prefix_bin X hblocks j ω
        innerLower innerUpper coreLower coreUpper
        (le_of_lt hxcore.1) (le_of_lt hxcore.2) hblock
      have hreturn : rationalUniformPrefixPath X blocks (j.val + 1)
          hblocks ω ⊤ ∈ Set.Ioo coreLower coreUpper := by
        have hxwindow : rationalUniformBlockProcessFromTime X hblocks j ⊤ ω ∈
            Set.Ioc
              ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * ε * a)
              ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * ε * a) := hend
        have hshiftLo :
            ((i.val : ℝ) - 5 / 2) * d +
              ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * d) =
                -(3 / 2) * d := by
          rw [show Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ =
              2 - (i.val : ℝ) by
                change 3 - ((i.val + 1 : ℕ) : ℝ) = _
                push_cast
                ring]
          ring
        have hshiftHi :
            ((i.val : ℝ) - 3 / 2) * d +
              ((Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * d) =
                (3 / 2) * d := by
          rw [show Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ =
              2 - (i.val : ℝ) by
                change 3 - ((i.val + 1 : ℕ) : ℝ) = _
                push_cast
                ring]
          ring
        rw [rationalUniformPrefixPath_top_succ]
        have hendEq : rationalTubeBlockIncrement hblocks j
            (fun t => X (RationalCoordinate.toNNReal t) ω) ⊤ =
            rationalUniformBlockProcessFromTime X hblocks j ⊤ ω := rfl
        rw [hendEq]
        constructor
        · have hlo := hxbin.2.2.1
          have hwin :
              (Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * d <
                rationalUniformBlockProcessFromTime X hblocks j ⊤ ω := by
            rw [show (Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * ε * a =
              (Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ - 1) * d by ring] at hxwindow
            exact hxwindow.1
          change -2 * d < _
          nlinarith [hwin, hxbin.2.2.1, hshiftLo, hd]
        · have hhi := hxbin.2.2.2
          have hwin :
              rationalUniformBlockProcessFromTime X hblocks j ⊤ ω ≤
                (Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * d := by
            rw [show (Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * ε * a =
              (Corridor.EndpointBlocks.shift ⟨i.val + 1, by omega⟩ + 1) * d by ring] at hxwindow
            exact hxwindow.2
          change _ < 2 * d
          nlinarith [hwin, hxbin.2.2.2, hshiftHi, hd]
      change ω ∈ rationalUniformPrefixCorridorEvent X innerLower innerUpper
          hblocks (j.val + 1) ∧
        rationalUniformPrefixPath X blocks (j.val + 1) hblocks ω ⊤ ∈
          Set.Ioo coreLower coreUpper
      rw [rationalUniformPrefixCorridorEvent_succ X innerLower innerUpper hblocks j]
      exact ⟨⟨hpast.1, hnew⟩, hreturn⟩
  have hmargin : 0 < 2 * ε * a := by positivity
  have htarget :
      P (rationalUniformPrefixCorridorReturnEvent X innerLower innerUpper
        coreLower coreUpper hblocks blocks) ≤
      P (fullSegmentCorridorEvent X 0 1
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := by
    apply measure_mono_ae
    filter_upwards [hcadlag] with ω hcadlag hω
    have hcoords := rationalUniformPrefixCorridorEvent_full_positions X hblocks
      innerLower innerUpper ω hω.1
    obtain ⟨m, hmpos, hm⟩ := exists_rat_btwn hmargin
    have hrat :
        (fun q => X (RationalCoordinate.toNNReal q) ω - X 0 ω) ∈
          Skorokhod.rationalCoordinateCorridorWithMargin
            (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε)) := by
      refine ⟨m, hmpos, ?_⟩
      intro q
      have hq := Set.mem_iInter.mp hcoords q
      rcases hq with ⟨hlo, hhi⟩
      constructor
      · dsimp [innerLower] at hlo
        nlinarith [hm, hlo]
      · dsimp [innerUpper] at hhi
        nlinarith [hm, hhi]
    have hrat' :
        (fun q => X (0 + 1 * RationalCoordinate.toNNReal q) ω - X 0 ω) ∈
          Skorokhod.rationalCoordinateCorridorWithMargin
            (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε)) := by
      simpa using hrat
    have hfull := (mem_fullSegmentCorridorEvent_iff_rational X 0 1
      (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε)) ω hcadlag).2 hrat'
    simpa [segmentIncrement, RationalCoordinate.toNNReal_bot, one_mul, zero_add] using hfull
  calc
    _ = q ^ blocks := rfl
    _ ≤ P (rationalUniformPrefixCorridorReturnEvent X
        innerLower innerUpper coreLower coreUpper hblocks blocks) := hprefix
    _ ≤ P (fullSegmentCorridorEvent X 0 1
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := htarget

set_option maxHeartbeats 2000000 in
/-- Run `blocks` complete trials of duration `length` covering the requested
horizon, then restrict the resulting corridor. The final partial block is
paid for, and the enlargement factor `1+4ε` is independent of all times. -/
theorem HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (total length : ℝ≥0) (blocks : ℕ) (hblocks : 0 < blocks)
    (hcover : total ≤ (blocks : ℝ≥0) * length)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    (⨅ i : Fin 7, P (fullSegmentCorridorIocReturnEvent X 0
      length (-a) a
      ((Corridor.EndpointBlocks.shift i - 1) * ε * a)
      ((Corridor.EndpointBlocks.shift i + 1) * ε * a))) ^
        blocks ≤
      P (fullSegmentCorridorEvent X 0 total
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := by
  have hblocksReal : 0 < (blocks : ℝ) := Nat.cast_pos.mpr hblocks
  let long : ℝ≥0 := (blocks : ℝ≥0) * length
  have hlong : total ≤ long := hcover
  have hboundary :
      (rationalUniformBlockBoundary blocks 1 hblocks : ℝ) =
        1 / (blocks : ℝ) := by
    simp [rationalUniformBlockBoundary]
    rfl
  have htimeReal :
      (long : ℝ) * (rationalUniformBlockBoundary blocks 1 hblocks : ℝ) = (length : ℝ) := by
    rw [show (long : ℝ) = (blocks : ℝ) * length by rfl, hboundary]
    field_simp [ne_of_gt hblocksReal]
  have htime : long * rationalUniformBlockBoundary blocks 1 hblocks =
      (length : ℝ≥0) := by
    apply NNReal.coe_injective
    exact htimeReal
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => X (long * t) ω
  have hY : HasIndepIncrements Y P :=
    BranchProc.ProbabilityTheory.HasIndepIncrements.comp_time (hX := h) (fun t => long * t) (fun _ _ hst => mul_le_mul_of_nonneg_left hst long.property)
  have hYstationary : HasStationaryIncrements Y P := by
    intro s t
    simpa only [Y, mul_add, mul_zero] using hstationary (long * s) (long * t)
  have hYmeas (t : ℝ≥0) : AEMeasurable (Y t) P := hmeas _
  have hYcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := by
    filter_upwards [hcadlag] with ω hω
    exact BranchProc.IsCadlag.comp_monotone_continuous (hf := hω)
      (fun _ _ hst => mul_le_mul_of_nonneg_left hst long.property)
      (continuous_const.mul continuous_id)
  have hmain := BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor (h := hY)
    hYstationary hYmeas hYcadlag blocks hblocks a ε ha hε
  let τ : ℝ≥0 := length
  let core (i : Fin 7) : ℝ × ℝ :=
    (((Corridor.EndpointBlocks.shift i - 1) * ε * a),
      ((Corridor.EndpointBlocks.shift i + 1) * ε * a))
  let pLong : Fin 7 → ENNReal := fun i =>
    P ((fun ω q => rationalUniformBlockProcessFromTime Y hblocks
      ⟨0, hblocks⟩ q ω) ⁻¹'
        Corridor.EndpointBlocks.rationalEvent a ε i)
  let pShort : Fin 7 → ENNReal := fun i =>
    P (fullSegmentCorridorIocReturnEvent X 0 τ (-a) a
      (core i).1 (core i).2)
  have hfirst := rationalUniformBlockProcess_zero_eq_initial Y hblocks
  have hprocess :
      (fun ω q => rationalUniformBlockProcessFromTime Y hblocks
        ⟨0, hblocks⟩ q ω) =
      (fun ω q =>
        (X (τ * RationalCoordinate.toNNReal q) ω - X 0 ω)) := by
    rw [hfirst]
    funext ω q
    simp only [Y]
    have htimeQ : long * (rationalUniformBlockBoundary blocks 1 hblocks *
        RationalCoordinate.toNNReal q) =
          τ * RationalCoordinate.toNNReal q := by
      rw [← mul_assoc, htime]
    rw [htimeQ]
    simp
  have hprob : ∀ i : Fin 7, pLong i = pShort i := by
    intro i
    have hset :
        (fun ω q => rationalUniformBlockProcessFromTime Y hblocks
          ⟨0, hblocks⟩ q ω) ⁻¹'
          Corridor.EndpointBlocks.rationalEvent a ε i =
        (fun ω q => X (τ * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹'
          Skorokhod.rationalCoordinateCorridorIocReturnWithMargin
            (-a) a
            ((Corridor.EndpointBlocks.shift i - 1) * ε * a)
            ((Corridor.EndpointBlocks.shift i + 1) * ε * a) := by
      ext ω
      rw [hprocess]
      rfl
    have hmeas := measure_fullSegmentCorridorIocReturnEvent_eq_rational
      P X 0 τ (-a) a (core i).1 (core i).2 hcadlag
    have hmeas' :
        P ((fun ω q => X (τ * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹'
          Skorokhod.rationalCoordinateCorridorIocReturnWithMargin
            (-a) a (core i).1 (core i).2) = pShort i := by
      simpa [pShort, τ, core, zero_add, mul_comm] using hmeas
    change P ((fun ω q => rationalUniformBlockProcessFromTime Y hblocks
      ⟨0, hblocks⟩ q ω) ⁻¹'
        Corridor.EndpointBlocks.rationalEvent a ε i) = pShort i
    rw [hset, hmeas']
  have hInf : (⨅ i : Fin 7, pLong i) = (⨅ i : Fin 7, pShort i) :=
    iInf_congr hprob
  have hmain' : (⨅ i : Fin 7, pShort i) ^ blocks ≤
      P (fullSegmentCorridorEvent Y 0 1
        (-(a * (1 + 4 * ε)))
        (a * (1 + 4 * ε))) := by
    rw [← hInf]
    simpa [pLong, core] using hmain
  have hscaledSubset :
      fullSegmentCorridorEvent Y 0 1
        (-(a * (1 + 4 * ε)))
        (a * (1 + 4 * ε)) ⊆
      fullSegmentCorridorEvent X 0 long
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε)) := by
    intro ω hω
    simpa only [fullSegmentCorridorEvent, segmentIncrement, Y, zero_add,
      mul_zero, one_mul] using hω
  have hshortSubset :
      fullSegmentCorridorEvent X 0 long
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε)) ⊆
      fullSegmentCorridorEvent X 0 total
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε)) := by
    intro ω hω
    rw [mem_fullSegmentCorridorEvent_iff_forall_le] at hω ⊢
    obtain ⟨margin, hm, hp⟩ := hω
    exact ⟨margin, hm, fun t ht => hp t (ht.trans hlong)⟩
  calc
    _ = (⨅ i : Fin 7, pShort i) ^ blocks := by
      simp [pShort, core, τ]
    _ ≤ P (fullSegmentCorridorEvent Y 0 1
        (-(a * (1 + 4 * ε)))
        (a * (1 + 4 * ε))) := hmain'
    _ ≤ P (fullSegmentCorridorEvent X 0 long
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := measure_mono hscaledSubset
    _ ≤ P (fullSegmentCorridorEvent X 0 total
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := measure_mono hshortSubset

/-- The source exponent `⌊1/c⌋+1` covers the unit horizon for every `c>0`;
there is no need to impose `c≤1`. -/
theorem HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_horizon
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (a ε c : ℝ) (ha : 0 < a) (hε : 0 < ε) (hc : 0 < c) :
    (⨅ i : Fin 7, P (fullSegmentCorridorIocReturnEvent X 0
      ⟨c, hc.le⟩ (-a) a
      ((Corridor.EndpointBlocks.shift i - 1) * ε * a)
      ((Corridor.EndpointBlocks.shift i + 1) * ε * a))) ^ (⌊c⁻¹⌋₊ + 1) ≤
      P (fullSegmentCorridorEvent X 0 1
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) := by
  let duration : ℝ≥0 := ⟨c, hc.le⟩
  have hcover : (1 : ℝ≥0) ≤ ((⌊c⁻¹⌋₊ + 1 : ℕ) : ℝ≥0) * duration := by
    apply NNReal.coe_le_coe.mp
    change (1 : ℝ) ≤ (⌊c⁻¹⌋₊ + 1 : ℕ) * c
    have hf := Nat.lt_floor_add_one (c⁻¹)
    have hm := (mul_lt_mul_of_pos_right hf hc)
    have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
    simpa only [Nat.cast_add, Nat.cast_one, hinv] using hm.le
  simpa only using BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover (h := h)
    hstationary hmeas hcadlag 1 duration (⌊c⁻¹⌋₊ + 1) (by omega) hcover a ε ha hε

end ProbabilityTheory

end
