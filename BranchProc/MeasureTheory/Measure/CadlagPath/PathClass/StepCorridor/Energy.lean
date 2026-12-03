/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Boundary.Partition
public import BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.PathClass.StepCorridor.Boundary

namespace BranchProc

/-!
# Corridor energy and finite unions

This file defines an integrated reciprocal-power cost for extended-real step
corridors and its minimum over a finite union, corresponding to the $H_\alpha$
cost and the classes $M_2$ and $M_3$ in Section 1 of A. A. Mogul'skii,
“Small deviations in the sample function space,” *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755–765; English translation, “Small Deviations in
a Space of Trajectories,” *Theory of Probability and Its Applications* 19(4)
(1975), 726–736, DOI 10.1137/1119081. In §1, the corridor cost is
denoted `Hα`, single corridors form `M₂`, and finite unions form `M₃`. The
library uses names that describe these objects' structure. Infinite corridor
width has zero cost. Continuous admissibility ensures positive width at every
interior time; a totalized density keeps the definition meaningful outside
that domain.

## Public declarations

- widthCost α U L is $(U-L)^{-\alpha}$ when the width is finite and positive,
  and is zero for infinite width.
- ContinuousAdmissibleStepCorridor.energy integrates this cost; its value is
  the sum of the cell costs over a common partition of the two boundaries.
- FiniteCorridorUnion α represents a finite union of corridors, and its
  energy is the minimum energy among its members.
-/

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

@[expose] public section

namespace Skorokhod.PathClass.StepCorridor

private lemma lintegral_congr_off_top {f g : unitInterval → ℝ≥0∞}
    (hfg : ∀ t, t ≠ ⊤ → f t = g t) :
    ∫⁻ t : unitInterval, f t ∂volume = ∫⁻ t : unitInterval, g t ∂volume := by
  apply lintegral_congr_ae
  have hne : ∀ᵐ t : unitInterval ∂volume, t ≠ ⊤ :=
    (countable_singleton (⊤ : unitInterval)).ae_notMem volume
  filter_upwards [hne] with t ht
  exact hfg t ht

/-- A nonnegative integrand supported only at the right endpoint has zero
Lebesgue integral. This is the measure-theoretic reason a terminal boundary
knot changes no `Hα` energy. -/
private lemma lintegral_eq_zero_of_eq_zero_off_top {f : unitInterval → ℝ≥0∞}
    (hf : ∀ t, t ≠ ⊤ → f t = 0) :
    ∫⁻ t : unitInterval, f t ∂volume = 0 := by
  rw [lintegral_congr_off_top hf]
  simp

/-- The reciprocal `α`-power of a corridor width. Infinite width contributes
zero. On finite positive widths this is exactly `(upper - lower) ^ (-α)`,
the integrand defining `Hα` in §1 of A. A. Mogul'skii, “Small deviations in
the sample function space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755–765; English translation, “Small Deviations in a Space of
Trajectories,” *Theory of Probability and Its Applications* 19(4) (1975),
726–736, DOI 10.1137/1119081. The definition is total outside
admissible corridors as well. -/
noncomputable def widthCost (α : ℝ) (upper lower : EReal) : ℝ≥0∞ :=
  if upper = ⊤ ∨ lower = ⊥ then 0
  else if 0 < upper.toReal - lower.toReal then
    ENNReal.ofReal ((upper.toReal - lower.toReal) ^ (-α))
  else 0

@[simp]
theorem widthCost_coe_sub (α upper lower : ℝ) (hwidth : 0 < upper - lower) :
    widthCost α (upper : EReal) (lower : EReal) =
      ENNReal.ofReal ((upper - lower) ^ (-α)) := by
  simp [widthCost, hwidth]

@[simp]
theorem widthCost_top (α : ℝ) (lower : EReal) :
    widthCost α ⊤ lower = 0 := by
  simp [widthCost]

@[simp]
theorem widthCost_bot (α : ℝ) (upper : EReal) :
    widthCost α upper ⊥ = 0 := by
  simp [widthCost]

theorem widthCost_lt_top (α : ℝ) (upper lower : EReal) :
    widthCost α upper lower < ⊤ := by
  unfold widthCost
  split_ifs <;> simp [ENNReal.ofReal_lt_top]

/-- The `Hα` cost of an `M₂` corridor, integrated over the unit time interval.
The codomain is `ℝ≥0∞` so the integral is defined before finiteness is proved. -/
noncomputable def ContinuousAdmissibleStepCorridor.energy (α : ℝ) (c : ContinuousAdmissibleStepCorridor) : ℝ≥0∞ :=
  ∫⁻ t : unitInterval,
    widthCost α (StepBoundary.eval c.upper t) (StepBoundary.eval c.lower t) ∂volume

/-- On each open cell of the common boundary partition, the corridor cost is
constant. The cell starts at a partition point and ends at its next common
knot; the right-continuous convention assigns a jump to the cell on its
right. -/
theorem ContinuousAdmissibleStepCorridor.widthCost_eq_on_commonCell (α : ℝ) (c : ContinuousAdmissibleStepCorridor)
    (t s : unitInterval) (htop : t ≠ ⊤) (hts : t < s)
    (hs : s < StepBoundary.nextCommonKnot c.upper c.lower t htop) :
    widthCost α (c.upper.eval s) (c.lower.eval s) =
      widthCost α (c.upper.rightTrace t) (c.lower.rightTrace t) := by
  rw [StepBoundary.upper_eval_eq_rightTrace_on_nextCell
      c.upper c.lower t s htop hts hs,
    StepBoundary.lower_eval_eq_rightTrace_on_nextCell
      c.upper c.lower t s htop hts hs]

/-- The energy contributed by one open cell is its time length times the
constant corridor cost on that cell. -/
theorem ContinuousAdmissibleStepCorridor.lintegral_widthCost_on_commonCell (α : ℝ) (c : ContinuousAdmissibleStepCorridor)
    (t : unitInterval) (htop : t ≠ ⊤) :
    (∫⁻ s in Set.Ioo t
        (StepBoundary.nextCommonKnot c.upper c.lower t htop),
        widthCost α (c.upper.eval s) (c.lower.eval s) ∂volume) =
      widthCost α (c.upper.rightTrace t) (c.lower.rightTrace t) *
        volume (Set.Ioo t
          (StepBoundary.nextCommonKnot c.upper c.lower t htop)) := by
  calc
    _ = ∫⁻ s in Set.Ioo t
          (StepBoundary.nextCommonKnot c.upper c.lower t htop),
          widthCost α (c.upper.rightTrace t) (c.lower.rightTrace t) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact c.widthCost_eq_on_commonCell α t s htop hs.1 hs.2
    _ = _ := by simp [lintegral_const]

/-- The time measure of a common partition cell is its interval length. -/
theorem ContinuousAdmissibleStepCorridor.volume_commonCell (c : ContinuousAdmissibleStepCorridor) (t : unitInterval)
    (htop : t ≠ ⊤) :
    volume (StepBoundary.commonCell c.upper c.lower t) =
      ENNReal.ofReal
        ((StepBoundary.nextCommonKnot c.upper c.lower t htop : ℝ) - t) := by
  simp [StepBoundary.commonCell, htop, unitInterval.volume_Ioo]

/-- The corridor energy is the finite sum of the costs on its common
partition cells, weighted by their time lengths. The omitted partition points
and time endpoints form a finite, hence volume-null, set. This is the
deterministic identity used to match the segment rates with `Hα`. -/
theorem ContinuousAdmissibleStepCorridor.energy_eq_commonCellSum (α : ℝ) (c : ContinuousAdmissibleStepCorridor) :
    c.energy α =
      ∑ t ∈ (StepBoundary.commonKnots c.upper c.lower).erase ⊤,
        widthCost α (c.upper.rightTrace t) (c.lower.rightTrace t) *
          volume (StepBoundary.commonCell c.upper c.lower t) := by
  classical
  let knots := StepBoundary.commonKnots c.upper c.lower
  let cells := StepBoundary.commonCellUnion c.upper c.lower
  have hmiss : cellsᶜ ⊆
      insert (⊤ : unitInterval) (insert ⊥ (knots : Set unitInterval)) := by
    intro t ht
    by_cases hbot : t = ⊥
    · simp [hbot]
    by_cases htop : t = ⊤
    · simp [htop]
    by_cases hknots : t ∈ knots
    · simp [hbot, htop, hknots]
    have htInterior : t ∈ Set.Ioo (⊥ : unitInterval) ⊤ :=
      ⟨bot_lt_iff_ne_bot.mpr hbot, lt_top_iff_ne_top.mpr htop⟩
    have htCells : t ∈ cells := by
      change t ∈ StepBoundary.commonCellUnion c.upper c.lower
      rw [StepBoundary.iUnion_commonCells_eq]
      exact ⟨htInterior, hknots⟩
    exact (ht htCells).elim
  have hfinite : cellsᶜ.Finite := by
    apply Set.Finite.subset
      ((knots.finite_toSet.insert (⊥ : unitInterval)).insert ⊤)
    exact hmiss
  have hae : ∀ᵐ t : unitInterval ∂volume, t ∈ cells := by
    filter_upwards [hfinite.countable.ae_notMem volume] with t ht
    simpa using ht
  have hrestrict : volume.restrict cells = volume :=
    Measure.restrict_eq_self_of_ae_mem hae
  calc
    c.energy α = ∫⁻ t in cells,
        widthCost α (c.upper.eval t) (c.lower.eval t) ∂volume := by
      change (∫⁻ t : unitInterval,
          widthCost α (c.upper.eval t) (c.lower.eval t) ∂volume) =
        ∫⁻ t : unitInterval,
          widthCost α (c.upper.eval t) (c.lower.eval t) ∂(volume.restrict cells)
      rw [hrestrict]
    _ = ∑ t ∈ knots.erase ⊤,
        ∫⁻ s in StepBoundary.commonCell c.upper c.lower t,
          widthCost α (c.upper.eval s) (c.lower.eval s) ∂volume := by
      change (∫⁻ s in
          ⋃ t ∈ (knots.erase ⊤ : Finset unitInterval),
            StepBoundary.commonCell c.upper c.lower t,
          widthCost α (c.upper.eval s) (c.lower.eval s) ∂volume) = _
      exact lintegral_biUnion_finset
        (StepBoundary.pairwiseDisjoint_commonCells c.upper c.lower)
        (by
          intro t ht
          have htop : t ≠ ⊤ := (Finset.mem_erase.mp ht).1
          simp [StepBoundary.commonCell, htop, measurableSet_Ioo])
        _
    _ = ∑ t ∈ knots.erase ⊤,
        widthCost α (c.upper.rightTrace t) (c.lower.rightTrace t) *
          volume (StepBoundary.commonCell c.upper c.lower t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htop : t ≠ ⊤ := (Finset.mem_erase.mp ht).1
      simpa [StepBoundary.commonCell, htop] using
        c.lintegral_widthCost_on_commonCell α t htop

/-- The corridor energy is also the finite sum over the enumerated common
partition cells. The final knot is omitted because its singleton has zero
Lebesgue measure. This indexed form is the interface to cellwise probability
estimates. -/
theorem ContinuousAdmissibleStepCorridor.energy_eq_commonPartitionCellFinSum (α : ℝ) (c : ContinuousAdmissibleStepCorridor) :
    c.energy α =
      ∑ i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1),
        widthCost α
            (c.upper.rightTrace
              (StepBoundary.commonPartitionGrid c.upper c.lower i.val))
            (c.lower.rightTrace
              (StepBoundary.commonPartitionGrid c.upper c.lower i.val)) *
          volume (StepBoundary.commonCell c.upper c.lower
            (StepBoundary.commonPartitionGrid c.upper c.lower i.val)) := by
  classical
  let knots := StepBoundary.commonKnots c.upper c.lower
  let grid := StepBoundary.commonPartitionGrid c.upper c.lower
  let cellCost (t : unitInterval) :=
    widthCost α (c.upper.rightTrace t) (c.lower.rightTrace t) *
      volume (StepBoundary.commonCell c.upper c.lower t)
  have hsum :
      (∑ i : Fin (knots.card - 1), cellCost (grid i.val)) =
        ∑ t ∈ knots.erase ⊤, cellCost t := by
    apply Finset.sum_bij (s := Finset.univ) (t := knots.erase ⊤)
      (fun i _ => grid i.val)
    · intro i hi
      have hmem : grid i.val ∈ knots := by
        change StepBoundary.commonPartitionGrid c.upper c.lower i.val ∈
          StepBoundary.commonKnots c.upper c.lower
        rw [StepBoundary.commonPartitionGrid_eq_orderEmb c.upper c.lower
          i.val i.isLt]
        exact Finset.orderEmbOfFin_mem knots rfl ⟨i.val, by
          have hcard := Nat.sub_add_cancel
            (Finset.card_pos.mpr (StepBoundary.commonKnots_nonempty c.upper c.lower))
          omega⟩
      have hlt : grid i.val < ⊤ := by
        change StepBoundary.commonPartitionGrid c.upper c.lower i.val < ⊤
        have hsucc := StepBoundary.commonPartitionGrid_strictSucc
          c.upper c.lower i.val i.isLt
        have hsuccLe : i.val + 1 ≤ knots.card - 1 := by omega
        have hmono := StepBoundary.monotone_commonPartitionGrid c.upper c.lower hsuccLe
        rw [StepBoundary.commonPartitionGrid_last] at hmono
        exact hsucc.trans_le hmono
      exact Finset.mem_erase.mpr ⟨ne_of_lt hlt, hmem⟩
    · intro i hi j hj hij
      change StepBoundary.commonPartitionGrid c.upper c.lower i.val =
        StepBoundary.commonPartitionGrid c.upper c.lower j.val at hij
      by_contra hne
      have hval : i.val ≠ j.val := by
        intro h
        apply hne
        exact Fin.ext h
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have hgridlt : grid i.val < grid j.val := by
          change StepBoundary.commonPartitionGrid c.upper c.lower i.val <
            StepBoundary.commonPartitionGrid c.upper c.lower j.val
          rw [StepBoundary.commonPartitionGrid_eq_orderEmb c.upper c.lower
            i.val i.isLt,
            StepBoundary.commonPartitionGrid_eq_orderEmb c.upper c.lower
              j.val j.isLt]
          exact (knots.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hlt)
        exact (ne_of_lt hgridlt) hij
      · have hgridlt : grid j.val < grid i.val := by
          change StepBoundary.commonPartitionGrid c.upper c.lower j.val <
            StepBoundary.commonPartitionGrid c.upper c.lower i.val
          rw [StepBoundary.commonPartitionGrid_eq_orderEmb c.upper c.lower
            j.val j.isLt,
            StepBoundary.commonPartitionGrid_eq_orderEmb c.upper c.lower
              i.val i.isLt]
          exact (knots.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hgt)
        exact (ne_of_gt hgridlt) hij
    · intro t ht
      have ht' := Finset.mem_erase.mp ht
      obtain ⟨j, hj⟩ := StepBoundary.exists_fin_commonPartitionGrid_eq
        c.upper c.lower ht'.2
      have hjlt : j.val < knots.card - 1 := by
        by_contra hnot
        have hjcard : j.val < knots.card := by
          change j.val < (StepBoundary.commonKnots c.upper c.lower).card
          exact j.isLt
        have hlast : j.val = knots.card - 1 := by omega
        have hgridTop :
            StepBoundary.commonPartitionGrid c.upper c.lower j.val = ⊤ := by
          rw [hlast]
          exact StepBoundary.commonPartitionGrid_last
            c.upper c.lower
        rw [hj] at hgridTop
        exact ht'.1 hgridTop
      let i : Fin (knots.card - 1) := ⟨j.val, hjlt⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simpa [i] using hj
    · intro i hi
      rfl
  rw [c.energy_eq_commonCellSum α]
  simpa [knots, grid, cellCost] using hsum.symm

/-- The volume of a cell in the enumerated common partition is its ordinary
real duration, viewed as an `ENNReal`. -/
theorem ContinuousAdmissibleStepCorridor.volume_commonPartitionCell (c : ContinuousAdmissibleStepCorridor)
    (i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1)) :
    volume (StepBoundary.commonCell c.upper c.lower
      (StepBoundary.commonPartitionGrid c.upper c.lower i.val)) =
      ENNReal.ofReal
        ((StepBoundary.commonPartitionGrid c.upper c.lower (i.val + 1) : ℝ) -
          (StepBoundary.commonPartitionGrid c.upper c.lower i.val : ℝ)) := by
  let t := StepBoundary.commonPartitionGrid c.upper c.lower i.val
  have htop : StepBoundary.commonPartitionGrid c.upper c.lower i.val ≠ ⊤ := by
    intro h
    have hstrict := StepBoundary.commonPartitionGrid_strictSucc
      c.upper c.lower i.val i.isLt
    rw [h] at hstrict
    exact (not_lt_of_ge le_top) hstrict
  rw [c.volume_commonCell t (by simpa [t] using htop)]
  rw [StepBoundary.nextCommonKnot_eq_commonPartitionGrid_succ c.upper c.lower i]

/-- The real-valued `Hα` energy is the finite sum of cell costs multiplied by
their durations. The `toReal` on each cost retains the zero contribution of
an infinite-width cell. -/
theorem ContinuousAdmissibleStepCorridor.energy_toReal_eq_commonPartitionCellFinSum
    (α : ℝ) (c : ContinuousAdmissibleStepCorridor) :
    (c.energy α).toReal =
      ∑ i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1),
        (widthCost α
            (c.upper.rightTrace
            (StepBoundary.commonPartitionGrid c.upper c.lower i.val))
            (c.lower.rightTrace
              (StepBoundary.commonPartitionGrid c.upper c.lower i.val))).toReal *
          ((StepBoundary.commonPartitionGrid c.upper c.lower (i.val + 1) : ℝ) -
            (StepBoundary.commonPartitionGrid c.upper c.lower i.val : ℝ)) := by
  classical
  rw [c.energy_eq_commonPartitionCellFinSum α]
  have hterm_finite (i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1)) :
      widthCost α
          (c.upper.rightTrace
            (StepBoundary.commonPartitionGrid c.upper c.lower i.val))
          (c.lower.rightTrace
            (StepBoundary.commonPartitionGrid c.upper c.lower i.val)) *
        volume (StepBoundary.commonCell c.upper c.lower
          (StepBoundary.commonPartitionGrid c.upper c.lower i.val)) ≠ ⊤ := by
    apply ne_of_lt
    apply ENNReal.mul_lt_top
    · exact widthCost_lt_top α _ _
    · rw [c.volume_commonPartitionCell i]
      exact ENNReal.ofReal_lt_top
  rw [ENNReal.toReal_sum (by intro i hi; exact hterm_finite i)]
  apply Finset.sum_congr rfl
  intro i hi
  have hlength : 0 ≤
      (StepBoundary.commonPartitionGrid c.upper c.lower (i.val + 1) : ℝ) -
        (StepBoundary.commonPartitionGrid c.upper c.lower i.val : ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast le_of_lt (StepBoundary.commonPartitionGrid_strictSucc
      c.upper c.lower i.val i.isLt)
  rw [ENNReal.toReal_mul, c.volume_commonPartitionCell i,
    ENNReal.toReal_ofReal hlength]

/-- The pair of upper and lower level indices active at a time. -/
noncomputable def ContinuousAdmissibleStepCorridor.levelPairIndex (c : ContinuousAdmissibleStepCorridor) (t : unitInterval) :=
  (c.upper.levelIndex t, c.lower.levelIndex t)

theorem ContinuousAdmissibleStepCorridor.levelPairIndex_measurable (c : ContinuousAdmissibleStepCorridor) :
    Measurable c.levelPairIndex :=
  c.upper.levelIndex_measurable.prodMk c.lower.levelIndex_measurable

/-- The level-pair map as a simple function. Its nonempty fibers are the
finite measurable cells on which the corridor width, and hence its energy
density, is constant. -/
noncomputable def ContinuousAdmissibleStepCorridor.levelPairIndexSimple (c : ContinuousAdmissibleStepCorridor) :
    SimpleFunc unitInterval (Fin (c.upper.knots.card + 1) ×
      Fin (c.lower.knots.card + 1)) := by
  classical
  refine SimpleFunc.mk c.levelPairIndex (fun p => ?_) ?_
  · exact c.levelPairIndex_measurable (measurableSet_singleton p)
  · apply Set.Finite.subset (Set.finite_univ :
      (Set.univ : Set (Fin (c.upper.knots.card + 1) ×
        Fin (c.lower.knots.card + 1))).Finite)
    rintro p ⟨t, rfl⟩
    exact Set.mem_univ _

/-- The energy is the finite sum over the measurable cells on which the
upper and lower step levels are fixed. Each coefficient is the Lebesgue
measure (time length) of its level-pair cell. This is an exact finite
partition form of the integral and does not require expanding the partition
into an ordered list of breakpoints. -/
theorem ContinuousAdmissibleStepCorridor.energy_eq_finiteLevelCellSum (α : ℝ) (c : ContinuousAdmissibleStepCorridor) :
    ContinuousAdmissibleStepCorridor.energy α c =
      ∑ p ∈ c.levelPairIndexSimple.range,
        widthCost α (c.upper.levels p.1) (c.lower.levels p.2) *
          volume (c.levelPairIndex ⁻¹' {p}) := by
  classical
  let cost : Fin (c.upper.knots.card + 1) × Fin (c.lower.knots.card + 1) → ℝ≥0∞ :=
    fun p => widthCost α (c.upper.levels p.1) (c.lower.levels p.2)
  change (∫⁻ t : unitInterval,
      widthCost α (c.upper.eval t) (c.lower.eval t) ∂volume) = _
  change (∫⁻ t : unitInterval, cost (c.levelPairIndex t) ∂volume) = _
  calc
    _ = ∫⁻ t : unitInterval,
        (SimpleFunc.map cost c.levelPairIndexSimple) t ∂volume := by
      apply lintegral_congr
      intro t
      rw [SimpleFunc.coe_map]
      rfl
    _ = (SimpleFunc.map cost c.levelPairIndexSimple).lintegral volume :=
      SimpleFunc.lintegral_eq_lintegral _ _
    _ = _ := by rw [SimpleFunc.map_lintegral]; rfl

/-- On a constant-width corridor the energy is the width cost itself, since
the unit time interval has volume one. This is the one-cell case of the finite
partition formula. -/
theorem ContinuousAdmissibleStepCorridor.energy_eq_widthCost_of_constant_values
    (α : ℝ) (c : ContinuousAdmissibleStepCorridor) (upper lower : EReal)
    (hu : ∀ t, c.upper.eval t = upper)
    (hl : ∀ t, c.lower.eval t = lower) :
    ContinuousAdmissibleStepCorridor.energy α c = widthCost α upper lower := by
  unfold ContinuousAdmissibleStepCorridor.energy
  simp_rw [hu, hl]
  simp

/-- Changing the endpoint values of either step boundary does not change the
energy, provided the boundaries agree at all times before the endpoint. -/
theorem ContinuousAdmissibleStepCorridor.energy_eq_of_boundaries_eq_off_top
    {α : ℝ} {c d : ContinuousAdmissibleStepCorridor}
    (hu : ∀ t, t ≠ ⊤ → c.upper.eval t = d.upper.eval t)
    (hl : ∀ t, t ≠ ⊤ → c.lower.eval t = d.lower.eval t) :
    ContinuousAdmissibleStepCorridor.energy α c = ContinuousAdmissibleStepCorridor.energy α d := by
  change (∫⁻ t : unitInterval,
      widthCost α (c.upper.eval t) (c.lower.eval t) ∂volume) =
    ∫⁻ t : unitInterval,
      widthCost α (d.upper.eval t) (d.lower.eval t) ∂volume
  apply lintegral_congr_off_top
  intro t ht
  rw [hu t ht, hl t ht]

/-- A finite-step corridor has finite `Hα` energy. Its density takes only
finitely many finite values, one for each pair of step levels. -/
theorem ContinuousAdmissibleStepCorridor.energy_lt_top (α : ℝ) (c : ContinuousAdmissibleStepCorridor) :
    ContinuousAdmissibleStepCorridor.energy α c < ⊤ := by
  let levelCosts : Finset ℝ≥0∞ :=
    (Finset.univ.product Finset.univ).image fun p =>
      widthCost α (c.upper.levels p.1) (c.lower.levels p.2)
  have hlevelCosts_lt_top : levelCosts.sup id < ⊤ := by
    rw [Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ⊤)]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact widthCost_lt_top α _ _
  have hbound (t : unitInterval) :
      widthCost α (c.upper.eval t) (c.lower.eval t) ≤ levelCosts.sup id := by
    change id (widthCost α (c.upper.eval t) (c.lower.eval t)) ≤ levelCosts.sup id
    apply Finset.le_sup
    dsimp [levelCosts]
    apply Finset.mem_image.mpr
    refine ⟨(c.upper.levelIndex t, c.lower.levelIndex t), ?_, ?_⟩
    · simp
    · rfl
  calc
    ContinuousAdmissibleStepCorridor.energy α c ≤ ∫⁻ _ : unitInterval, levelCosts.sup id ∂volume :=
      lintegral_mono hbound
    _ = levelCosts.sup id := by simp
    _ < ⊤ := hlevelCosts_lt_top

/-- A finite union of admissible corridors, with the source's strictly
positive minimum-energy condition from class `M₃`. -/
noncomputable def finiteMinimumEnergy (α : ℝ) (count : ℕ) (hcount : 0 < count)
    (pieces : Fin count → ContinuousAdmissibleStepCorridor) : ℝ≥0∞ :=
  Finset.univ.inf' (show (Finset.univ : Finset (Fin count)).Nonempty from
    ⟨⟨0, hcount⟩, by simp⟩) fun i => ContinuousAdmissibleStepCorridor.energy α (pieces i)

theorem finiteMinimumEnergy_lt_top (α : ℝ) (count : ℕ) (hcount : 0 < count)
    (pieces : Fin count → ContinuousAdmissibleStepCorridor) :
    finiteMinimumEnergy α count hcount pieces < ⊤ := by
  let i : Fin count := ⟨0, hcount⟩
  have hi : i ∈ (Finset.univ : Finset (Fin count)) := by simp
  have hmin : finiteMinimumEnergy α count hcount pieces ≤
      ContinuousAdmissibleStepCorridor.energy α (pieces i) := by
    unfold finiteMinimumEnergy
    exact Finset.inf'_le _ hi
  exact hmin.trans_lt (ContinuousAdmissibleStepCorridor.energy_lt_top α (pieces i))

structure FiniteCorridorUnion (α : ℝ) where
  count : ℕ
  count_pos : 0 < count
  pieces : Fin count → ContinuousAdmissibleStepCorridor
  minimum_energy_pos : 0 < finiteMinimumEnergy α count count_pos pieces

/-- The union represented by an `M₃` datum. -/
def FiniteCorridorUnion.toSet {α : ℝ} (G : FiniteCorridorUnion α) : Set (CadlagPath unitInterval ℝ) :=
  ⋃ i : Fin G.count, ContinuousAdmissibleStepCorridor.toSet (G.pieces i)

/-- The `Hα` functional on `M₃`: the minimum of the component corridor
energies. -/
noncomputable def FiniteCorridorUnion.energy {α : ℝ} (G : FiniteCorridorUnion α) : ℝ≥0∞ :=
  finiteMinimumEnergy α G.count G.count_pos G.pieces

theorem FiniteCorridorUnion.energy_pos {α : ℝ} (G : FiniteCorridorUnion α) : 0 < G.energy :=
  G.minimum_energy_pos

theorem FiniteCorridorUnion.energy_lt_top {α : ℝ} (G : FiniteCorridorUnion α) : G.energy < ⊤ :=
  finiteMinimumEnergy_lt_top α G.count G.count_pos G.pieces

/-- The real-valued `Hα` functional on `M₃`, obtained from its finite
extended-real minimum. -/
noncomputable def FiniteCorridorUnion.realEnergy {α : ℝ} (G : FiniteCorridorUnion α) : ℝ := G.energy.toReal

theorem FiniteCorridorUnion.realEnergy_pos {α : ℝ} (G : FiniteCorridorUnion α) : 0 < G.realEnergy :=
  ENNReal.toReal_pos (ne_of_gt G.energy_pos) G.energy_lt_top.ne

/-- Membership in class `M₃` is represented by a finite union of `M₂`
corridors satisfying the positive-minimum condition. -/
def IsFiniteCorridorUnion (α : ℝ) (G : Set (CadlagPath unitInterval ℝ)) : Prop :=
  ∃ A : FiniteCorridorUnion α, G = FiniteCorridorUnion.toSet A

theorem isFiniteCorridorUnion_toSet (α : ℝ) (A : FiniteCorridorUnion α) : IsFiniteCorridorUnion α (FiniteCorridorUnion.toSet A) :=
  ⟨A, rfl⟩

end Skorokhod.PathClass.StepCorridor
