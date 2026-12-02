/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Path.Skorokhod.Corridor.SegmentStationarity
public import Probability.Process.Path.Skorokhod.RationalTime
import Probability.Process.IndepIncrements.FiniteObservations.DisjointPaths
import Mathlib.Tactic.Linarith

/-!
# Complete-horizon corridor bounds from independent increment blocks

## Public declarations

- `ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_rangeBlocks`:
  if `N ℓ ≤ T`, then `P(corridor [lower,upper] through T)` is at most
  `P(range diameter < upper-lower through ℓ)^N`. The unused terminal
  interval is discarded only for this upper bound.
- `ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_floor_div`
  takes `N=⌊T/ℓ⌋`, for every `T≥0` and `ℓ>0`.

Only stationary independent increments are assumed. No zero start, path
regularity, moment, stable law or measurable initial position is needed.
This is the finite-block upper step in A. A. Mogul'skii, “Small deviations
in the sample function space”, Lemma 3 (31), pp. 761--762, reused in
Theorem 4, §5; *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974),
755--765; English translation, *Theory of Probability and Its Applications*
19(4) (1975), 726--736, DOI:10.1137/1119081.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- Fit any finite number of complete blocks before the terminal time.
Independent stationary increments factor their range events. The remaining
terminal interval is unused, so the bound also covers nonintegral `T/ℓ`. -/
theorem HasIndepIncrements.measure_fullCorridor_le_pow_rangeBlocks
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (total length : ℝ≥0) (blocks : ℕ) (hfits : (blocks : ℝ≥0) * length ≤ total)
    (lower upper : ℝ) :
    P (fullSegmentCorridorEvent X 0 total lower upper) ≤
      P (rationalHorizonTubeEvent X length (upper - lower)) ^ blocks := by
  let Xc (t : ℝ≥0) (ω : Ω) := X t ω - X 0 ω
  have hXc : HasIndepIncrements Xc P := by
    intro n grid hgrid
    simpa only [Xc, sub_sub_sub_cancel_right] using h n grid hgrid
  have hmeas (t : ℝ≥0) : AEMeasurable (Xc t) P := by
    simpa only [Xc, zero_add] using (hstationary 0 t).aemeasurable_fst
  let grid (j : ℕ) : ℝ≥0 := (j : ℝ≥0) * length
  let clock (j : ℕ) (q : RationalCoordinate.UnitInterval) : ℝ≥0 :=
    grid j + length * RationalCoordinate.toNNReal q
  have hgrid : Monotone grid := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) length.property
  have hleft (j : ℕ) (_hj : j < blocks) (q : RationalCoordinate.UnitInterval) :
      grid j ≤ clock j q := le_add_of_nonneg_right (by positivity)
  have hright (j : ℕ) (_hj : j < blocks) (q : RationalCoordinate.UnitInterval) :
      clock j q ≤ grid (j + 1) := by
    have hq := mul_le_mul_of_nonneg_left (RationalCoordinate.toNNReal_le_one q)
      length.property
    simpa [clock, grid, Nat.cast_add, add_mul] using add_le_add_left hq (grid j)
  let path (j : Fin blocks) (ω : Ω) (q : RationalCoordinate.UnitInterval) :=
    X (clock j q) ω - X (grid j) ω
  have hindep : iIndepFun path P := by
    simpa only [path, Xc, sub_sub_sub_cancel_right] using
      hXc.iIndepFun_finiteAdjacentPaths hmeas blocks grid hgrid ⊥ clock hleft hright
        (fun j _ => by simp [clock, RationalCoordinate.toNNReal_bot])
  let V := Skorokhod.rationalCoordinateOscillationTube (upper - lower)
  have hV : MeasurableSet V := Skorokhod.measurableSet_rationalCoordinateOscillationTube _
  have hsubset : fullSegmentCorridorEvent X 0 total lower upper ⊆
      ⋂ j : Fin blocks, path j ⁻¹' V := by
    intro ω hω
    obtain ⟨margin, hm, hbounds⟩ :=
      (mem_fullSegmentCorridorEvent_iff_forall_le X 0 total lower upper ω).1 hω
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro j
    change path j ω ∈ Skorokhod.rationalCoordinateOscillationTube (upper - lower)
    rw [Skorokhod.rationalCoordinateOscillationTube_eq_real]
    refine ⟨margin, hm, fun q r => ?_⟩
    have htime (q : RationalCoordinate.UnitInterval) : clock j q ≤ total :=
      (hright j j.isLt q).trans ((hgrid (Nat.succ_le_of_lt j.isLt)).trans hfits)
    have hq := hbounds (clock j q) (htime q)
    have hr := hbounds (clock j r) (htime r)
    change |(X (clock j q) ω - X (grid j) ω) -
      (X (clock j r) ω - X (grid j) ω)| ≤ upper - lower - margin
    simp only [zero_add] at hq hr
    exact abs_le.2 ⟨by linarith [hq.1, hr.2], by linarith [hq.2, hr.1]⟩
  have hsame (j : Fin blocks) : P (path j ⁻¹' V) =
      P (rationalHorizonTubeEvent X length (upper - lower)) := by
    have hlaw := h.rationalSegment_identDistrib hstationary (grid j) length
    have heq := hlaw.measure_mem_eq hV
    have hbase :
        ((fun ω q => X (length * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹' V) =
          rationalHorizonTubeEvent X length (upper - lower) := by
      ext ω
      exact Skorokhod.mem_rationalCoordinateOscillationTube_sub_const_iff
        (upper - lower) (X 0 ω) (fun q => X (length * RationalCoordinate.toNNReal q) ω)
    rw [hbase] at heq
    exact heq.symm
  calc
    _ ≤ P (⋂ j : Fin blocks, path j ⁻¹' V) := measure_mono hsubset
    _ = ∏ j : Fin blocks, P (path j ⁻¹' V) := by
      simpa using (hindep.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun _ => V) (by intro j hj; exact hV))
    _ = _ := by simp only [hsame, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Discard only the terminal incomplete block: the number of complete
blocks is `⌊T/ℓ⌋`, including the case `T<ℓ`. -/
theorem HasIndepIncrements.measure_fullCorridor_le_pow_floor_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (total length : ℝ≥0) (hlength : 0 < length) (lower upper : ℝ) :
    P (fullSegmentCorridorEvent X 0 total lower upper) ≤
      P (rationalHorizonTubeEvent X length (upper - lower)) ^
        ⌊(total : ℝ) / (length : ℝ)⌋₊ := by
  apply h.measure_fullCorridor_le_pow_rangeBlocks hstationary
  apply NNReal.coe_le_coe.2
  change (⌊(total : ℝ) / (length : ℝ)⌋₊ : ℝ) * (length : ℝ) ≤ (total : ℝ)
  exact (le_div_iff₀ (by exact hlength : (0 : ℝ) < length)).1
    (Nat.floor_le (div_nonneg total.property length.property))

end ProbabilityTheory

end
