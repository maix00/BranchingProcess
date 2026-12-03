/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.Corridor
public import BranchProc.Probability.Process.IndepIncrements.Corridor.Blocks
public import BranchProc.Probability.Process.Corridor.Range
public import BranchProc.Probability.Process.Path.Skorokhod.RationalTime

namespace BranchProc

/-!
# Range and endpoint events under Lévy path laws

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.measure_range_le_pow_rangeBlocks`: at positive
  total time, the full range probability is bounded by its complete independent
  block range product, with no moment or boundary atom premise.

- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_oscillationInOpenTube`:
  the path-law mass of the width-`w` range event equals the original process's
  rational range probability through the same physical horizon.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_oscillationInOpenTube`:
  a positive factor `c` replaces the physical width by `w/c`.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn`:
  the unpinned open corridor/endpoint mass equals the original full segment
  return probability.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn`:
  a positive spatial factor divides all four physical endpoints by that factor.

The events are identified using the one canonical càdlàg path realization,
not a second process law. These are the probability representations used by
Mogul'skii (1974), Theorem 4, §5, through Lemma 3 (31)--(34),
DOI:10.1137/1119081. No stable law, increment moment or boundary-null input
is assumed.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.NNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

/-- The complete-path range event is exactly the rational-coordinate event
under the canonical horizon law. -/
theorem unitIntervalPathLaw_measure_oscillationInOpenTube
    (h : IsLevyProcess X P) (T : ℝ≥0) (width : ℝ) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ))
        (oscillationInOpenTube width) = P (rationalHorizonTubeEvent X T width) := by
  let process (t : unitInterval) (ω : Ω) := X (T * unitInterval.toNNReal t) ω
  have hlaw := Process.Path.Cadlag.hasLaw_pathMap process
    (fun t => h.aemeasurable_eval _)
  have heq : {ω | Process.Path.Cadlag.pathMap process ω ∈ oscillationInOpenTube width}
      =ᵐ[P] rationalHorizonTubeEvent X T width := by
    filter_upwards [h.ae_unitIntervalPath_eq T] with ω hω
    rw [← rationalOscillationInOpenTube_eq]
    change (∃ margin : ℚ, 0 < (margin : ℝ) ∧ ∀ s t : RationalCoordinate.UnitInterval,
      |Process.Path.Cadlag.pathMap process ω (RationalCoordinate.toUnitInterval s) -
        Process.Path.Cadlag.pathMap process ω (RationalCoordinate.toUnitInterval t)| ≤
          width - margin) ↔ _
    have hev (t : unitInterval) : Process.Path.Cadlag.pathMap process ω t =
        X (T * unitInterval.toNNReal t) ω := hω t
    simp_rw [hev]
    rfl
  exact (hlaw.measure_eq (measurableSet_oscillationInOpenTube width)).symm.trans
    (measure_congr heq)

/-- Positive scaling divides the physical range width. -/
theorem unitIntervalPathLaw_measure_scaled_oscillationInOpenTube
    (h : IsLevyProcess X P) (T : ℝ≥0) {factor : ℝ} (hf : 0 < factor) (width : ℝ) :
    (((h.unitIntervalPathLaw T).map (scalePath factor)) : Measure (CadlagPath unitInterval ℝ))
        (oscillationInOpenTube width) = P (rationalHorizonTubeEvent X T (width / factor)) := by
  have hm : Measurable (scalePath factor : CadlagPath unitInterval ℝ → _) :=
    (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm
    (measurableSet_oscillationInOpenTube _)]
  have heq : scalePath factor ⁻¹' oscillationInOpenTube width =
      oscillationInOpenTube (width / factor) := by
    ext f
    exact mem_oscillationInOpenTube_scalePath_iff hf f
  rw [heq, h.unitIntervalPathLaw_measure_oscillationInOpenTube]

/-- Adding an open terminal window commutes with the canonical path-law
representation. Initial position is zero only almost surely. -/
theorem unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn
    (h : IsLevyProcess X P) (T : ℝ≥0) (lower upper l u : ℝ) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenIntervalEndsIn lower upper l u) =
      P (fullSegmentCorridorReturnEvent X 0 T lower upper l u) := by
  let process (t : unitInterval) (ω : Ω) := X (T * unitInterval.toNNReal t) ω
  have hlaw := Process.Path.Cadlag.hasLaw_pathMap process
    (fun t => h.aemeasurable_eval _)
  have heq :
      {ω | Process.Path.Cadlag.pathMap process ω ∈ rangeInOpenIntervalEndsIn lower upper l u}
        =ᵐ[P] fullSegmentCorridorReturnEvent X 0 T lower upper l u := by
    filter_upwards [h.ae_unitIntervalPath_eq T, h.ae_start_eq_zero] with ω hω hzero
    have hev (t : unitInterval) : Process.Path.Cadlag.pathMap process ω t =
        X (T * unitInterval.toNNReal t) ω := hω t
    change ((∃ margin > 0, ∀ t, lower + margin ≤ Process.Path.Cadlag.pathMap process ω t ∧
      Process.Path.Cadlag.pathMap process ω t ≤ upper - margin) ∧
      Process.Path.Cadlag.pathMap process ω ⊤ ∈ Set.Ioo l u) ↔ _
    simp_rw [hev]
    simp [fullSegmentCorridorReturnEvent, segmentCorridorEndpointEvent,
      fullSegmentCorridorEvent, segmentIncrement, hzero, unitInterval.toNNReal]
  exact (hlaw.measure_eq (measurableSet_rangeInOpenIntervalEndsIn _ _ _ _)).symm.trans
    (measure_congr heq)

/-- Positive scaling divides the corridor and terminal-window endpoints. -/
theorem unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn
    (h : IsLevyProcess X P) (T : ℝ≥0) {factor : ℝ} (hf : 0 < factor)
    (lower upper l u : ℝ) :
    (((h.unitIntervalPathLaw T).map (scalePath factor)) : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenIntervalEndsIn lower upper l u) =
      P (fullSegmentCorridorReturnEvent X 0 T
        (lower / factor) (upper / factor) (l / factor) (u / factor)) := by
  have hm : Measurable (scalePath factor : CadlagPath unitInterval ℝ → _) :=
    (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm
    (measurableSet_rangeInOpenIntervalEndsIn _ _ _ _)]
  have heq : scalePath factor ⁻¹' rangeInOpenIntervalEndsIn lower upper l u =
      rangeInOpenIntervalEndsIn (lower / factor) (upper / factor) (l / factor) (u / factor) := by
    ext f
    exact mem_rangeInOpenIntervalEndsIn_scalePath_iff hf f
  rw [heq, h.unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn]


/-- Rational-coordinate range control extends to all times on a càdlàg path,
so the general independent-block upper bound applies to the range itself. -/
theorem measure_range_le_pow_rangeBlocks
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (total length : ℝ≥0) (htotal : 0 < total) (blocks : ℕ)
    (hfits : (blocks : ℝ≥0) * length ≤ total) (width : ℝ) :
    P (rationalHorizonTubeEvent X total width) ≤
      P (rationalHorizonTubeEvent X length width) ^ blocks := by
  apply BranchProc.ProbabilityTheory.HasIndepIncrements.measure_set_le_pow_rangeBlocks (h := h.indepIncrements) h.stationaryIncrements
    total length blocks hfits (rationalHorizonTubeEvent X total width) width
  filter_upwards [h.ae_unitIntervalPath_eq total] with ω hpath hω
  let f := Process.Path.Cadlag.pathMap
    (fun t ω => X (total * unitInterval.toNNReal t) ω) ω
  have hrat : f ∈ Skorokhod.rationalOscillationInOpenTube width := by
    change ∃ margin : ℚ, 0 < (margin : ℝ) ∧ ∀ s t : RationalCoordinate.UnitInterval,
      |f (RationalCoordinate.toUnitInterval s) - f (RationalCoordinate.toUnitInterval t)| ≤
        width - margin
    change ∃ margin : ℚ, 0 < (margin : ℝ) ∧ ∀ s t : RationalCoordinate.UnitInterval,
      |X (total * RationalCoordinate.toNNReal s) ω -
        X (total * RationalCoordinate.toNNReal t) ω| ≤ width - margin at hω
    obtain ⟨margin, hm, hb⟩ := hω
    refine ⟨margin, hm, fun s t => ?_⟩
    dsimp only [f]
    rw [hpath, hpath]
    change |X (total * RationalCoordinate.toNNReal s) ω -
      X (total * RationalCoordinate.toNNReal t) ω| ≤ width - margin
    exact hb s t
  rw [Skorokhod.rationalOscillationInOpenTube_eq] at hrat
  obtain ⟨margin, hm, hb⟩ := hrat
  refine ⟨margin, hm, fun s hs t ht => ?_⟩
  obtain ⟨u, hu⟩ := unitInterval.exists_mul_eq total s htotal hs
  obtain ⟨v, hv⟩ := unitInterval.exists_mul_eq total t htotal ht
  simpa only [f, hpath, hu, hv, Real.dist_eq] using hb u v

end ProbabilityTheory.IsLevyProcess

end
