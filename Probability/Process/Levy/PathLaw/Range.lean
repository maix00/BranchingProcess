/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.PathLaw.Corridor
public import Probability.Process.Path.Skorokhod.RationalTime

/-!
# Range and endpoint events under Lévy path laws

## Public declarations

- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_oscillationInOpenTube`:
  the path-law mass of the width-`w` range event equals the original process's
  rational range probability through the same physical horizon.
- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_oscillationInOpenTube`:
  a positive factor `c` replaces the physical width by `w/c`.
- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn`:
  the unpinned open corridor/endpoint mass equals the original full segment
  return probability.
- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn`:
  a positive spatial factor divides all four physical endpoints by that factor.

The events are identified using the one canonical càdlàg path realization,
not a second process law. These are the probability representations used by
Mogul'skii (1974), Theorem 4, §5, through Lemma 3 (31)--(34),
DOI:10.1137/1119081. No stable law, increment moment or boundary-null input
is assumed.
-/

@[expose] public section

open Filter MeasureTheory Skorokhod
open scoped NNReal Topology

namespace ProbabilityTheory.IsLevyProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

private lemma ae_horizon_pathMap (h : IsLevyProcess X P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : unitInterval,
      Process.Path.Cadlag.pathMap (fun t ω => X (T * unitInterval.toNNReal t) ω) ω t =
        X (T * unitInterval.toNNReal t) ω := by
  filter_upwards [h.ae_cadlag] with ω hω
  have hc : IsCadlag (fun t : unitInterval => X (T * unitInterval.toNNReal t) ω) :=
    hω.comp_monotone_continuous
      (fun _ _ hst => mul_le_mul_of_nonneg_left hst T.property)
      (continuous_const.mul unitInterval.toNNReal_continuous)
  rw [Process.Path.Cadlag.pathMap_eq_of_cadlag _ ω hc]
  exact fun _ => rfl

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
    filter_upwards [h.ae_horizon_pathMap T] with ω hω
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
    filter_upwards [h.ae_horizon_pathMap T, h.ae_start_eq_zero] with ω hω hzero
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

end ProbabilityTheory.IsLevyProcess

end
