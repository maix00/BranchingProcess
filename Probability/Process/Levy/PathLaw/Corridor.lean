/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.PathLaw.UnitInterval
public import Probability.ConvergenceInDistribution.CadlagPath.Corridor
public import Probability.Process.Path.Skorokhod.Corridor.Segment
public import Topology.Cadlag.Skorokhod.SmallDeviation.PathSets
public import Topology.Cadlag.Skorokhod.Corridor.Endpoint

/-!
# Corridor probabilities under Lévy path laws

## Public declarations

- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_corridorStartingAtZero`:
  if $X_0=0$ almost surely, the path-law probability that
  $t\mapsto X_{Tt}$ starts at zero and stays uniformly inside $(l,u)$ equals
  the process probability that $X_{Tt}-X_0$ stays uniformly inside $(l,u)$:
  \[
    \operatorname{Law}(t\mapsto X_{Tt})
      (\operatorname{corridorStartingAtZero}(l,u))
      =\mathbb P\{\exists\eta>0,\ \forall t\in[0,1],\ l+\eta
        \le X_{Tt}-X_0\le u-\eta\}.
  \]

This identity uses the canonical rational-coordinate realization of an
almost-surely càdlàg process and the complete-segment corridor event. It
requires no stable-law assumptions.
- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_corridorReturnEvent`:
  when $X_0=0$ almost surely, the path-law mass of the zero-start corridor
  with terminal value in $(c,d)$ satisfies
  \[
    \mathcal L((X_{Tt})_{t\in[0,1]})
      \bigl(\{f:f(0)=0,\ \exists\eta>0,\ \forall t\in[0,1],\
        l+\eta\le f(t)\le u-\eta,\ f(1)\in(c,d)\}\bigr)
    =\mathbb P\bigl\{\exists\eta>0,\ \forall t\in[0,1],\
        l+\eta\le X_{Tt}-X_0\le u-\eta,\ X_T-X_0\in(c,d)\bigr\}.
  \]
- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenInterval`:
  the same complete-segment identity without the redundant zero-start constraint.
- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval`:
  mapping paths by a positive factor divides both physical corridor endpoints
  by that factor.
- `ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_of_tendsto_pathLaw`:
  if the full path laws converge weakly and `cᵢ → c > 0`, the process corridor
  probabilities with boundaries `(l/cᵢ,u/cᵢ)` have liminf at least the limiting
  open-corridor mass and limsup at most the limiting closed-corridor mass.
- `ProbabilityTheory.IsLevyProcess.tendsto_measure_corridor_of_tendsto_pathLaw`:
  if the limiting closed-minus-open corridor has zero mass, those probabilities
  converge to the limiting open-corridor mass. Weak path-law convergence and
  this boundary condition remain explicit inputs.

The transfer uses no stable or moment assumptions. It isolates the probability
step in A. A. Mogul'skii, *Small deviations in the sample function space*,
Theorem 4, §5 (1974), reusing Lemma 4, equations (38)--(41), p. 762,
DOI:10.1137/1119081; it does not prove functional convergence from scalar attraction.

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ProbabilityTheory.IsLevyProcess

variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℝ≥0 → Ω → ℝ}

/-- The unit-interval path-law probability of a centered open corridor is the
probability of the corresponding complete-segment corridor for the original
process. -/
theorem unitIntervalPathLaw_measure_corridorStartingAtZero
    (h : IsLevyProcess X P) (horizon : ℝ≥0) (lower upper : ℝ) :
    (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.corridorStartingAtZero lower upper) =
      P (fullSegmentCorridorEvent X 0 horizon lower upper) := by
  let process : unitInterval → Ω → ℝ := fun t ω =>
    X (horizon * unitInterval.toNNReal t) ω
  have hprocessCadlag : ∀ᵐ ω ∂P,
      IsCadlag (fun t : unitInterval => process t ω) := by
    let timeChange : unitInterval → ℝ≥0 :=
      fun t => horizon * unitInterval.toNNReal t
    have htimeMonotone : Monotone timeChange := by
      intro s t hst
      exact mul_le_mul_of_nonneg_left hst horizon.2
    have htimeContinuous : Continuous timeChange := by
      exact continuous_const.mul unitInterval.toNNReal_continuous
    filter_upwards [h.ae_cadlag] with ω hω
    exact hω.comp_monotone_continuous htimeMonotone htimeContinuous
  have hpathLaw : HasLaw (Process.Path.Cadlag.pathMap process)
      (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)) P := by
    simpa [unitIntervalPathLaw, process, Process.Path.Cadlag.pathLaw] using
      (Process.Path.Cadlag.hasLaw_pathMap process
        (fun t => h.aemeasurable_eval _))
  have hpreimage :
      {ω | Process.Path.Cadlag.pathMap process ω ∈
        Skorokhod.corridorStartingAtZero lower upper} =ᵐ[P]
        fullSegmentCorridorEvent X 0 horizon lower upper := by
    filter_upwards [h.ae_start_eq_zero, hprocessCadlag] with ω hzero hω
    rw [Process.Path.Cadlag.pathMap_eq_of_cadlag process ω hω]
    have hbot : unitInterval.toNNReal ⊥ = 0 := by
      apply Subtype.ext
      simp [unitInterval.toNNReal]
    simp [process, Skorokhod.corridorStartingAtZero,
      Skorokhod.rangeInOpenInterval, fullSegmentCorridorEvent,
      segmentIncrement, hzero, hbot]
  have hcorridorMeasurable :=
    Skorokhod.measurableSet_corridorStartingAtZero lower upper
  calc
    (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.corridorStartingAtZero lower upper) =
      P {ω | Process.Path.Cadlag.pathMap process ω ∈
        Skorokhod.corridorStartingAtZero lower upper} :=
      (hpathLaw.measure_eq hcorridorMeasurable).symm
    _ = P (fullSegmentCorridorEvent X 0 horizon lower upper) :=
      measure_congr hpreimage

/-- The unit-interval path-law probability of a zero-start corridor with an
open terminal window is the probability of the corresponding complete-segment
corridor return event for the original process. -/
theorem unitIntervalPathLaw_measure_corridorReturnEvent
    (h : IsLevyProcess X P) (horizon : ℝ≥0)
    (lower upper coreLower coreUpper : ℝ) :
    (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.corridorStartingAtZero lower upper ∩
          {f : CadlagPath unitInterval ℝ | f ⊤ ∈ Set.Ioo coreLower coreUpper}) =
      P (fullSegmentCorridorReturnEvent X 0 horizon lower upper
        coreLower coreUpper) := by
  let process : unitInterval → Ω → ℝ := fun t ω =>
    X (horizon * unitInterval.toNNReal t) ω
  have hprocessCadlag : ∀ᵐ ω ∂P,
      IsCadlag (fun t : unitInterval => process t ω) := by
    let timeChange : unitInterval → ℝ≥0 :=
      fun t => horizon * unitInterval.toNNReal t
    have htimeMonotone : Monotone timeChange := by
      intro s t hst
      exact mul_le_mul_of_nonneg_left hst horizon.2
    have htimeContinuous : Continuous timeChange := by
      exact continuous_const.mul unitInterval.toNNReal_continuous
    filter_upwards [h.ae_cadlag] with ω hω
    exact hω.comp_monotone_continuous htimeMonotone htimeContinuous
  have hpathLaw : HasLaw (Process.Path.Cadlag.pathMap process)
      (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)) P := by
    simpa [unitIntervalPathLaw, process, Process.Path.Cadlag.pathLaw] using
      (Process.Path.Cadlag.hasLaw_pathMap process
        (fun t => h.aemeasurable_eval _))
  let pathEvent : Set (CadlagPath unitInterval ℝ) :=
    Skorokhod.corridorStartingAtZero lower upper ∩
      {f : CadlagPath unitInterval ℝ | f ⊤ ∈ Set.Ioo coreLower coreUpper}
  have hpathEventMeasurable : MeasurableSet pathEvent := by
    apply (Skorokhod.measurableSet_corridorStartingAtZero lower upper).inter
    exact (Skorokhod.measurable_apply ⊤) measurableSet_Ioo
  have hpreimage :
      {ω | Process.Path.Cadlag.pathMap process ω ∈ pathEvent} =ᵐ[P]
        fullSegmentCorridorReturnEvent X 0 horizon lower upper
          coreLower coreUpper := by
    filter_upwards [h.ae_start_eq_zero, hprocessCadlag] with ω hzero hω
    rw [Process.Path.Cadlag.pathMap_eq_of_cadlag process ω hω]
    have hbot : unitInterval.toNNReal ⊥ = 0 := by
      apply Subtype.ext
      simp [unitInterval.toNNReal]
    simp [pathEvent, process, Skorokhod.corridorStartingAtZero,
      Skorokhod.rangeInOpenInterval, fullSegmentCorridorReturnEvent,
      segmentCorridorEndpointEvent, fullSegmentCorridorEvent,
      segmentIncrement, hzero, hbot]
  calc
    (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ))
        pathEvent =
      P {ω | Process.Path.Cadlag.pathMap process ω ∈ pathEvent} :=
      (hpathLaw.measure_eq hpathEventMeasurable).symm
    _ = P (fullSegmentCorridorReturnEvent X 0 horizon lower upper
          coreLower coreUpper) := measure_congr hpreimage

set_option backward.isDefEq.respectTransparency false

/-- Removing the redundant zero-start constraint identifies the open
Skorokhod corridor with the original process's complete-segment event. -/
theorem unitIntervalPathLaw_measure_rangeInOpenInterval
    (h : IsLevyProcess X P) (horizon : ℝ≥0) (lower upper : ℝ) :
    (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.rangeInOpenInterval lower upper) =
      P (fullSegmentCorridorEvent X 0 horizon lower upper) := by
  let ν : ProbabilityMeasure (CadlagPath unitInterval ℝ) :=
    h.unitIntervalPathLaw horizon
  have heval := h.unitIntervalPathLaw_finite_eval_hasLaw horizon 1
    (fun _ => (⊥ : unitInterval))
  have hzero : ∀ᵐ path ∂(ν : Measure (CadlagPath unitInterval ℝ)), path ⊥ = 0 := by
    have hp : Measurable (fun v : Fin 1 → ℝ => v 0 = 0) := by
      apply measurableSet_setOfPred.1
      simpa only [Set.preimage, Set.mem_singleton_iff] using
        (measurable_pi_apply (0 : Fin 1) : Measurable (fun v : Fin 1 → ℝ => v 0))
          (measurableSet_singleton (0 : ℝ))
    have hz : ∀ᵐ v ∂((ν : Measure (CadlagPath unitInterval ℝ)).map
        (fun path (_ : Fin 1) => path ⊥)), v 0 = 0 := by
      apply (heval.ae_iff hp).1
      have htime : unitInterval.toNNReal (⊥ : unitInterval) = 0 := by
        rfl
      simpa only [htime, mul_zero] using h.ae_start_eq_zero
    exact (ae_map_iff
      ((Measurable.of_eval (fun _ : Fin 1 => Skorokhod.measurable_apply ⊥)).aemeasurable)
      (measurableSet_setOfPred.2 hp)).1 hz
  calc
    (ν : Measure (CadlagPath unitInterval ℝ)) (Skorokhod.rangeInOpenInterval lower upper) =
        (ν : Measure (CadlagPath unitInterval ℝ))
          (Skorokhod.corridorStartingAtZero lower upper) := by
      apply measure_congr
      filter_upwards [hzero] with path hp
      simp only [Skorokhod.corridorStartingAtZero, Set.mem_inter_iff,
        Set.mem_ofPred, hp, true_and]
    _ = P (fullSegmentCorridorEvent X 0 horizon lower upper) :=
      h.unitIntervalPathLaw_measure_corridorStartingAtZero horizon lower upper

/-- A positive spatial scaling of the path law corresponds to dividing both
physical corridor endpoints by that factor. No stable-law assumption is used. -/
theorem unitIntervalPathLaw_measure_scaled_rangeInOpenInterval
    (h : IsLevyProcess X P) (horizon : ℝ≥0)
    {factor : ℝ} (hfactor : 0 < factor) (lower upper : ℝ) :
    (((h.unitIntervalPathLaw horizon).map (Skorokhod.scalePath factor)) :
      Measure (CadlagPath unitInterval ℝ)) (Skorokhod.rangeInOpenInterval lower upper) =
      P (fullSegmentCorridorEvent X 0 horizon (lower / factor) (upper / factor)) := by
  have hm : Measurable (Skorokhod.scalePath factor) :=
    (Skorokhod.continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm
    (Skorokhod.measurableSet_rangeInOpenInterval _ _)]
  have heq : Skorokhod.scalePath factor ⁻¹' Skorokhod.rangeInOpenInterval lower upper =
      Skorokhod.rangeInOpenInterval (lower / factor) (upper / factor) := by
    ext f
    exact Skorokhod.mem_rangeInOpenInterval_scalePath_iff hfactor f
  rw [heq, h.unitIntervalPathLaw_measure_rangeInOpenInterval]

/-- Assuming weak convergence of the full path laws, open process corridors
with convergent positive spatial factors satisfy the open/closed limiting
probability bounds. Functional convergence is an explicit input. -/
theorem corridor_probability_bounds_of_tendsto_pathLaw
    {ι : Type*} {l : Filter ι}
    {Ωs : ι → Type*} [∀ i, MeasurableSpace (Ωs i)]
    {Ps : ∀ i, Measure (Ωs i)} [∀ i, IsProbabilityMeasure (Ps i)]
    {Xs : ∀ i, ℝ≥0 → Ωs i → ℝ}
    (hs : ∀ i, IsLevyProcess (Xs i) (Ps i)) (horizons : ι → ℝ≥0)
    {ν : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    (hν : Tendsto (fun i => (hs i).unitIntervalPathLaw (horizons i)) l (nhds ν))
    {scales : ι → ℝ} {scale : ℝ}
    (hc : Tendsto scales l (nhds scale))
    (hscale : 0 < scale)
    (lower upper : ℝ) :
    (ν : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.rangeInOpenInterval (lower / scale) (upper / scale)) ≤
        l.liminf (fun i => Ps i (fullSegmentCorridorEvent (Xs i) 0 (horizons i)
          (lower / scales i) (upper / scales i))) ∧
      l.limsup (fun i => Ps i (fullSegmentCorridorEvent (Xs i) 0 (horizons i)
          (lower / scales i) (upper / scales i))) ≤
        (ν : Measure (CadlagPath unitInterval ℝ))
          (Skorokhod.rangeInClosedInterval (lower / scale) (upper / scale)) := by
  simpa only [unitIntervalPathLaw_measure_rangeInOpenInterval] using
    ProbabilityMeasure.corridor_probability_bounds_of_tendsto_scale
      hν hc hscale lower upper

/-- If the limiting path law gives zero mass to the closed-minus-open
corridor boundary, the corresponding moving process-corridor probabilities
converge. No stable-law or moment conditions are imposed by this transfer. -/
theorem tendsto_measure_corridor_of_tendsto_pathLaw
    {ι : Type*} {l : Filter ι}
    {Ωs : ι → Type*} [∀ i, MeasurableSpace (Ωs i)]
    {Ps : ∀ i, Measure (Ωs i)} [∀ i, IsProbabilityMeasure (Ps i)]
    {Xs : ∀ i, ℝ≥0 → Ωs i → ℝ}
    (hs : ∀ i, IsLevyProcess (Xs i) (Ps i)) (horizons : ι → ℝ≥0)
    {ν : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    (hν : Tendsto (fun i => (hs i).unitIntervalPathLaw (horizons i)) l (nhds ν))
    {scales : ι → ℝ} {scale : ℝ}
    (hc : Tendsto scales l (nhds scale))
    (hscale : 0 < scale)
    (lower upper : ℝ)
    (hboundary : (ν : Measure (CadlagPath unitInterval ℝ))
      (Skorokhod.rangeInClosedInterval (lower / scale) (upper / scale) \
        Skorokhod.rangeInOpenInterval (lower / scale) (upper / scale)) = 0) :
    Tendsto (fun i => Ps i (fullSegmentCorridorEvent (Xs i) 0 (horizons i)
        (lower / scales i) (upper / scales i))) l
      (nhds ((ν : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.rangeInOpenInterval (lower / scale) (upper / scale)))) := by
  simpa only [unitIntervalPathLaw_measure_rangeInOpenInterval] using
    ProbabilityMeasure.tendsto_measure_corridor_of_tendsto_scale
      hν hc hscale lower upper hboundary

end ProbabilityTheory.IsLevyProcess

end
