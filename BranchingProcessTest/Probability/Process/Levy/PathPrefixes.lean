/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Data.Real.Basic

public import BranchProc.Probability.Process.Levy.PathLaw.TerminalLeft
public import BranchProc.Probability.Process.Levy.Regularity
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.LogarithmicRate
public import BranchProc.Topology.Order.FloorCadlag
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Range

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Skorokhod _root_.Set
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability.HasIndepIncrements
open scoped _root_.NNReal _root_.Topology

-- A noninteger physical horizon is restricted without rounding; scaling is arbitrary.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P) (q : ℝ) :
    (((h.unitIntervalPathLaw (3 / 2) : Measure (CadlagPath unitInterval ℝ)).map
      (scalePath q)).map (prefixPath ⟨2 / 3, by norm_num⟩)) =
        (h.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ)).map (scalePath q) := by
  have ht : (3 / 2 : ℝ≥0) * unitInterval.toNNReal ⟨2 / 3, by norm_num⟩ = 1 := by
    apply NNReal.coe_injective
    change (3 / 2 : ℝ) * (2 / 3) = 1
    norm_num
  simpa only [ht] using
    h.unitIntervalPathLaw_scaled_prefix (3 / 2) ⟨2 / 3, by norm_num⟩ q

-- Countably many deterministic horizons share a null set. There is no assertion
-- about all real horizons simultaneously. No measurability of G is supplied.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P) (T : ℕ → ℝ≥0) (q : ℕ → ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      terminalLeftPath (scalePath (q n) (Process.Path.Cadlag.pathMap
        (fun t ω => X (T n * unitInterval.toNNReal t) ω) ω)) =
      scalePath (q n) (Process.Path.Cadlag.pathMap
        (fun t ω => X (T n * unitInterval.toNNReal t) ω) ω) :=
  ae_all_iff.2 fun n => h.ae_terminalLeft_scaled_unitIntervalPath_eq (T n) (q n)

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (T : ℕ → ℝ≥0) (q rate : ℕ → ℝ) (G : Set (CadlagPath unitInterval ℝ))
    {v : ℝ}
    (hrate : Tendsto (fun n => rate n * Real.log
      (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | terminalLeftPath (scalePath (q n)
        (Process.Path.Cadlag.pathMap
          (fun t ω => X (T n * unitInterval.toNNReal t) ω) ω)) ∈ G}).toReal)
      atTop (𝓝 v)) :
    Tendsto (fun n => rate n * Real.log
      (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | scalePath (q n) (Process.Path.Cadlag.pathMap
        (fun t ω => X (T n * unitInterval.toNNReal t) ω) ω) ∈ G}).toReal)
      atTop (𝓝 v) := by
  simpa only [h.innerMeasure_terminalLeft_scaled_preimage_eq] using hrate

-- The raw right-continuous source constructs the existing law; no first moment
-- or independent terminal-left model is introduced.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (T : ℝ≥0) :
    ∀ᵐ f ∂((IsLevyProcess.of_rightContinuous h0 h hs hr).unitIntervalPathLaw T :
      Measure (CadlagPath unitInterval ℝ)), f ∈ terminalLeftPathSpace :=
  (IsLevyProcess.of_rightContinuous h0 h hs hr).unitIntervalPathLaw_ae_mem_terminalLeftPathSpace T

-- Restriction and terminal-left modification cannot be interchanged pathwise
-- at an interior jump. The step path floor(2u) retains its value at u=1/2.
example : ∃ f : CadlagPath unitInterval ℝ, ∃ r : unitInterval,
    prefixPath r (terminalLeftPath f) ≠ terminalLeftPath (prefixPath r f) := by
  let r : unitInterval := ⟨1 / 2, by norm_num⟩
  have hc : IsCadlag (fun u : unitInterval => ⌊(2 : ℝ) * (u : ℝ)⌋₊) :=
    BranchProc.IsCadlag.comp_monotone_continuous (hf := IsCadlag.floor_nat)
      (fun _ _ h => mul_le_mul_of_nonneg_left h (by norm_num))
      (continuous_const.mul continuous_subtype_val)
  let f : CadlagPath unitInterval ℝ :=
    ⟨fun u => (⌊(2 : ℝ) * (u : ℝ)⌋₊ : ℝ),
      hc.continuous_comp (continuous_of_discreteTopology : Continuous (fun n : ℕ => (n : ℝ)))⟩
  have hleft : Tendsto (fun u : unitInterval => prefixPath r f u)
      (𝓝[<] (⊤ : unitInterval)) (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hult : (u : ℝ) < 1 := hu
    have hz : ⌊(u : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hult
    change (0 : ℝ) = (⌊2 * ((1 / 2 : ℝ) * (u : ℝ))⌋₊ : ℝ)
    rw [show (2 : ℝ) * (1 / 2 * (u : ℝ)) = u by ring, hz]
    norm_num
  have hb : (⊥ : unitInterval) < ⊤ := by norm_num [unitInterval]
  have hlim := leftLim_eq_of_tendsto
    (h := nhdsLT_neBot_of_exists_lt ⟨⊥, hb⟩) hleft
  refine ⟨f, r, ?_⟩
  intro heq
  have htop := congrArg (fun p : CadlagPath unitInterval ℝ => p ⊤) heq
  rw [prefixPath_apply, show r * (⊤ : unitInterval) = r from mul_one r,
    terminalLeftPath_apply_of_ne_top f (by
      intro heq; have := congrArg (fun u : unitInterval => (u : ℝ)) heq
      norm_num [r] at this), terminalLeftPath_apply_top, hlim] at htop
  norm_num [f, r] at htop

-- The existing nonuniform-cell geometry now applies to a general Lévy law,
-- rather than only a stable path law. This is a probability bound, not an
-- assumed asymptotic rate for the cells.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P) (T : ℝ≥0)
    (upper lower : Skorokhod.PathClass.StepCorridor.StepBoundary)
    (s : Finset (Fin ((Skorokhod.PathClass.StepCorridor.StepBoundary.commonKnots
      upper lower).card - 1)))
    (lo hi : Fin ((Skorokhod.PathClass.StepCorridor.StepBoundary.commonKnots
      upper lower).card - 1) → ℝ)
    (hl : ∀ i ∈ s, lower.rightTrace
      (Skorokhod.PathClass.StepCorridor.StepBoundary.commonPartitionGrid upper lower i.val) =
        (lo i : EReal))
    (hu : ∀ i ∈ s, upper.rightTrace
      (Skorokhod.PathClass.StepCorridor.StepBoundary.commonPartitionGrid upper lower i.val) =
        (hi i : EReal)) (hw : ∀ i ∈ s, lo i < hi i) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.PathClass.StepCorridor.corridorSet upper lower) ≤
      ∏ i ∈ s, (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ))
        (Process.Path.PathClass.StepCorridor.Probability.commonPartitionCellRangeEvent
          (X := fun t (f : CadlagPath unitInterval ℝ) => f t) upper lower i (hi i - lo i)) := by
  have hind := iIndepFun_commonStepBoundaryInteriorCells
    (h.unitIntervalPathLaw_indepIncrements T)
      (fun t => (Skorokhod.measurable_apply t).aemeasurable) upper lower
  exact measure_corridorSet_le_commonPartitionCellRangeProduct upper lower s lo hi hl hu hw
    (by
      unfold commonPartitionCellPath
      exact hind)

-- The proved source corridor rate is consumed in the actual terminal-left
-- representation. Its event still has uniform clearance; it is not silently
-- identified with a pointwise-strict step corridor.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) B)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (B n) / (n : ℝ))
      atTop (𝓝 1)) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / B n) atTop (𝓝 0))
    {horizon : ℕ → ℝ≥0} {ell : ℝ}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1) :
    ∃ C : ℝ, C < 0 ∧ Tendsto (fun n =>
      stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P {ω | terminalLeftPath (scalePath (scale n)⁻¹
          (Process.Path.Cadlag.pathMap
            (fun t ω => X ((horizon n) * unitInterval.toNNReal t) ω) ω)) ∈
              rangeInOpenInterval (-1) 1}).toReal) atTop (𝓝 (ell * C)) := by
  have hL := IsLevyProcess.of_rightContinuous h0 h hs hr
  have heq (n : ℕ) (hn : 0 < scale n) :
      P {ω | terminalLeftPath (scalePath (scale n)⁻¹ (Process.Path.Cadlag.pathMap
        (fun t ω => X ((horizon n) * unitInterval.toNNReal t) ω) ω)) ∈
          rangeInOpenInterval (-1) 1} =
        P (fullSegmentCorridorEvent X 0 (horizon n) (-scale n) (scale n)) := by
    let process (t : unitInterval) (ω : Ω) := X ((horizon n) * unitInterval.toNNReal t) ω
    have hm : HasLaw (Process.Path.Cadlag.pathMap process)
        (hL.unitIntervalPathLaw (horizon n) : Measure (CadlagPath unitInterval ℝ)) P :=
      Process.Path.Cadlag.hasLaw_pathMap process (fun _ => hL.aemeasurable_eval _)
    have hsp : Measurable (scalePath (scale n)⁻¹ : CadlagPath unitInterval ℝ → _) :=
      (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
    have hnorm := (hasLaw_map hsp.aemeasurable).comp hm
    calc
      _ = P {ω | scalePath (scale n)⁻¹ (Process.Path.Cadlag.pathMap process ω) ∈
          rangeInOpenInterval (-1) 1} :=
        hL.measure_terminalLeft_scaled_preimage_eq _ _ _
      _ = ((hL.unitIntervalPathLaw (horizon n)).map (scalePath (scale n)⁻¹) :
          Measure (CadlagPath unitInterval ℝ)) (rangeInOpenInterval (-1) 1) :=
        hnorm.measure_eq (measurableSet_rangeInOpenInterval _ _)
      _ = _ := by
        rw [hL.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval _ (inv_pos.2 hn)]
        simp only [div_inv_eq_mul, neg_one_mul, one_mul]
  obtain ⟨C, hC, _, _, hrate⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction (h := h)
    hs h0 hr ν μ hν hY hDOA hcenter hinverse hscale hsmall hH hcdf
  refine ⟨C, hC, hrate.congr' ?_⟩
  filter_upwards [hscale.eventually_gt_atTop 0] with n hn
  rw [heq n hn]

#print axioms BranchProc.Skorokhod.prefixPath
#print axioms BranchProc.Skorokhod.prefixPath_prefixPath
#print axioms BranchProc.Skorokhod.prefixPath_scalePath
#print axioms BranchProc.MeasureTheory.CadlagPath.measurable_prefixPath
#print axioms BranchProc.MeasureTheory.CadlagPath.measurableSet_terminalLeftPathSpace
#print axioms BranchProc.Skorokhod.terminalLeftPath_eq_self_of_continuousAt_top
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.ae_continuousAt
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.ae_unitIntervalPath_eq
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_ae_start_eq_zero
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_prefix
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_scaled_prefix
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.ae_unitIntervalPath_continuousAt_top
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.ae_terminalLeft_scaled_unitIntervalPath_eq
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_map_terminalLeft
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_ae_mem_terminalLeftPathSpace
#print axioms BranchProc.MeasureTheory.Measure.innerMeasure_mono_ae
#print axioms BranchProc.MeasureTheory.Measure.innerMeasure_congr
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.measure_terminalLeft_scaled_preimage_eq
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.innerMeasure_terminalLeft_scaled_preimage_eq

#print axioms BranchProc.ProbabilityTheory.HasLaw.iIndepFun_iff
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.of_hasLaw_observation
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_indepIncrements
