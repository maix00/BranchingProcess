/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Energy
public import BranchProc.Probability.Process.Levy.PathLaw.TerminalLeft
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.FiniteUnionNullMeasurable
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.Relative
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.SmallScale

namespace BranchProc

/-!
# Source-process finite unions and Mogul'skii's relative class M

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.finiteCorridorUnion_rate`: the source law
  of the normalized horizon-n path has the finite-union rate `C*2^α*min Hᵢ`.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction`:
  the original right-continuous process has matching inner/outer logarithmic
  rates `C*2^α*H` for every relative M set in the terminal-left source domain,
  with a unique common approximation energy. No target measurability is assumed.

A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5, p. 765, repeating Theorem 1, (15), and §1 definitions (9)--(13),
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation 19(4) (1975), 726--736, DOI:10.1137/1119081.
The finite-union and relative approximation proofs are the existing generic
ones. Canonical path-law transport handles null-measurable corridors; the
already-proved terminal-left equality transfers arbitrary target inner/outer
probabilities back to the original process representation.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

private lemma normalized_log_eq_neg_ratio (r p : ℝ) :
    r * Real.log p = -(Real.log p / (-r⁻¹)) := by
  simp [div_eq_mul_inv, mul_comm]

namespace IsLevyProcess
open _root_.ProbabilityTheory

private lemma source_step_ratio
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (c : ContinuousAdmissibleStepCorridor) :
    let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
      (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
    let g := fun n => -((stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))⁻¹)
    Tendsto g atTop atBot ∧
    (∀ n, NullMeasurableSet {ω | paths n ω ∈ c.toSet} P) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ c.toSet}).toReal) ∧
    Tendsto (fun n => Real.log (P {ω | paths n ω ∈ c.toSet}).toReal / g n)
      atTop (nhds (smallDeviationEnergyCoefficient α C * (c.energy α).toReal)) := by
  dsimp only
  let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
    (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
  let ρ := fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hα := hY.increments.strictlyStable.isAlphaStable.alpha_pos
  have hα₂ := hY.increments.strictlyStable.isAlphaStable.alpha_le_two
  have hρzero : Tendsto ρ atTop (nhds 0) := by
    have hh := tendsto_stableSmallDeviationRate_zero_of_slowVariation
      (hDOA.tendsto_scale_atTop hY.increments.strictlyStable.isAlphaStable)
      hinverse hscale hsmall hα hα₂ hslow
    apply hh.congr'
    filter_upwards [] with n
    simp only [ρ, stableSmallDeviationRate, stableScaleTime, div_div, mul_comm]
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation hα hα₂ hslow).comp hscale
  have hρpos : ∀ᶠ n : ℕ in atTop, 0 < ρ n := by
    filter_upwards [hκtop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
    exact div_pos hk (by exact_mod_cast hn)
  have hright : Tendsto ρ atTop (𝓝[>] (0 : ℝ)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hρzero, tendsto_principal.2 hρpos⟩
  have hg := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hright)
  have hpmeas (n : ℕ) : AEMeasurable (paths n) P := by
    have hm : Measurable (Skorokhod.scalePath (scale n)⁻¹ : CadlagPath unitInterval ℝ → _) :=
      (Skorokhod.continuous_scalePath.comp
        (continuous_const.prodMk continuous_id)).measurable
    exact hm.aemeasurable.comp_aemeasurable
      (Process.Path.Cadlag.aemeasurable_pathMap
        (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω)
        (fun _ => h.aemeasurable_eval _))
  have hnull (n : ℕ) : NullMeasurableSet {ω | paths n ω ∈ c.toSet} P :=
    ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability.ContinuousAdmissibleStepCorridor.nullMeasurableSet_preimage_toSet_of_aemeasurable c P (paths n) (hpmeas n)
  have heq (n : ℕ) : P {ω | paths n ω ∈ c.toSet} =
      (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' c.toSet) := by
    have hlaw : HasLaw (Process.Path.Cadlag.pathMap
        (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω))
        (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) P :=
      Process.Path.Cadlag.hasLaw_pathMap _ (fun _ => h.aemeasurable_eval _)
    have hs : NullMeasurableSet ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' c.toSet)
        (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) :=
      ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability.ContinuousAdmissibleStepCorridor.nullMeasurableSet_preimage_toSet_of_aemeasurable c _ _
        (Skorokhod.continuous_scalePath.comp
          (continuous_const.prodMk continuous_id)).measurable.aemeasurable
    rw [← hlaw.map_eq] at hs ⊢
    exact (Measure.map_apply₀ hlaw.aemeasurable hs).symm
  have hsource := h.tendsto_corridorLog_eq_energyRate ν μ hν hY hDOA hcenter
    hinverse hscale hsmall hcdf hRange c
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ c.toSet}).toReal := by
    filter_upwards [hsource.1] with n hn
    rw [heq]
    exact ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  refine ⟨hg, hnull, hpos, ?_⟩
  have hn := hsource.2.neg
  have ht : -(C * 2 ^ α * (c.energy α).toReal) =
      smallDeviationEnergyCoefficient α C * (c.energy α).toReal := by
    simp [smallDeviationEnergyCoefficient, neg_mul]
  rw [ht] at hn
  apply hn.congr'
  filter_upwards [] with n
  rw [heq]
  simpa only [neg_neg, ContinuousAdmissibleStepCorridor.toSet, FiniteStepCorridor.toSet] using congrArg Neg.neg
    (normalized_log_eq_neg_ratio
      (stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))
      (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' c.toSet)).toReal))

private lemma source_finiteUnion_ratio
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (G : FiniteCorridorUnion α) :
    let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
      (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
    let g := fun n => -((stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))⁻¹)
    Tendsto g atTop atBot ∧
    (∀ n, NullMeasurableSet {ω | paths n ω ∈ G.toSet} P) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ G.toSet}).toReal) ∧
    Tendsto (fun n => Real.log (P {ω | paths n ω ∈ G.toSet}).toReal / g n)
      atTop (nhds (smallDeviationEnergyCoefficient α C * G.realEnergy)) := by
  let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
    (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
  let g := fun n => -((stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))⁻¹)
  have hs := fun i : Fin G.count => source_step_ratio h ν μ hν hY hDOA hcenter
    hinverse hscale hsmall hcdf hRange (G.pieces i)
  have hg := (hs ⟨0, G.count_pos⟩).1
  have hh := tendsto_log_finiteCorridorUnion_preimage_probability_ratio_of_nullMeasurable
    P G paths g hg (smallDeviationEnergyCoefficient_pos hRange.negative)
    (fun n i => (hs i).2.1 n) (fun i => (hs i).2.2.1)
    (fun i => (hs i).2.2.2)
  exact ⟨hg, hh⟩

/-- The native source finite-union rate; its energy is the minimum of the
component corridor energies, not their sum. -/
theorem finiteCorridorUnion_rate
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (G : FiniteCorridorUnion α) :
    let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
      (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
    (∀ n, NullMeasurableSet {ω | paths n ω ∈ G.toSet} P) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ G.toSet}).toReal) ∧
    Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
      Real.log (P {ω | paths n ω ∈ G.toSet}).toReal)
      atTop (nhds (C * 2 ^ α * G.realEnergy)) := by
  have hh := source_finiteUnion_ratio h ν μ hν hY hDOA hcenter hinverse
    hscale hsmall hcdf hRange G
  refine ⟨hh.2.1, hh.2.2.1, ?_⟩
  have hn := hh.2.2.2.neg
  have ht : -(smallDeviationEnergyCoefficient α C * G.realEnergy) =
      C * 2 ^ α * G.realEnergy := by simp [smallDeviationEnergyCoefficient]
  rw [ht] at hn
  apply hn.congr'
  filter_upwards [] with n
  exact (normalized_log_eq_neg_ratio _ _).symm

end IsLevyProcess

namespace HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- Mogul'skii (1974), Theorem 4, for the original relative class M in the
terminal-left source path space. Both inner and outer probabilities are on
the original probability space and the actual normalized horizon-n path;
the target need not be measurable. All scalar-attraction assumptions remain
explicit, and càdlàg regularity is derived from the original right continuity. -/
theorem approximableSet_innerOuterRate_of_stable_attraction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasRelativeVanishingEnergyGapApproximation α terminalLeftPathSpace G) :
    let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
      (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
    ∃ C : ℝ, C < 0 ∧ HasStableProcessEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃! H : ℝ,
        ∃ A : RelativeFiniteCorridorUnionApproximation α terminalLeftPathSpace G,
          ∃ hLimits : RelativeFiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy ∧
            (0 < H ∧ H ≤ (A.inner 0).realEnergy) ∧
            (∀ᶠ n : ℕ in atTop, 0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal) ∧
            (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ G}).toReal) ∧
            Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
              Real.log (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal)
              atTop (nhds (C * 2 ^ α * H)) ∧
            Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
              Real.log (P {ω | paths n ω ∈ G}).toReal)
              atTop (nhds (C * 2 ^ α * H)) := by
  let hL := IsLevyProcess.of_rightContinuous hstart h hstationary hright
  obtain ⟨C, hC, _, hRange⟩ := hY.exists_jointCorridorEscapeRate hcdf
  let raw := fun n ω => Skorokhod.scalePath (scale n)⁻¹
    (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
  let paths := fun n ω => Skorokhod.terminalLeftPath (raw n ω)
  let g := fun n => -((stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))⁻¹)
  let κ := smallDeviationEnergyCoefficient α C
  have hκ : 0 < κ := smallDeviationEnergyCoefficient_pos hC
  have hpaths : ∀ n ω, paths n ω ∈ terminalLeftPathSpace :=
    fun _ _ => terminalLeftPath_mem_space _
  have hFiniteUnionRate (U : FiniteCorridorUnion α) :
      (∀ n, NullMeasurableSet {ω | paths n ω ∈ U.toSet} P) ∧
      (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ U.toSet}).toReal) ∧
      Tendsto (fun n => Real.log (P {ω | paths n ω ∈ U.toSet}).toReal / g n)
        atTop (nhds (κ * U.realEnergy)) := by
    have hu := IsLevyProcess.source_finiteUnion_ratio hL ν μ hν hY hDOA hcenter
      hinverse hscale hsmall hcdf hRange U
    have hae (n : ℕ) : {ω | paths n ω ∈ U.toSet} =ᵐ[P] {ω | raw n ω ∈ U.toSet} :=
      (hL.ae_terminalLeft_scaled_unitIntervalPath_eq (n : ℝ≥0) (scale n)⁻¹).preimage U.toSet
    have heq (n : ℕ) : P {ω | paths n ω ∈ U.toSet} = P {ω | raw n ω ∈ U.toSet} :=
      measure_congr (hae n)
    refine ⟨fun n => (hu.2.1 n).congr (hae n).symm, ?_, ?_⟩
    · filter_upwards [hu.2.2.1] with n hn
      rw [heq]
      exact hn
    · apply hu.2.2.2.congr'
      filter_upwards [] with n
      rw [heq]
  rcases hG with ⟨A⟩
  have hg : Tendsto g atTop atBot :=
    (IsLevyProcess.source_finiteUnion_ratio hL ν μ hν hY hDOA hcenter
      hinverse hscale hsmall hcdf hRange (A.inner 0)).1
  obtain ⟨hLimits, hInnerPos, hOuterPos, hInnerRate, hOuterRate, hBounds⟩ :=
    tendsto_inner_outer_log_probability_ratio_of_RelativeFiniteCorridorUnionApproximation
      P paths terminalLeftPathSpace hpaths g hg hκ A hFiniteUnionRate
  let H := hLimits.commonEnergy
  have heqInner (n : ℕ) : BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G} =
      BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | raw n ω ∈ G} :=
    hL.innerMeasure_terminalLeft_scaled_preimage_eq (n : ℝ≥0) (scale n)⁻¹ G
  have heqOuter (n : ℕ) : P {ω | paths n ω ∈ G} = P {ω | raw n ω ∈ G} :=
    hL.measure_terminalLeft_scaled_preimage_eq (n : ℝ≥0) (scale n)⁻¹ G
  refine ⟨C, hC, hRange, H, ⟨A, hLimits, rfl, hBounds, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hInnerPos] with n hn
    rw [← heqInner]
    exact hn
  · filter_upwards [hOuterPos] with n hn
    rw [← heqOuter]
    exact hn
  · have hh : Tendsto (fun n => -(Real.log (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal / g n))
        atTop (nhds (C * 2 ^ α * H)) := by
      simpa only [κ, H, smallDeviationEnergyCoefficient, neg_mul, neg_neg] using hInnerRate.neg
    apply hh.congr'
    filter_upwards [] with n
    rw [heqInner]
    exact (normalized_log_eq_neg_ratio _ _).symm
  · have hh : Tendsto (fun n => -(Real.log (P {ω | paths n ω ∈ G}).toReal / g n))
        atTop (nhds (C * 2 ^ α * H)) := by
      simpa only [κ, H, smallDeviationEnergyCoefficient, neg_mul, neg_neg] using hOuterRate.neg
    apply hh.congr'
    filter_upwards [] with n
    rw [heqOuter]
    exact (normalized_log_eq_neg_ratio _ _).symm
  · intro H' hH'
    obtain ⟨A', hLimits', hEq', _⟩ := hH'
    have heq := RelativeFiniteCorridorUnionEnergyLimits.commonEnergy_eq_of_approximation
      P paths terminalLeftPathSpace hpaths g hg hκ A' A hLimits' hLimits hFiniteUnionRate
    exact hEq'.trans heq

end HasIndepIncrements

end ProbabilityTheory
