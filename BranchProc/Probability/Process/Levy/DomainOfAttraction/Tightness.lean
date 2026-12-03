/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Partitions
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.RealTime
public import BranchProc.MeasureTheory.Measure.CadlagPath.EvaluationTightness
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace BranchProc

/-!
# Actual J₁ tightness under non-Gaussian stable attraction

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_shortMaximum`:
  scalar stable attraction (including index two) and quantitative short
  maxima imply actual J₁ tightness through the shared partition proof.

- `BranchProc.ProbabilityTheory.IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_attraction`:
  scalar attraction of the time-one law to a stable law with `0<α<2`, with
  Mogul'skii's sine centering at index one, implies J₁ tightness of
  `Law((X(nt)/Bₙ)₀≤t≤1)`.

Fixed-time tightness follows from the already proved real-time scalar limits.
The actual continuous short maxima give uniform finite-window and endpoint
bounds; each scale's finite prefix is absorbed before summing the budgets.
Compact-range control is derived from a finite observation grid and a
high-probability partition. No tightness, moment, regular-variation or
simultaneous-cutoff assumption is added. This proves the non-Gaussian
functional-tightness input (6) in A. A. Mogul'skii, “Small deviations in the
sample function space”, Theorem 4, §5 (1974), DOI:10.1137/1119081.
The Gaussian adapter in `Gaussian/Tightness` invokes this same assembly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Set
open scoped _root_.NNReal _root_.ENNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Scalar stable attraction and proved short maxima give actual normalized
Lévy path tightness through a stable-index-independent assembly. -/
theorem isTightMeasureSet_normalizedPathLaws_of_shortMaximum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hmaximum : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
          (d : ℝ) ≤ δ * n → P {ω | ∃ t ∈ Icc s (s + d),
            ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal (C * δ)) :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map (Skorokhod.scalePath (normalization n)⁻¹)) :
        Measure (CadlagPath unitInterval ℝ))) := by
  let laws (n : ℕ) := (h.unitIntervalPathLaw (n : ℝ≥0)).map
    (Skorokhod.scalePath (normalization n)⁻¹)
  apply MeasureTheory.isTightMeasureSet_range_of_evalTight_of_eventual_partitionBounds
    (fun n => (laws n : Measure (CadlagPath unitInterval ℝ)))
    (fun _ => isTightMeasureSet_singleton)
  · intro t
    let scaled (n : ℕ) : IsLevyProcess (fun s ω => (normalization n)⁻¹ * X s ω) P :=
      h.map (AddMonoidHom.mulLeft (normalization n)⁻¹)
        (by change Measurable (fun x : ℝ => (normalization n)⁻¹ * x); fun_prop)
        (by change Continuous (fun x : ℝ => (normalization n)⁻¹ * x); fun_prop)
    have hscaled (n : ℕ) : (scaled n).unitIntervalPathLaw (n : ℝ≥0) = laws n := by
      apply Subtype.ext
      exact h.unitIntervalPathLaw_smul (n : ℝ≥0) (normalization n)⁻¹
    have hcoords (n : ℕ) : HasLaw
        (fun ω => (normalization n)⁻¹ * X ((n : ℝ≥0) * unitInterval.toNNReal t) ω)
        (((laws n).map (fun path => path t)) : Measure ℝ) P := by
      have hv := (scaled n).unitIntervalPathLaw_finite_eval_hasLaw (n : ℝ≥0) 1
        (fun _ => t)
      have hs := (hasLaw_map (measurable_pi_apply (0 : Fin 1)).aemeasurable).comp hv
      have hm : Measurable (fun path : CadlagPath unitInterval ℝ =>
          fun _ : Fin 1 => path t) := Measurable.of_eval (fun _ => Skorokhod.measurable_apply t)
      simpa only [Measure.map_map (measurable_pi_apply (0 : Fin 1)) hm,
        Function.comp_def, hscaled, ProbabilityMeasure.toMeasure_map] using hs
    have hd := h.tendstoInDistribution_normalized_eval_mul_nat_of_stable_attraction
      ν μ hν hlimit hDOA (unitInterval.toNNReal t)
    have hmarg : TendstoInDistribution
        (fun n ω => (normalization n)⁻¹ * X ((n : ℝ≥0) * unitInterval.toNNReal t) ω)
        atTop (fun x : ℝ => (unitInterval.toNNReal t : ℝ) ^ α⁻¹ * x)
        (fun _ : ℕ => P) (μ : Measure ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm, one_div] using hd
    have heq (n : ℕ) :
        (⟨P.map (fun ω => (normalization n)⁻¹ * X ((n : ℝ≥0) * unitInterval.toNNReal t) ω),
          (Measure.isProbabilityMeasure_map_iff (hcoords n).aemeasurable).2 inferInstance⟩ : ProbabilityMeasure ℝ) =
          (laws n).map (fun path => path t) := by
      apply Subtype.ext
      exact (hcoords n).map_eq
    let limit : ProbabilityMeasure ℝ := ⟨(μ : Measure ℝ).map
      (fun x : ℝ => (unitInterval.toNNReal t : ℝ) ^ α⁻¹ * x),
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩
    have hconv : Tendsto (fun n => (laws n).map (fun path => path t)) atTop (𝓝 limit) :=
      hmarg.tendsto.congr' (Filter.Eventually.of_forall heq)
    have hcompact := hconv.isCompact_insert_range
    have hclosure : IsCompact (closure (Set.range fun n => (laws n).map (fun path => path t))) :=
      hcompact.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hcompact.isClosed)
    have htight := MeasureTheory.isTightMeasureSet_of_isCompact_closure hclosure
    convert htight using 1
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  · intro ε hε η hη
    exact h.exists_eventually_partitionBound_of_shortMaximum hDOA.eventually_scale_pos hmaximum hε hη

/-- Non-Gaussian stable attraction supplies the common actual-path tightness
criterion with its proved short-maximum bounds. -/
theorem isTightMeasureSet_normalizedPathLaws_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0)) (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization) :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map (Skorokhod.scalePath (normalization n)⁻¹)) :
        Measure (CadlagPath unitInterval ℝ))) := by
  exact h.isTightMeasureSet_normalizedPathLaws_of_shortMaximum ν μ hν hlimit hDOA
    (fun ε hε => h.exists_shortMaximum_constants_of_attraction ν μ hν hlimit hDOA
      hα₂ hcenter hε)

end ProbabilityTheory.IsLevyProcess

end
