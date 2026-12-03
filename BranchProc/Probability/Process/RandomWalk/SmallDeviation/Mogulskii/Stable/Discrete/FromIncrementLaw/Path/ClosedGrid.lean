/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousLower

namespace BranchProc

/-!
# Unmarked full-grid continuous-corridor lower probabilities

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_closedGridCorridorLowerRate_of_stableDomain`:
  scalar stable attraction yields an identified raw clock d and stable
  escape rate C. For D<d C 2^α∫(g−f)^(-α), a_n→∞ and κ_X(a_n)/n→0,
  eventually `exp(D n/κ_X(a_n))≤P(E_n(x))`, including every grid point.

This is the full-grid form of B. Mallein, *N-branching random walk with
α-stable spine*, arXiv:1503.03762v2, Theorem 2.3, p.5. It is derived
from the more general marked lower result using the original increments and
identically zero marks. No second corridor probability proof, moment
hypothesis or independence assumption is introduced. The original
increment clock is kept explicit rather than silently using the printed
limiting-Y truncated moment norming.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_closedGridCorridorLowerRate_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)) (initial D : ℝ),
          (∀ t, lower t < upper t) → lower ⊥ < initial → initial < upper ⊥ →
          D < d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper →
          ∀ (scale : ℕ → ℝ), Tendsto scale atTop atTop →
          Tendsto (fun n => stableScaleTime α ν (scale n) / (n : ℝ)) atTop (𝓝 0) →
          ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal (Real.exp (D * (n : ℝ) / stableScaleTime α ν (scale n))) ≤
              iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n initial) := by
  let embed : ℝ → ℝ × ℝ := fun x => (x, 0)
  have he : Measurable embed := measurable_id.prodMk measurable_const
  let ν₀ := ν.map embed
  let : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hfst : ν₀.map Prod.fst = ν := by
    rw [Measure.map_map measurable_fst he]
    change ν.map id = ν
    exact Measure.map_id
  have hDOA₀ : IsInDomainOfAttractionAlong (ν₀.map Prod.fst) μ B (fun _ => 0) := by
    simpa only [hfst] using hDOA
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hRate⟩ :=
    Marked.exists_continuousCorridorLowerRate_of_stableDomain ν₀ hDOA₀ hStable hcdf
  rw [hfst] at hclock
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper initial D hw hl hu hD scale hscale hsmall
  have htail : Tendsto (fun n => stableScaleTime α (ν₀.map Prod.fst) (scale n) *
      ν₀.real {z | (0 : ℝ) < z.2}) atTop (𝓝 0) := by
    have hz : ν₀ {z | (0 : ℝ) < z.2} = 0 := by
      rw [Measure.map_apply he (measurableSet_lt measurable_const measurable_snd)]
      simp [embed]
    simpa only [measureReal_def, hz, ENNReal.toReal_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have h := hRate lower upper initial initial D hw hl le_rfl hu hD scale (fun _ => 0)
    hscale (by simpa only [hfst] using hsmall) htail
  have hmeasure (n : ℕ) (x : ℝ) :
      iidSequenceLaw ν₀ (Marked.continuousCorridorEvent lower upper scale (fun _ => 0) n x) =
        iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x) := by
    rw [← iidSequenceLaw_map_coordinatewise ν embed he,
      Measure.map_apply (show Measurable (fun ω : ℕ → ℝ => fun k => embed (ω k)) from
        measurable_pi_iff.mpr fun k => he.comp (measurable_pi_apply k))
        (Marked.measurableSet_continuousCorridorEvent lower upper scale (fun _ => 0) n x)]
    congr 1
    ext increment
    simp only [Set.mem_preimage, Marked.continuousCorridorEvent, Set.mem_ofPred_eq,
      embed, le_refl, implies_true, and_true]
  filter_upwards [h] with n hn
  simpa only [hfst, hmeasure] using hn initial ⟨le_rfl, le_rfl⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
end
