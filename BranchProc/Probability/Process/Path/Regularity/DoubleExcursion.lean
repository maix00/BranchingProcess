/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.DoubleExcursion.LeftLimits
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

namespace BranchProc

/-!
# Almost sure left limits from double-excursion probability bounds

## Public declarations

- `BranchProc.ProbabilityTheory.ae_isCadlag_of_doubleExcursionFailure_tendsto_zero`:
  a.e. right-continuous paths into a complete metric space are a.e. càdlàg
  if, for every `ε>0`, the failure probability of the double-excursion bound
  on a sequence of positive windows tends to zero.

No moment, independence, state-space separability, measurable path map or
measurability of the failure events is required. Outer-measure bounds suffice:
paths with no admissible window belong to every failure event. Countably many
positive tolerances then give the deterministic left-limit criterion.
-/

@[expose] public section

open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

namespace ProbabilityTheory

/-- Vanishing failure probabilities yield a common full-measure set with finite
left limits. The window sequence may depend on the tolerance. -/
theorem ae_isCadlag_of_doubleExcursionFailure_tendsto_zero
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E]
    {P : Measure Ω} {path : Ω → unitInterval → E}
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (path ω))
    (hfailure : ∀ ε > 0, ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧
      Tendsto (fun n => P {ω | ¬ Skorokhod.HasDoubleExcursionBound
        (path ω) (δ n) ε}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, IsCadlag (path ω) := by
  have hone (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∃ δ > 0, Skorokhod.HasDoubleExcursionBound (path ω) δ ε := by
    obtain ⟨δ, hδ, hlim⟩ := hfailure ε hε
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun n => measure_mono fun ω hn hb =>
      hn ⟨δ n, hδ n, hb⟩
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ δ > 0,
      Skorokhod.HasDoubleExcursionBound (path ω) δ (1 / (k + 1 : ℝ)) :=
    ae_all_iff.2 fun k => hone _ (by positivity)
  filter_upwards [hright, hall] with ω hr hb
  apply Skorokhod.isCadlag_of_rightContinuous_of_doubleExcursionBounds hr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, hbound⟩ := hb k
  refine ⟨δ, hδ, ?_⟩
  intro s t u hst htu hu hsu x y z w hsx hxy hyt htz hzw hwu
  exact (hbound s t u hst htu hu hsu x y z w hsx hxy hyt htz hzw hwu).trans hk.le

end ProbabilityTheory

end
