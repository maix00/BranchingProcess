/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Order.RightContinuous
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic

namespace BranchProc

/-!
# Uniform short increments at the initial time

## Public declarations

- `BranchProc.ProbabilityTheory.exists_shortIncrement_probability_bound_of_rightContinuous`:
  for a finite measure and a.e. right-continuous paths with a.e. measurable
  coordinates, every `a,η>0` admits `δ>0` such that
  `P(a<‖X(d)−X(0)‖)≤η` simultaneously for all `0≤d≤δ`.

Only continuity at zero is used. The norm is real-valued, so no state-space
separability, integrability or measurable path map is required. A deterministic
sequence selection reduces the assertion to native a.e.-to-in-measure convergence.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- Right continuity at zero gives one short-time probability bound for all
deterministic durations, without any moment or state-space separability premise. -/
theorem exists_shortIncrement_probability_bound_of_rightContinuous
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E}
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {a : ℝ} (ha : 0 < a) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d ≤ δ,
      P {ω | a < ‖X d ω - X 0 ω‖} ≤ η := by
  by_contra hn
  push Not at hn
  have hw (n : ℕ) : ∃ d : ℝ≥0, d ≤ 1 / (n + 1 : ℝ≥0) ∧
      η < P {ω | a < ‖X d ω - X 0 ω‖} := by
    exact hn _ (by positivity)
  choose d hd hbad using hw
  have htime : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => bot_le) hd
  have hval : ∀ᵐ ω ∂P, Tendsto (fun n => ‖X (d n) ω - X 0 ω‖) atTop (𝓝 0) := by
    filter_upwards [hright] with ω hr
    have hc : ContinuousAt (fun t => X t ω) 0 := by
      have hc := continuousWithinAt_Ioi_iff_Ici.1 (hr 0)
      have hz : Set.Ici (0 : ℝ≥0) = Set.univ := Set.eq_univ_of_forall fun x => by
        change (0 : ℝ) ≤ (x : ℝ)
        exact x.property
      rwa [hz, continuousWithinAt_univ] at hc
    simpa using ((hc.tendsto.comp htime).sub_const (X 0 ω)).norm
  have hm : TendstoInMeasure P (fun n ω => ‖X (d n) ω - X 0 ω‖) atTop
      (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((hmeas _).sub (hmeas _) |>.norm).aestronglyMeasurable) hval
  rw [tendstoInMeasure_iff_norm] at hm
  have hevent := (hm a ha).eventually (gt_mem_nhds hη)
  obtain ⟨n, hn⟩ := hevent.exists
  have hle : P {ω | a < ‖X (d n) ω - X 0 ω‖} ≤
      P {ω | a ≤ ‖‖X (d n) ω - X 0 ω‖ - (0 : ℝ)‖} :=
    measure_mono fun ω hω => by simpa using hω.le
  exact (not_lt_of_ge (hbad n).le) (hle.trans_lt hn)

end ProbabilityTheory

end
