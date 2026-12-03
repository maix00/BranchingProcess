/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.StationaryIncrements.Basic
public import BranchProc.Probability.Process.Path.Scaling.Cadlag
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import BranchProc.Probability.ConvergenceInDistribution.Basic

namespace BranchProc

/-!
# Negligible bounded-duration increments at a vanishing spatial scale

## Public declarations

- `BranchProc.ProbabilityTheory.HasStationaryIncrements.tendstoInMeasure_smul_increment_of_bounded_duration`:
  for an almost surely càdlàg process in a second-countable real normed space,
  with stationary increments on a finite measure space, `aₙ → 0` and eventually
  bounded deterministic durations `dₙ` imply `aₙ • (X(sₙ+dₙ)−X(sₙ)) → 0`
  in probability, for arbitrary
  deterministic starting times `sₙ`. No independent increments, moments or
  zero initial value are required.
- `BranchProc.ProbabilityTheory.HasStationaryIncrements.tendstoInDistribution_smul_eval_add_of_bounded_duration`:
  if `aₙ → 0`, a normalized marginal limit `aₙ • X(sₙ) ⇒ Z` is unchanged
  by replacing `sₙ` by `sₙ+dₙ` with bounded nonnegative deterministic `dₙ`.
- `BranchProc.ProbabilityTheory.HasStationaryIncrements.eventually_uniform_measure_smul_increment_le`:
  under the preceding finite-measure and càdlàg assumptions, for `ε,η>0`
  and fixed `T`, eventually simultaneously for every deterministic `s,d`,
  `d≤T` implies `P(ε≤‖aₙ • (X(s+d)−X(s))‖)≤η`.

This transfers bounded-time path control through the existing stationary
increment law, rather than estimating moments of the remainder.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.HasStationaryIncrements
open _root_.ProbabilityTheory

/-- Bounded-duration increments at arbitrary deterministic starting times
vanish in probability after multiplication by a factor tending to zero. -/
theorem tendstoInMeasure_smul_increment_of_bounded_duration
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → E} (h : HasStationaryIncrements X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (starts durations : ℕ → ℝ≥0) {T : ℝ≥0}
    (hdurations : ∀ᶠ n in atTop, durations n ≤ T)
    {factors : ℕ → ℝ} (hfactors : Tendsto factors atTop (nhds 0)) :
    TendstoInMeasure P
      (fun n ω => factors n • (X (starts n + durations n) ω - X (starts n) ω))
      atTop (fun _ => 0) := by
  have hbounded := Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_times
    hcadlag hdurations hfactors
  have hae : ∀ᵐ ω ∂P, Tendsto
      (fun n => factors n • (X (durations n) ω - X 0 ω)) atTop (nhds 0) := by
    filter_upwards [hbounded] with ω hω
    simpa only [smul_sub, zero_smul, sub_zero] using
      hω.sub (hfactors.smul_const (X 0 ω))
  have hsmall : TendstoInMeasure P
      (fun n ω => factors n • (X (durations n) ω - X 0 ω)) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((hmeas _).sub (hmeas 0) |>.const_smul (factors n)).aestronglyMeasurable) hae
  rw [tendstoInMeasure_iff_norm] at hsmall ⊢
  intro ε hε
  have heq (n : ℕ) :
      P {ω | ε ≤ ‖factors n • (X (starts n + durations n) ω - X (starts n) ω) - 0‖} =
        P {ω | ε ≤ ‖factors n • (X (durations n) ω - X 0 ω) - 0‖} := by
    have hi := (h (starts n) (durations n)).comp
      (show Measurable (fun x : E => factors n • x) by fun_prop)
    exact hi.measure_mem_eq (s := {x : E | ε ≤ ‖x - 0‖})
      (measurableSet_le measurable_const ((measurable_id.sub_const 0).norm))
  simpa only [heq] using hsmall ε hε

/-- Negligibility of bounded-duration increments is uniform over all
deterministic starts and durations up to a fixed bound. The selection argument
chooses deterministic witnesses, not random times depending on the path. -/
theorem eventually_uniform_measure_smul_increment_le
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → E} (h : HasStationaryIncrements X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (T : ℝ≥0) {factors : ℕ → ℝ}
    (hfactors : Tendsto factors atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ s d : ℝ≥0, d ≤ T →
      P {ω | ε ≤ ‖factors n • (X (s + d) ω - X s ω)‖} ≤ η := by
  classical
  let bad (n : ℕ) := ∃ s d : ℝ≥0, d ≤ T ∧
    η < P {ω | ε ≤ ‖factors n • (X (s + d) ω - X s ω)‖}
  have hwitness : ∀ n : ℕ, ∃ s d : ℝ≥0, d ≤ T ∧
      (bad n → η < P {ω | ε ≤ ‖factors n • (X (s + d) ω - X s ω)‖}) := by
    intro n
    by_cases hb : bad n
    · obtain ⟨s, d, hd, hp⟩ := hb
      exact ⟨s, d, hd, fun _ => hp⟩
    · exact ⟨0, 0, bot_le, fun hb' => (hb hb').elim⟩
  choose starts durations hdurations hfailure using hwitness
  have hsmall := h.tendstoInMeasure_smul_increment_of_bounded_duration
    hcadlag hmeas starts durations (Eventually.of_forall hdurations) hfactors
  have hprob := (tendstoInMeasure_iff_norm.1 hsmall ε hε).eventually
    (Iio_mem_nhds hη)
  filter_upwards [hprob] with n hn
  intro s d hd
  by_contra hnot
  have hb : bad n := ⟨s, d, hd, lt_of_not_ge hnot⟩
  exact (not_lt_of_ge (hfailure n hb).le) (by simpa only [sub_zero] using hn)

/-- Adding an arbitrary bounded nonnegative duration preserves a normalized
marginal limit, provided the spatial factor tends to zero. -/
theorem tendstoInDistribution_smul_eval_add_of_bounded_duration
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → E} (h : HasStationaryIncrements X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (starts durations : ℕ → ℝ≥0) {T : ℝ≥0}
    (hdurations : ∀ᶠ n in atTop, durations n ≤ T)
    {factors : ℕ → ℝ} (hfactors : Tendsto factors atTop (nhds 0))
    {Z : Ω' → E}
    (hbase : TendstoInDistribution (fun n ω => factors n • X (starts n) ω)
      atTop Z (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω => factors n • X (starts n + durations n) ω)
      atTop Z (fun _ => P) P' := by
  have herror := h.tendstoInMeasure_smul_increment_of_bounded_duration
    hcadlag hmeas starts durations hdurations hfactors
  have hsum := hbase.add_of_tendstoInMeasure_const herror
    (fun n => ((hmeas _).sub (hmeas _) |>.const_smul (factors n)))
  have heq : ∀ᶠ n in atTop,
      (fun ω => factors n • X (starts n) ω +
        factors n • (X (starts n + durations n) ω - X (starts n) ω)) =ᵐ[P]
        (fun ω => factors n • X (starts n + durations n) ω) := by
    filter_upwards [] with n
    filter_upwards [] with ω
    rw [smul_sub]
    abel
  simpa only [add_zero] using BranchProc.MeasureTheory.TendstoInDistribution.congr_eventually (h := hsum) heq
    (fun n => (hmeas _).const_smul (factors n))

end ProbabilityTheory.HasStationaryIncrements

end
