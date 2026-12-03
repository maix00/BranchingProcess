/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.Countable
public import BranchProc.Topology.Order.DenseObservations
public import BranchProc.Probability.Process.IndepIncrements.TimeChange
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.VecNotation

namespace BranchProc

/-!
# Two excursions over every time of a right-continuous path

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalTwoExcursions_le_mul`:
  the same product bound on any closed interval in a second-countable
  densely ordered time space, including
  an interval of zero length.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_rightContinuousTwoExcursions_le_mul`:
  with independent increments and a.e. right-continuous paths, if the initial maximum
  has probability at most `p`, and every deterministic future maximum has
  probability at most `q`, then two ordered increments of size strictly
  larger than `2a` have probability at most `p*q`.

The time interval is any separable, first-countable, densely ordered space
with both endpoints and its order topology. The state space is a normed
additive commutative group with measurable subtraction and open sets.
No stationarity, moment or strong Markov assumption is used. Dense observations
include the terminal endpoint; strict violations persist along simultaneous
order-preserving right approximations, including coincident middle times.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped _root_.ENNReal _root_.Topology

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- The countable-observation product bound extends to every time of an a.e.
right-continuous process, retaining the terminal value even when it is a jump. -/
theorem measure_rightContinuousTwoExcursions_le_mul
    {Time Ω E : Type*} [LinearOrder Time] [TopologicalSpace Time]
    [OrderTopology Time] [OrderBot Time] [OrderTop Time]
    [DenselyOrdered Time] [FirstCountableTopology Time] [TopologicalSpace.SeparableSpace Time]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : Time → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {a : ℝ} {p q : ℝ≥0∞}
    (hfirst : P {ω | ∃ t, a < ‖X t ω - X ⊥ ω‖} ≤ p)
    (hfuture : ∀ t, P {ω | ∃ u, t ≤ u ∧ a < ‖X u ω - X t ω‖} ≤ q) :
    P {ω | ∃ i j k v : Time, i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} ≤ p * q := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Time
  let s := insert ⊤ D
  have hsd : Dense s := hDd.mono (subset_insert _ _)
  have heq : {ω | ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, ∃ v ∈ s,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} =ᵐ[P]
      {ω | ∃ i j k v : Time, i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
        2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} := by
    filter_upwards [hright] with ω hω
    constructor
    · rintro ⟨i, _, j, _, k, _, v, _, hrest⟩
      exact ⟨i, j, k, v, hrest⟩
    · rintro ⟨i, j, k, v, hij, hjk, hkv, h1, h2⟩
      let t : Fin 4 → Time := ![i, j, k, v]
      have ht : Monotone t := by
        apply Fin.monotone_iff_le_succ.2
        intro z
        fin_cases z <;> simp [t, hij, hjk, hkv]
      obtain ⟨u, humono, huD, _, _, huval⟩ :=
        BranchProc.IsRightContinuous.exists_monotone_dense_approximation (hpath := hω) hsd (mem_insert _ _) t ht
      have hlim1 : Tendsto (fun n => ‖X (u n 1) ω - X (u n 0) ω‖)
          atTop (𝓝 ‖X j ω - X i ω‖) := by
        simpa [t] using ((huval 1).sub (huval 0)).norm
      have hlim2 : Tendsto (fun n => ‖X (u n 3) ω - X (u n 2) ω‖)
          atTop (𝓝 ‖X v ω - X k ω‖) := by
        simpa [t] using ((huval 3).sub (huval 2)).norm
      obtain ⟨n, hn1, hn2⟩ := ((hlim1.eventually (Ioi_mem_nhds h1)).and
        (hlim2.eventually (Ioi_mem_nhds h2))).exists
      exact ⟨u n 0, huD n 0, u n 1, huD n 1, u n 2, huD n 2, u n 3, huD n 3,
        humono n (by decide), humono n (by decide), humono n (by decide), hn1, hn2⟩
  rw [← measure_congr heq]
  apply BranchProc.ProbabilityTheory.HasIndepIncrements.measure_countableTwoExcursions_le_mul (h := h) hmeas ⊥ ⊤ s (hDc.insert ⊤)
    (fun _ _ => ⟨bot_le, le_top⟩)
  · exact (measure_mono (by rintro ω ⟨t, _, ht⟩; exact ⟨t, ht⟩)).trans hfirst
  · intro t _
    exact (measure_mono (by rintro ω ⟨u, _, htu, hu⟩; exact ⟨u, htu, hu⟩)).trans (hfuture t)

/-- Two-excursion bounds on a closed deterministic time interval, including
both endpoints. Only its deterministic ordering is required. -/
theorem measure_intervalTwoExcursions_le_mul
    {Time Ω E : Type*} [LinearOrder Time] [TopologicalSpace Time]
    [OrderTopology Time] [DenselyOrdered Time] [SecondCountableTopology Time]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : Time → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (start finish : Time) (horder : start ≤ finish)
    {a : ℝ} {p q : ℝ≥0∞}
    (hfirst : P {ω | ∃ t ∈ Icc start finish, a < ‖X t ω - X start ω‖} ≤ p)
    (hfuture : ∀ t ∈ Icc start finish,
      P {ω | ∃ u ∈ Icc t finish, a < ‖X u ω - X t ω‖} ≤ q) :
    P {ω | ∃ i ∈ Icc start finish, ∃ j ∈ Icc start finish,
      ∃ k ∈ Icc start finish, ∃ v ∈ Icc start finish,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} ≤ p * q := by
  let : Fact (start ≤ finish) := ⟨horder⟩
  have hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t : Icc start finish => X t ω) := by
    filter_upwards [hright] with ω hω
    exact BranchProc.IsRightContinuous.comp_monotone_continuous (hf := hω) (fun _ _ h => h) continuous_subtype_val
  have hb := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_rightContinuousTwoExcursions_le_mul (h := (BranchProc.ProbabilityTheory.HasIndepIncrements.comp_time (hX := h) (Subtype.val : Icc start finish → Time)
    (fun _ _ h => h)))
    (fun t => hmeas t) hc (a := a) (p := p) (q := q)
    (by simpa only [Icc.coe_bot, Subtype.exists, exists_prop] using hfirst)
    (fun t => (measure_mono (by
      rintro ω ⟨u, htu, hu⟩
      exact ⟨u, ⟨htu, u.property.2⟩, hu⟩)).trans (hfuture t t.property))
  simpa only [Subtype.exists, exists_prop, Subtype.mk_le_mk] using hb

end ProbabilityTheory.HasIndepIncrements

end
