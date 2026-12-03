/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.Windows
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.TwoExcursions

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

/-!
Ordered approximation must allow coincident middle times and the terminal
endpoint. The interval bound must allow zero duration and a state space with
no vector-space or completeness structure. The terminal-jump example records
why a dense observation set cannot silently discard the final coordinate.
-/

example {E : Type*} [TopologicalSpace E] {f : unitInterval → E} (hf : IsRightContinuous f)
    {D : Set unitInterval} (hD : Dense D) (hDt : ⊤ ∈ D) (t : unitInterval) :
    ∃ u : ℕ → Fin 4 → unitInterval,
      (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ D) ∧
      (∀ n, u n 3 = ⊤) ∧
      Tendsto (fun n => f (u n 1)) atTop (𝓝 (f t)) ∧
      Tendsto (fun n => f (u n 2)) atTop (𝓝 (f t)) := by
  let times : Fin 4 → unitInterval := ![⊥, t, t, ⊤]
  have ht : Monotone times := by
    apply Fin.monotone_iff_le_succ.2
    intro i
    fin_cases i <;> simp [times]
  obtain ⟨u, hu, huD, hule, _, hval⟩ := BranchProc.IsRightContinuous.exists_monotone_dense_approximation (hpath := hf) hD hDt times ht
  refine ⟨u, hu, huD, ?_, ?_, ?_⟩
  · intro n
    apply top_unique
    exact hule n 3
  · simpa [times] using hval 1
  · simpa [times] using hval 2

example {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} (h : HasIndepIncrements X P)
    (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (s : ℝ≥0) :
    P {ω | ∃ i ∈ Icc s s, ∃ j ∈ Icc s s, ∃ k ∈ Icc s s, ∃ v ∈ Icc s s,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * (1 : ℝ) < ‖X j ω - X i ω‖ ∧ 2 * (1 : ℝ) < ‖X v ω - X k ω‖} ≤ 0 := by
  have hb := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalTwoExcursions_le_mul (h := h) hm hc s s le_rfl
    (a := 1) (p := 0) (q := 0) (by norm_num) (by
      intro t ht
      have heq : t = s := le_antisymm ht.2 ht.1
      subst t
      norm_num)
  simpa only [mul_zero] using hb

example : ∃ f : unitInterval → ℝ, IsCadlag f ∧
    (∀ t < ⊤, f t ≤ 2) ∧
    (∃ i j k v : unitInterval, i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      1 < ‖f j - f i‖ ∧ 1 < ‖f v - f k‖) := by
  let f : unitInterval → ℝ := fun t => if t = ⊤ then 4 else 2 * (t : ℝ)
  have hcad : IsCadlag f := by
    have h0 : IsCadlag (fun t : unitInterval => 2 * (t : ℝ)) :=
      (continuous_const.mul continuous_subtype_val).isCadlag
    simpa only [f, Function.update, eq_comm] using BranchProc.IsCadlag.updateTop (hf := h0) (4 : ℝ)
  let t : unitInterval := ⟨3 / 4, by norm_num⟩
  have ht : t ≠ ⊤ := by
    intro h
    have := congrArg (fun x : unitInterval => (x : ℝ)) h
    norm_num [t] at this
  refine ⟨f, hcad, ?_, ⊥, t, t, ⊤, bot_le, le_rfl, le_top, ?_, ?_⟩
  · intro t ht
    simp only [f, ite_eq_right (ne_of_lt ht)]
    linarith [t.property.2]
  · norm_num [f, ht, t]
  · norm_num [f, ht, t]

#print axioms BranchProc.IsRightContinuous.exists_monotone_dense_approximation
#print axioms BranchProc.ProbabilityTheory.measure_twoExcursions_le_mul_of_indep_paths
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_finiteTwoExcursions_le_mul
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_countableTwoExcursions_le_mul
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_rightContinuousTwoExcursions_le_mul
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalTwoExcursions_le_mul
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_not_hasDoubleExcursionBound_le_of_windowCover
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_noOscillationPartition_le_of_windowCover
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortTwoExcursions_constants_of_attraction
