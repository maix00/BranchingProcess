/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.Maximal.RightContinuous
public import BranchProc.Probability.Process.Path.Scaling.Cadlag

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/-!
The maximum inequalities must not acquire a probability, stationary-increment,
zero-start or moment assumption. The physical interval entry includes zero
duration. The pathwise scaling test permits nonmeasurable, non-stopping
observation times and a random bound; it asserts no random-time increment law.
The terminal-jump path checks why the dense observation set must include `⊤`.
-/

example : ∃ f : unitInterval → ℝ, IsCadlag f ∧
    (∀ t < ⊤, f t = 0) ∧ (∃ t, 1 < |f t|) := by
  classical
  refine ⟨fun t => if t = ⊤ then 2 else 0,
    BranchProc.IsCadlag.updateTop (hf := (continuous_const.isCadlag)) 2, ?_, ?_⟩
  · intro t ht
    simp [ne_of_lt ht]
  · exact ⟨⊤, by norm_num⟩

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (a b : ℝ) (q : ℝ≥0∞) :
    q * P {ω | ∃ _i : Fin 0, a + b < ‖(fun _ : Ω => (0 : ℝ)) ω‖} ≤
      P {ω | a < ‖Z ω‖} := by
  exact measure_finiteMaximum_mul_le_of_indep_past
    (Y := fun _ _ => (0 : ℝ)) (fun i => Fin.elim0 i) hZ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (start : ℝ≥0) {a b : ℝ} {q : ℝ≥0∞}
    (hgood : q ≤ P {ω | |X start ω - X start ω| ≤ b}) :
    q * P {ω | a + b < |X start ω - X start ω|} ≤
      P {ω | a < |X start ω - X start ω|} := by
  have hz := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_mul_le (h := h) hmeas hright start 0
    (a := a) (b := b) (q := q) (by simpa using hgood)
  simpa using hz

-- Neither a vector-space structure nor separability/completeness of the state
-- space, nor a separate measurable-addition instance, is required.
example {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (start length : ℝ≥0) {a b : ℝ} {q : ℝ≥0∞}
    (hgood : ∀ t ∈ Icc start (start + length),
      q ≤ P {ω | ‖X (start + length) ω - X t ω‖ ≤ b}) :
    q * P {ω | ∃ t ∈ Icc start (start + length), a + b < ‖X t ω - X start ω‖} ≤
      P {ω | a < ‖X (start + length) ω - X start ω‖} :=
  BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_mul_le (h := h) hmeas hright start length hgood

example {ι : Type*} (P : Measure ℝ) {l : Filter ι}
    (times : ι → ℝ → ℝ≥0)
    (htimes : ∀ᵐ ω ∂P, ∃ T : ℝ≥0, ∀ᶠ i in l, times i ω ≤ T)
    (factors : ι → ℝ) (hfactors : Tendsto factors l (nhds 0)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i => factors i * (ω + (times i ω : ℝ) * ω)) l (nhds 0) := by
  exact Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_random_times
    (X := fun t ω => ω + (t : ℝ) * ω)
    (Eventually.of_forall fun _ =>
      (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).isCadlag)
    htimes hfactors

#print axioms BranchProc.ProbabilityTheory.measure_finiteMaximum_mul_le_of_indep_past
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_finiteMaximum_mul_le
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_countableMaximum_mul_le
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_rightContinuousMaximum_mul_le
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_mul_le
#print axioms BranchProc.ProbabilityTheory.Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_random_times
