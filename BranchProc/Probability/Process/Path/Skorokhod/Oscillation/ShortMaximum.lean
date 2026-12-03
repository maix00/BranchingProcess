/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.UniformWindows
public import BranchProc.Probability.Process.Path.Representation.Cadlag

namespace BranchProc

/-!
# Partition estimates for canonical independent-increment path laws

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.pathLaw_partitionFailure_le_of_shortMaximum`:
  for an a.e. càdlàg real process with independent increments, a uniform
  maximum bound `b` on intervals of length `2/m` at threshold `a>0` implies
  that its canonical path law has partition failure probability at most
  `(m+1)b²+2b`, for gap `1/(32m)` and tolerance `12a`.

The rational-coordinate path realization is the existing `Cadlag.pathMap`;
its a.e. equality with the process transports both independence and the
uncountable maximum events. No second realization or path law is defined.
The deterministic window and endpoint estimates are reused from
`measure_partitionFailure_le_of_shortMaximum`.
-/

@[expose] public section

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- Transfer the actual short-maximum estimate to the canonical càdlàg path
law, retaining its full independent-increment and endpoint information. -/
theorem pathLaw_partitionFailure_le_of_shortMaximum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : unitInterval → Ω → ℝ} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) {b : ℝ≥0∞}
    (hmax : ∀ l r : unitInterval, l ≤ r → (r : ℝ) - l ≤ 2 / m →
      P {ω | ∃ t ∈ Icc l r, a < ‖X t ω - X l ω‖} ≤ b) :
    Process.Path.Cadlag.pathLaw P X hmeas
      (Skorokhod.admitsOscillationPartition (E := ℝ) (1 / (32 * m)) (12 * a))ᶜ ≤
        (m + 1 : ℕ) * b ^ 2 + 2 * b := by
  let path := Process.Path.Cadlag.pathMap X
  have heq (t : unitInterval) : (fun ω => path ω t) =ᵐ[P] X t :=
    Process.Path.Cadlag.pathMap_ae_eval_eq X hcadlag t
  have hpath : HasIndepIncrements (fun t ω => path ω t) P := by
    intro n t ht
    apply (h n t ht).congr
    intro i
    exact ((heq (t i.succ)).sub (heq (t i.castSucc))).symm
  have hbound := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_partitionFailure_le_of_shortMaximum (h := hpath) path
    (fun t => (hmeas t).congr (heq t).symm) m hm ha (b := b) (by
      intro l r hlr hlength
      have hevent : {ω | ∃ t ∈ Icc l r, a < ‖path ω t - path ω l‖} =ᵐ[P]
          {ω | ∃ t ∈ Icc l r, a < ‖X t ω - X l ω‖} := by
        filter_upwards [hcadlag] with ω hω
        have hpathEq := Process.Path.Cadlag.pathMap_eq_of_cadlag X ω hω
        change (_ ↔ _)
        simp only [path, hpathEq, CadlagPath.coe_mk]
      rw [measure_congr hevent]
      exact hmax l r hlr hlength)
  rw [Process.Path.Cadlag.pathLaw, Measure.map_apply_of_aemeasurable
    (Process.Path.Cadlag.aemeasurable_pathMap X hmeas)
    (Skorokhod.measurableSet_admitsOscillationPartition _ _).compl]
  exact hbound

end ProbabilityTheory.HasIndepIncrements

end
