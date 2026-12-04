/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Positive terminal probabilities from an integrable limit

## Public declarations

* `BranchProc.ProbabilityTheory.exists_eventually_measure_gt_pos_of_integral_gt`:
  if Y_n converges almost surely to an integrable W and E[W]>a, then
  P(Y_n>a) has a fixed positive lower bound eventually. No independence,
  nonnegativity, integrability of Y_n or uniform integrability is required.

This extracts the elementary probability consequence of a normalized
population limit used in B. Mallein, *N-branching random walk with α-stable
spine*, arXiv:1503.03762v2, Lemma 4.8, p.18. The population convergence
itself is a separate hypothesis, not a conclusion of this lemma.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

theorem exists_eventually_measure_gt_pos_of_integral_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {W : Ω → ℝ} (hW : Integrable W P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (W ω)))
    {a : ℝ} (ha : a < ∫ ω, W ω ∂P) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n in atTop, p ≤ P.real {ω | a < Y n ω} := by
  let A := {ω | a < W ω}
  have hA : P A ≠ 0 := by
    intro hzero
    have hb : ∀ᵐ ω ∂P, W ω ≤ a := by
      rw [ae_iff]
      simpa only [not_le] using hzero
    have hi := integral_mono_ae hW (integrable_const a) hb
    rw [integral_const, probReal_univ, one_smul] at hi
    exact (not_le_of_gt ha) hi
  have hp : 0 < P.real A := ENNReal.toReal_pos hA (measure_ne_top _ _)
  let B (k : ℕ) := {ω | ∀ n ≥ k, a < Y n ω}
  have hB : Monotone B := fun _ _ h _ hw n hn => hw n (h.trans hn)
  have hsub : A ≤ᵐ[P] ⋃ k, B k := by
    filter_upwards [hlim] with ω hw
    intro ha
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hw.eventually (lt_mem_nhds ha))
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hmeasure : P.real A ≤ P.real (⋃ k, B k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hcont : Tendsto (fun k => P.real (B k)) atTop (𝓝 (P.real (⋃ k, B k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop hB)
  refine ⟨P.real A / 2, by positivity, ?_⟩
  filter_upwards [hcont.eventually (lt_mem_nhds
    (show P.real A / 2 < P.real (⋃ k, B k) by linarith))] with n hn
  exact hn.le.trans (measureReal_mono fun ω hw => hw n le_rfl)

end BranchProc.ProbabilityTheory
