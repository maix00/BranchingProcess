module
public import BranchProc.Probability.MeasureTheory.Convergence.PositiveTail

open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

-- No measurability/integrability of the approximating sequence is an input;
-- convergence on a full-measure set and an integrable terminal mean suffice.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (W : Ω → ℝ) (hW : Integrable W P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (W ω)))
    (a : ℝ) (ha : a < ∫ ω, W ω ∂P) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n in atTop, p ≤ P.real {ω | a < Y n ω} :=
  BranchProc.ProbabilityTheory.exists_eventually_measure_gt_pos_of_integral_gt hW hlim ha

#print axioms BranchProc.ProbabilityTheory.exists_eventually_measure_gt_pos_of_integral_gt
