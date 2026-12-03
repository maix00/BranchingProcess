/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.Basic
public import BranchProc.Probability.Process.IndepIncrements.Regularity

namespace BranchProc

/-!
# Lévy processes from right-continuous sample paths

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.of_rightContinuous`: zero initial value,
  stationary independent increments and a.e. right-continuous paths give the
  existing `IsLevyProcess` object on a complete normed additive commutative
  group. No moment or separately assumed left limits are needed. Coordinate
  a.e. measurability follows from the stationary increment laws and zero start.

This applies in particular to the right-continuous real process in
A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5, pp. 764--765 (1974), English translation DOI:10.1137/1119081. The original
process itself is a.e. càdlàg, hence supplies its own càdlàg modification; no
martingale/quasimartingale regularization requiring integrable coordinates is used.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Right continuity suffices under stationary independent increments. This
constructs the existing Lévy predicate without changing the underlying process. -/
theorem of_rightContinuous
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (hstart : ∀ᵐ ω ∂P, X 0 ω = 0) (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) : IsLevyProcess X P := by
  have hm (t : ℝ≥0) : AEMeasurable (X t) P :=
    (hs 0 t).aemeasurable_snd.congr (hstart.mono fun ω hω => by simp [hω])
  exact ⟨hstart, h, hs, BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_rightContinuous (h := h) hs hm hright⟩

end ProbabilityTheory.IsLevyProcess

end
