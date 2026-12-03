/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import BranchProc.Probability.Process.Levy.Basic

namespace BranchProc

/-!
# Brownian motion as a Lévy process

## Public declarations

- `BranchProc.ProbabilityTheory.IsBrownianReal.isLevyProcess`: every real Brownian
  motion $B$ under a probability measure $P$ satisfies
  $\mathrm{IsLevyProcess}(B,P)$.

This is the adapter from Mathlib's Brownian-motion interface to the local
Lévy-process interface; stable-process specializations are developed in
`Probability.Process.Stable`.
-/

open _root_.MeasureTheory
open scoped _root_.NNReal

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A Brownian motion is a Lévy process: its increments are stationary and
independent, it starts at zero, and its paths are càdlàg almost surely. -/
theorem IsBrownianReal.isLevyProcess
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) : IsLevyProcess B P := by
  let hpre := hB.toIsPreBrownianReal
  refine ⟨hpre.eval_zero_ae_eq_zero, hpre.hasIndepIncrements, ?_, ?_⟩
  · intro s t
    have hfirst : HasLaw (fun ω => B (s + t) ω - B s ω)
        (gaussianReal 0 t) P := by
      have h := hpre.hasLaw_sub (s + t) s
      change HasLaw (B (s + t) - B s)
        (gaussianReal 0 (nndist ((s + t : ℝ≥0) : ℝ) (s : ℝ))) P at h
      have hle : s ≤ s + t := by simp
      have hdist : nndist ((s + t : ℝ≥0) : ℝ) (s : ℝ) = t := by
        apply NNReal.eq
        rw [Real.nndist_eq, Real.coe_nnabs, abs_of_nonneg
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
        push_cast
        ring
      rw [hdist] at h
      exact h
    have hsecond : HasLaw (fun ω => B t ω - B 0 ω)
        (gaussianReal 0 t) P := by
      have h := hpre.hasLaw_sub t 0
      change HasLaw (fun ω => B t ω - B 0 ω)
        (gaussianReal 0 (nndist (t : ℝ) (0 : ℝ))) P at h
      simpa using h
    exact hfirst.identDistrib hsecond
  · filter_upwards [hB.cont] with ω hω
    exact hω.isCadlag

end ProbabilityTheory
