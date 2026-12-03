/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.AboveStart.FirstWindow.Shift.Centered
public import BranchProc.Probability.Process.Brownian.AboveStart.FirstWindow.Shift.Basic
import all BranchProc.Probability.Process.Brownian.AboveStart.FirstWindow.Lemmas.CutoffBoundary

namespace BranchProc

/-!
# Brownian continuity of centered first-window paths

## Public declarations

The public theorems in this file are:

- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_centeredFirstWindowShift`:
  $f\mapsto(t\mapsto f(T(f)+t)-f(T(f)))$ is continuous at almost every
  Brownian path.
- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_centeredFirstWindowShiftUpTo`:
  the same assertion for $T^s$ at each finite $s$.

The continuity argument follows Erwin Bolthausen,
*On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Lemmas 2.4 and 2.5, Ann. Probab. 4(3) (1976), 480--485,
DOI 10.1214/aop/1176996098. The subtraction of the value at $T^s$
matches the centered block $Z_k$ of Lemma 3.1 and the limit path
stated on p. 484.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.Filter
open scoped _root_.NNReal _root_.Topology

/-- The centered first-window path map is almost surely continuous
under Brownian path law. -/
theorem IsBrownianReal.ae_continuousAt_centeredFirstWindowShift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u)) :
    ∀ᵐ ω ∂P, ContinuousAt centeredFirstWindowShift
      (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  have hfiniteMeas : MeasurableSet
      {ω | firstNonnegativeWindowStart (pathB ω) ≠ ⊤} := by
    exact (measurable_firstNonnegativeWindowStart.comp
      (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable))
        (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hfinite : ∀ᵐ ω ∂P,
      firstNonnegativeWindowStart (pathB ω) ≠ ⊤ :=
    (mem_ae_iff_prob_eq_one hfiniteMeas).mpr
      (BranchProc.ProbabilityTheory.IsBrownianReal.measure_firstNonnegativeWindowStart_ne_top_eq_one (hB := hB) hBmeasurable)
  filter_upwards [hfinite,
    BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_firstNonnegativeWindowStart (hB := hB) hBmeasurable]
    with ω hω hcont
  exact continuousAt_centeredFirstWindowShift_of_finite
    (pathB ω) hω hcont

/-- The centered finite-horizon first-window path map is almost surely
continuous under Brownian path law for every fixed finite horizon. -/
theorem IsBrownianReal.ae_continuousAt_centeredFirstWindowShiftUpTo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ContinuousAt
      (fun f => centeredFirstWindowShiftUpTo f s)
      (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  rcases lt_trichotomy s 1 with hs | hs | hs
  · have hconst : (fun f : C(ℝ≥0, ℝ) =>
        centeredFirstWindowShiftUpTo f s) =
        fun _ => (⟨fun _ => -1, continuous_const⟩ : C(ℝ≥0, ℝ)) := by
      funext f
      simp [centeredFirstWindowShiftUpTo,
        firstNonnegativeWindowStartUpTo_eq_top_of_lt_one f hs]
    exact Filter.Eventually.of_forall fun ω => by
      rw [hconst]
      exact continuousAt_const
  · subst s
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_firstNonnegativeWindowStart (hB := hB)
      hBmeasurable,
      BranchProc.ProbabilityTheory.IsBrownianReal.ae_firstNonnegativeWindowStart_ne_zero (hB := hB) hBmeasurable]
      with ω hcont hcut
    have hpositive : (0 : WithTop ℝ≥0) <
        firstNonnegativeWindowStart (pathB ω) :=
      lt_of_le_of_ne bot_le (Ne.symm hcut)
    exact continuousAt_centeredFirstWindowShiftUpTo_of_cutoff_lt
      (pathB ω) (by norm_num) (by simpa using hpositive) hcont
  · have hnoBoundary : ∀ᵐ ω ∂P,
        firstNonnegativeWindowStartUpTo (pathB ω) s ≠ s - 1 := by
      apply ae_iff.mpr
      simpa only [not_not] using
        BranchProc.ProbabilityTheory.IsBrownianReal.measure_firstNonnegativeWindowStartUpTo_eq_last (hB := hB)
          hBmeasurable hs
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_firstNonnegativeWindowStart (hB := hB)
      hBmeasurable, hnoBoundary] with ω hcont hboundary
    have hcut : firstNonnegativeWindowStart (pathB ω) ≠
        (s - 1 : WithTop ℝ≥0) := by
      intro heq
      have hsum : s - 1 + 1 = s := tsub_add_cancel_of_le hs.le
      have hfirst := firstNonnegativeWindowStartUpTo_eq_first_of_le
        (pathB ω) heq hsum.le
      exact hboundary (by simpa [WithTop.coe_sub] using hfirst)
    rcases lt_or_gt_of_ne hcut with hlt | hgt
    · have hfirst := firstNonnegativeWindowStartUpTo_eq_first_of_lt_cutoff
        (pathB ω) hs.le hlt
      have hfinite : firstNonnegativeWindowStartUpTo (pathB ω) s ≠ ⊤ := by
        rw [hfirst]
        exact (hlt.trans (WithTop.coe_lt_top (s - 1))).ne
      have hcontUp := continuousAt_firstNonnegativeWindowStartUpTo_of_ne_cutoff
        (pathB ω) hs.le hcont hcut
      exact continuousAt_centeredFirstWindowShiftUpTo_of_finite
        (pathB ω) s hfinite hcontUp
    · exact continuousAt_centeredFirstWindowShiftUpTo_of_cutoff_lt
        (pathB ω) hs.le hgt hcont

end ProbabilityTheory

end
