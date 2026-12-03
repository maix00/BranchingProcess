/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Sequence.IID.Basic
public import BranchProc.MeasureTheory.Integral.Moments.TailSum
public import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

namespace BranchProc

/-!
# Repeated large values under infinite positive moments

## Public declarations

* `BranchProc.ProbabilityTheory.HasLaw.ae_frequently_mul_nat_lt_of_infinite_positiveMoment`:
  if the full observed law is iid with infinite positive first moment, then
  `c n < X_n` infinitely often almost surely for every fixed `c>0`.

This is the second Borel–Cantelli input in Russell Lyons, *A Simple Path to
Biggins' Martingale Convergence for Branching Random Walk* (1997), corrected
20 April 2012, p. 4 following (7), https://rdlyons.pages.iu.edu/pdf/biggins3.pdf.
Applied to log-positive family weights it gives repeated superexponential
excursions. Independence comes from the complete native product law, not an
extra hypothesis on the realization. Only native Borel–Cantelli is used.
-/

@[expose] public section
namespace ProbabilityTheory.HasLaw
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasLaw
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Infinite positive first moment forces infinitely many exceedances of any
positive linear threshold for an observed iid sequence. -/
theorem ae_frequently_mul_nat_lt_of_infinite_positiveMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (iidSequenceLaw ν) P)
    (hi : (∫⁻ x, ENNReal.ofReal x ∂ν) = ∞) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, ∃ᶠ (n : ℕ) in atTop, c * (n : ℝ) < X ω n := by
  let A (n : ℕ) : Set (ℕ → ℝ) := {ξ | c * (n : ℝ) < ξ n}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (measurable_pi_apply n)
  have hindep : iIndepSet A (iidSequenceLaw ν) := by
    apply (iIndepSet_iff_meas_biInter hA).mpr
    intro s
    exact (iidSequenceLaw_independent ν).measure_inter_preimage_eq_mul s
      (sets := fun n => Set.Ioi (c * (n : ℝ))) (fun _ _ => measurableSet_Ioi)
  have htail : (∑' n, iidSequenceLaw ν (A n)) = ∞ := by
    have he (n : ℕ) : iidSequenceLaw ν (A n) = ν (Set.Ioi (c * (n : ℝ))) := by
      calc
        _ = ((iidSequenceLaw ν).map (fun ξ : ℕ → ℝ => ξ n)) (Set.Ioi (c * (n : ℝ))) :=
          (Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi).symm
        _ = _ := by rw [iidSequenceLaw_map_apply]
    simp_rw [he]
    exact tsum_tail_eq_top_of_lintegral_eq_top ν measurable_id hi hc
  have hlim : (iidSequenceLaw ν) (limsup A atTop) = 1 :=
    measure_limsup_eq_one hA hindep htail
  have hh : ∀ᵐ ξ ∂iidSequenceLaw ν, ξ ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hA)).mpr hlim
  have hf : ∀ᵐ ξ ∂iidSequenceLaw ν, ∃ᶠ (n : ℕ) in atTop, c * (n : ℝ) < ξ n :=
    hh.mono (fun ξ hξ => mem_limsup_iff_frequently_mem.mp hξ)
  rw [← hX.map_eq] at hf
  exact ae_of_ae_map hX.aemeasurable hf

end ProbabilityTheory.HasLaw
