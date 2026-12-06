/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
public import BranchProc.Probability.Distributions.Moments.Real
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Conditioned.Transition.Event
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Robust.Event
public import BranchProc.Probability.Sequence.IID.Basic

import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.FiniteVariance.InteriorDiffusive
import BranchProc.Analysis.Asymptotics.Scale.Block.FixedOffset
import BranchProc.Probability.Distributions.Moments.Signs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Robust.Lemmas.Edge.Probability

namespace BranchProc
/-!
# Power lower bound for the robust entrance event

## Public declarations

The public theorem in this file is:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance.exists_eventually_robustTransitionProbability_ge_power_of_transitionBounds`:
  if the forward and reflected nonnegative-transition events at
  $\lfloor a_n^2\rfloor-m$ each have an eventual lower bound of the form
  $C_\pm a_n^{-1-\alpha}$ for every fixed $m$, where $a_n\to\infty$ and
  $\alpha>0$, then the robust moving entrance event has an eventual lower
  bound $C a_n^{-1-\alpha}$ uniformly for starting points in $[0,a_n]$.

This is the final minimum-of-three-intervals step in Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*
(master's thesis, Fudan University, 2026), Appendix A.2, Lemma A.7, used in
the proof of Chapter 3, Lemma 3.5. `FunctionalLimit/Conditioned/Transition/DiffusiveLower.lean`
supplies the inverse-square transition bound from the conditioned
Brownian-meander limit and the cyclic-rotation survival inequality.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.Topology

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Entrance
open _root_.ProbabilityTheory

/-- The diffusive interior event is contained in the robust moving transition
event once the drift displacement is small compared with the width. -/
private lemma finiteInteriorEvent_subset_robustMovingTransitionEvent
    {n : ℕ} {width drift start : ℝ}
    (hwidth : 0 < width) (hdrift : 0 ≤ drift)
    (hn : (n : ℝ) ≤ width ^ 2)
    (hlarge : 60 * drift ≤ width) :
    FiniteVariance.finiteInteriorEvent n width drift start ⊆
      robustMovingTransitionEvent n width drift start := by
  intro increment hinc
  have hsq : 0 < width ^ 2 := sq_pos_of_pos hwidth
  have hmove : increment ∈ movingCorridorEvent n width drift start := by
    unfold movingCorridorEvent
    intro k
    have hkNat : k.val + 1 ≤ n := Nat.succ_le_of_lt k.isLt
    have hk : (((k.val + 1 : ℕ) : ℝ)) ≤ width ^ 2 :=
      (Nat.cast_le.mpr hkNat).trans hn
    have hshiftNonneg :
        0 ≤ drift * ((k.val + 1 : ℕ) : ℝ) / width ^ 2 :=
      div_nonneg (mul_nonneg hdrift (Nat.cast_nonneg _)) hsq.le
    have hshiftLe :
        drift * ((k.val + 1 : ℕ) : ℝ) / width ^ 2 ≤ drift := by
      apply (div_le_iff₀ hsq).2
      exact mul_le_mul_of_nonneg_left hk hdrift
    have hgrid := hinc.1 k
    exact ⟨hshiftLe.trans hgrid.1,
      hgrid.2.trans (le_add_of_nonneg_right hshiftNonneg)⟩
  have hshift : drift * (n : ℝ) / width ^ 2 ≤ drift := by
    exact (div_le_iff₀ hsq).2
      (mul_le_mul_of_nonneg_left hn hdrift)
  have hshiftNonneg : 0 ≤ drift * (n : ℝ) / width ^ 2 := by positivity
  refine ⟨hmove, ?_⟩
  exact ⟨by nlinarith [hinc.2.1, hshift, hlarge],
    by nlinarith [hinc.2.2, hshiftNonneg, hwidth]⟩

/-- Middle starting points reach the robust window with probability
bounded below uniformly at sufficiently large diffusive widths. -/
private lemma eventually_middleRobustTransitionProbability_pos
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {sigma : ℝ}
    (hν : IsCenteredSecondMoment ν (sigma ^ 2)) (hsigma : 0 < sigma)
    {width : ℕ → ℝ} (hwidth : Tendsto width atTop atTop)
    {drift : ℝ} (hdrift : 0 ≤ drift) :
    ∃ q : ℝ≥0∞, 0 < q ∧ ∀ᶠ n : ℕ in atTop,
      ∀ start ∈ Set.Icc (width n / 12) (11 / 12 * width n),
        q ≤ iidSequenceLaw ν
          (robustMovingTransitionEvent
            (Asymptotics.floorBlockLength (fun k => width k ^ 2) n)
            (width n) drift start) := by
  obtain ⟨q, hq, hmiddle⟩ :=
    FiniteVariance.eventually_diffusiveInteriorProbability_pos_uniform_of_centeredSecondMoment
      hν hsigma hwidth drift
  refine ⟨q, hq, ?_⟩
  have hwidthPos : ∀ᶠ n : ℕ in atTop, 0 < width n :=
    hwidth.eventually (eventually_gt_atTop 0)
  have hwidthLarge : ∀ᶠ n : ℕ in atTop, 60 * drift ≤ width n := by
    filter_upwards [hwidth.eventually
      (eventually_ge_atTop (60 * drift))] with n hn
    exact hn
  filter_upwards [hmiddle, hwidthPos, hwidthLarge] with n hn hw hl
  intro start hs
  have hfloor :
      ((Asymptotics.floorBlockLength (fun k => width k ^ 2) n : ℕ) : ℝ) ≤
        width n ^ 2 := Nat.floor_le (sq_nonneg _)
  exact (hn start hs).trans (measure_mono
    (finiteInteriorEvent_subset_robustMovingTransitionEvent
      hw hdrift hfloor hl))

/-- Positive-mass increment windows and fixed prefix lengths on both edges
of the entrance corridor. -/
private lemma exists_positive_mass_prefixes
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {sigma : ℝ} (hν : IsCenteredSecondMoment ν (sigma ^ 2))
    (hsigma : 0 < sigma) (drift : ℝ) :
    ∃ aPlus bPlus aMinus bMinus : ℝ, ∃ mPlus mMinus : ℕ,
      0 < aPlus ∧ aPlus < bPlus ∧
      0 < ν (Set.Icc aPlus bPlus) ∧
      0 < aMinus ∧ aMinus < bMinus ∧
      0 < (ν.map fun x : ℝ => -x) (Set.Icc aMinus bMinus) ∧
      drift + 1 < (mPlus : ℝ) * aPlus ∧
      drift + 1 < (mMinus : ℝ) * aMinus := by
  obtain ⟨aPlus, bPlus, haPlus, habPlus, hpPlus⟩ :=
    hν.exists_pos_Icc_measure_pos hsigma
  obtain ⟨aMinus, bMinus, haMinus, habMinus, hpMinus⟩ :=
    hν.exists_reflected_pos_Icc_measure_pos hsigma
  obtain ⟨mPlus, hmPlus⟩ := exists_nat_gt ((drift + 1) / aPlus)
  obtain ⟨mMinus, hmMinus⟩ := exists_nat_gt ((drift + 1) / aMinus)
  refine ⟨aPlus, bPlus, aMinus, bMinus, mPlus, mMinus,
    haPlus, habPlus, hpPlus, haMinus, habMinus, hpMinus, ?_, ?_⟩
  · exact (div_lt_iff₀ haPlus).mp hmPlus
  · exact (div_lt_iff₀ haMinus).mp hmMinus

/-- The fixed prefix lengths and bounded increment windows fit into a
diffusive corridor as its width tends to infinity. -/
private lemma eventually_prefix_geometry
    {width : ℕ → ℝ} (hwidth : Tendsto width atTop atTop)
    {drift aPlus bPlus bMinus : ℝ}
    (haPlus : 0 < aPlus) (mPlus mMinus : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      0 < width n ∧
      12 * drift ≤ width n ∧
      12 * (mPlus : ℝ) * bPlus ≤ width n ∧
      24 * (mMinus : ℝ) * bMinus ≤ width n ∧
      24 * drift ≤ width n ∧
      drift ≤ aPlus * width n ^ 2 ∧
      mPlus ≤ Asymptotics.floorBlockLength (fun k => width k ^ 2) n ∧
      mMinus ≤ Asymptotics.floorBlockLength (fun k => width k ^ 2) n := by
  have hsq : Tendsto (fun n => width n ^ 2) atTop atTop := by
    have hmul := hwidth.atTop_mul_atTop₀ hwidth
    simpa [pow_two] using hmul
  have hlength : Tendsto
      (Asymptotics.floorBlockLength (fun k => width k ^ 2))
      atTop atTop :=
    Asymptotics.tendsto_floorBlockLength_atTop hsq
  have hlarge := hwidth.eventually
    (eventually_ge_atTop
      (max 1 (max (24 * drift)
        (max (12 * (mPlus : ℝ) * bPlus)
          (max (24 * (mMinus : ℝ) * bMinus) (drift / aPlus))))))
  have hplus := hlength.eventually (eventually_ge_atTop mPlus)
  have hminus := hlength.eventually (eventually_ge_atTop mMinus)
  filter_upwards [hlarge, hplus, hminus] with n hn hnp hnm
  have hwone : 1 ≤ width n := (le_max_left _ _).trans hn
  have hwd : 24 * drift ≤ width n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hwp : 12 * (mPlus : ℝ) * bPlus ≤ width n := by
    calc
      12 * (mPlus : ℝ) * bPlus ≤
          max (12 * (mPlus : ℝ) * bPlus)
            (max (24 * (mMinus : ℝ) * bMinus) (drift / aPlus)) :=
        le_max_left _ _
      _ ≤ width n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hwm : 24 * (mMinus : ℝ) * bMinus ≤ width n := by
    calc
      24 * (mMinus : ℝ) * bMinus ≤
          max (24 * (mMinus : ℝ) * bMinus) (drift / aPlus) :=
        le_max_left _ _
      _ ≤ width n :=
        (le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hratio : drift / aPlus ≤ width n := by
    calc
      drift / aPlus ≤
          max (24 * (mMinus : ℝ) * bMinus) (drift / aPlus) :=
        le_max_right _ _
      _ ≤ width n :=
        (le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hstep : drift ≤ aPlus * width n ^ 2 := by
    have hlinear : drift ≤ aPlus * width n :=
      by simpa [mul_comm] using (div_le_iff₀ haPlus).mp hratio
    have hsqbound : width n ≤ width n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsqbound haPlus.le]
  have h12 : 12 * drift ≤ width n := by
    by_cases hd : 0 ≤ drift <;> linarith
  exact ⟨by linarith, h12, hwp, hwm, hwd, hstep, hnp, hnm⟩

/-- The middle, lower-edge and upper-edge estimates give one bound on the
robust transition event for every allowed start. -/
private lemma measure_robustMovingTransitionEvent_ge_threeRegionMinimum
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {n mPlus NPlus mMinus NMinus : ℕ}
    {width drift aPlus bPlus aMinus bMinus : ℝ}
    (hwidth : 0 < width) (hdrift : 0 ≤ drift)
    (hn : (n : ℝ) ≤ width ^ 2)
    (hplusLength : n = mPlus + NPlus)
    (hminusLength : n = mMinus + NMinus)
    (haPlus : 0 < aPlus) (habPlus : aPlus ≤ bPlus)
    (hplusHeight : drift ≤ (mPlus : ℝ) * aPlus)
    (hplusUpper : 12 * (mPlus : ℝ) * bPlus ≤ width)
    (hplusStep : drift ≤ aPlus * width ^ 2)
    (hplusSmall : 120 * (mPlus : ℝ) * bPlus ≤ 7 * width)
    (haMinus : 0 < aMinus) (habMinus : aMinus ≤ bMinus)
    (hminusUpper : 24 * (mMinus : ℝ) * bMinus ≤ width)
    (hminusDrift : 24 * drift ≤ width)
    (hminusSmall :
      120 * ((mMinus : ℝ) * bMinus + drift) ≤ 5 * width)
    {middleBound : ℝ≥0∞}
    (hmiddle : ∀ start ∈ Set.Icc (width / 12) (11 / 12 * width),
      middleBound ≤ iidSequenceLaw ν
        (robustMovingTransitionEvent n width drift start))
    (start : ℝ) (hstart : start ∈ Set.Icc 0 width) :
    min middleBound
        (min
          ((ν (Set.Icc aPlus bPlus)) ^ mPlus *
            iidSequenceLaw ν
              (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
                NPlus width))
          (((ν.map fun x : ℝ => -x) (Set.Icc aMinus bMinus)) ^ mMinus *
            iidSequenceLaw (ν.map fun x : ℝ => -x)
              (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
                NMinus width))) ≤
      iidSequenceLaw ν (robustMovingTransitionEvent n width drift start) := by
  by_cases hleft : start ≤ width / 12
  · have hbound :=
      measure_robustMovingTransitionEvent_ge_positivePrefix_mul_transition
        (m := mPlus) (N := NPlus) ν hwidth hdrift haPlus habPlus
        ⟨hstart.1, hleft⟩ hplusHeight hplusUpper hplusStep
        (by simpa [← hplusLength] using hn) hplusSmall
    rw [← hplusLength] at hbound
    exact (min_le_right _ _).trans ((min_le_left _ _).trans hbound)
  by_cases hright : 11 / 12 * width ≤ start
  · have hbound :=
      measure_robustMovingTransitionEvent_ge_negativePrefix_mul_reflectedTransition
        (m := mMinus) (N := NMinus) ν hwidth hdrift haMinus habMinus
        ⟨hright, hstart.2⟩ hminusUpper hminusDrift
        (by simpa [← hminusLength] using hn) hminusSmall
    rw [← hminusLength] at hbound
    exact (min_le_right _ _).trans ((min_le_right _ _).trans hbound)
  have hmiddleStart : start ∈ Set.Icc (width / 12) (11 / 12 * width) :=
    ⟨le_of_lt (lt_of_not_ge hleft), le_of_lt (lt_of_not_ge hright)⟩
  exact (min_le_left _ _).trans (hmiddle start hmiddleStart)

/-- The middle Donsker bound and the two meander-transition bounds combine
to give the power lower bound for the robust moving entrance event. -/
lemma exists_eventually_robustTransitionProbability_ge_power_of_transitionBounds
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {sigma : ℝ} (hν : IsCenteredSecondMoment ν (sigma ^ 2))
    (hsigma : 0 < sigma)
    {width : ℕ → ℝ} (hwidth : Tendsto width atTop atTop)
    {drift alpha : ℝ} (hdrift : 0 ≤ drift) (halpha : 0 < alpha)
    (hplus : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C / width n ^ (1 + alpha) ≤
        (iidSequenceLaw ν
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
            (Asymptotics.floorBlockLength (fun k => width k ^ 2) n - m)
            (width n))).toReal)
    (hminus : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C / width n ^ (1 + alpha) ≤
        (iidSequenceLaw (ν.map fun x : ℝ => -x)
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
            (Asymptotics.floorBlockLength (fun k => width k ^ 2) n - m)
            (width n))).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ start ∈ Set.Icc 0 (width n),
        C / width n ^ (1 + alpha) ≤
          (iidSequenceLaw ν
            (robustMovingTransitionEvent
              (Asymptotics.floorBlockLength (fun k => width k ^ 2) n)
              (width n) drift start)).toReal := by
  obtain ⟨aPlus, bPlus, aMinus, bMinus, mPlus, mMinus,
    haPlus, habPlus, hpPlus, haMinus, habMinus, hpMinus,
    hmPlus, hmMinus⟩ :=
    exists_positive_mass_prefixes hν hsigma drift
  obtain ⟨CPlus, hCPlus, hplusEventually⟩ := hplus mPlus
  obtain ⟨CMinus, hCMinus, hminusEventually⟩ := hminus mMinus
  obtain ⟨q, hq, hmiddleEventually⟩ :=
    eventually_middleRobustTransitionProbability_pos
      hν hsigma hwidth hdrift
  let q' : ℝ≥0∞ := min q 1
  have hq' : 0 < q' := lt_min hq (by norm_num)
  have hq'finite : q' ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right q 1) (by simp))
  have hpPlusFinite : ν (Set.Icc aPlus bPlus) ≠ ⊤ := measure_ne_top _ _
  have hpMinusFinite :
      (ν.map fun x : ℝ => -x) (Set.Icc aMinus bMinus) ≠ ⊤ :=
    measure_ne_top _ _
  let pPlus : ℝ≥0∞ := ν (Set.Icc aPlus bPlus)
  let pMinus : ℝ≥0∞ :=
    (ν.map fun x : ℝ => -x) (Set.Icc aMinus bMinus)
  let C : ℝ := min q'.toReal
    (min (pPlus.toReal ^ mPlus * CPlus)
      (pMinus.toReal ^ mMinus * CMinus))
  have hC : 0 < C := by
    dsimp [C]
    apply lt_min
    · exact ENNReal.toReal_pos hq'.ne' hq'finite
    apply lt_min
    · exact mul_pos (pow_pos (ENNReal.toReal_pos hpPlus.ne' hpPlusFinite) _) hCPlus
    · exact mul_pos (pow_pos (ENNReal.toReal_pos hpMinus.ne' hpMinusFinite) _) hCMinus
  refine ⟨C, hC, ?_⟩
  have hgeometry := eventually_prefix_geometry hwidth haPlus mPlus mMinus
    (drift := drift) (bPlus := bPlus) (bMinus := bMinus)
  have hwidthOne : ∀ᶠ n : ℕ in atTop, 1 ≤ width n :=
    hwidth.eventually (eventually_ge_atTop 1)
  have hsmallEventually : ∀ᶠ n : ℕ in atTop,
      max (120 * (mPlus : ℝ) * bPlus)
        (120 * ((mMinus : ℝ) * bMinus + drift)) ≤ width n :=
    hwidth.eventually (eventually_ge_atTop _)
  filter_upwards [hplusEventually, hminusEventually, hmiddleEventually,
    hgeometry, hwidthOne, hsmallEventually] with n hnPlus hnMinus
      hnMiddle hnGeo hnOne hnSmall
  intro start hstart
  let length := Asymptotics.floorBlockLength (fun k => width k ^ 2) n
  have hlengthPlus : length = mPlus + (length - mPlus) := by omega
  have hlengthMinus : length = mMinus + (length - mMinus) := by omega
  have hfloor : (length : ℝ) ≤ width n ^ 2 :=
    Nat.floor_le (sq_nonneg _)
  have hmiddle : ∀ x ∈ Set.Icc (width n / 12) (11 / 12 * width n),
      q' ≤ iidSequenceLaw ν
        (robustMovingTransitionEvent
          length (width n) drift x) := by
    intro x hx
    exact (min_le_left _ _).trans (hnMiddle x hx)
  have hplusSmall :
      120 * (mPlus : ℝ) * bPlus ≤ 7 * width n := by
    have h := (le_max_left _ _).trans hnSmall
    nlinarith [hnGeo.1]
  have hminusSmall :
      120 * ((mMinus : ℝ) * bMinus + drift) ≤ 5 * width n := by
    have h := (le_max_right _ _).trans hnSmall
    nlinarith [hnGeo.1]
  have hthree :=
    measure_robustMovingTransitionEvent_ge_threeRegionMinimum ν
      hnGeo.1 hdrift hfloor
      hlengthPlus hlengthMinus
      haPlus habPlus.le
      (by linarith [hmPlus] : drift ≤ (mPlus : ℝ) * aPlus)
      hnGeo.2.2.1 hnGeo.2.2.2.2.2.1 hplusSmall
      haMinus habMinus.le
      hnGeo.2.2.2.1 hnGeo.2.2.2.2.1 hminusSmall
      hmiddle start hstart
  have hthreeReal := ENNReal.toReal_mono (measure_ne_top _ _) hthree
  have hpow : 0 < width n ^ (1 + alpha) :=
    Real.rpow_pos_of_pos hnGeo.1 _
  have hpowOne : 1 ≤ width n ^ (1 + alpha) := by
    exact Real.one_le_rpow hnOne (by linarith)
  have hmiddlePower : C / width n ^ (1 + alpha) ≤ q'.toReal := by
    have hbound : C ≤ q'.toReal := min_le_left _ _
    calc
      C / width n ^ (1 + alpha) ≤ q'.toReal / width n ^ (1 + alpha) :=
        div_le_div_of_nonneg_right hbound hpow.le
      _ ≤ q'.toReal := by
        exact (div_le_iff₀ hpow).2
          (by nlinarith [ENNReal.toReal_nonneg (a := q')])
  have hplusPower : C / width n ^ (1 + alpha) ≤
      pPlus.toReal ^ mPlus *
        (iidSequenceLaw ν
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
            (length - mPlus) (width n))).toReal := by
    have hbound : C ≤ pPlus.toReal ^ mPlus * CPlus :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpNonneg : 0 ≤ pPlus.toReal ^ mPlus := pow_nonneg ENNReal.toReal_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hnPlus hpNonneg
    calc
      C / width n ^ (1 + alpha) ≤
          (pPlus.toReal ^ mPlus * CPlus) / width n ^ (1 + alpha) :=
        div_le_div_of_nonneg_right hbound hpow.le
      _ = pPlus.toReal ^ mPlus * (CPlus / width n ^ (1 + alpha)) := by ring
      _ ≤ _ := hmul
  have hminusPower : C / width n ^ (1 + alpha) ≤
      pMinus.toReal ^ mMinus *
        (iidSequenceLaw (ν.map fun x : ℝ => -x)
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
            (length - mMinus) (width n))).toReal := by
    have hbound : C ≤ pMinus.toReal ^ mMinus * CMinus :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpNonneg : 0 ≤ pMinus.toReal ^ mMinus := pow_nonneg ENNReal.toReal_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hnMinus hpNonneg
    calc
      C / width n ^ (1 + alpha) ≤
          (pMinus.toReal ^ mMinus * CMinus) / width n ^ (1 + alpha) :=
        div_le_div_of_nonneg_right hbound hpow.le
      _ = pMinus.toReal ^ mMinus * (CMinus / width n ^ (1 + alpha)) := by ring
      _ ≤ _ := hmul
  have hminimum : C / width n ^ (1 + alpha) ≤
      min q'.toReal
        (min
          (pPlus.toReal ^ mPlus *
            (iidSequenceLaw ν
              (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
                (length - mPlus) (width n))).toReal)
          (pMinus.toReal ^ mMinus *
            (iidSequenceLaw (ν.map fun x : ℝ => -x)
              (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
                (length - mMinus) (width n))).toReal)) :=
    le_min hmiddlePower (le_min hplusPower hminusPower)
  have hplusFinite :
      pPlus ^ mPlus *
        iidSequenceLaw ν
          (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
            (length - mPlus) (width n)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hpPlusFinite) (measure_ne_top _ _)
  have hminFinite :
      min
        (pPlus ^ mPlus *
          iidSequenceLaw ν
            (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
              (length - mPlus) (width n)))
        (pMinus ^ mMinus *
          iidSequenceLaw (ν.map fun x : ℝ => -x)
            (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
              (length - mMinus) (width n))) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _)
      (lt_top_iff_ne_top.mpr hplusFinite))
  have hconverted :
      min q'.toReal
        (min
          (pPlus.toReal ^ mPlus *
            (iidSequenceLaw ν
              (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
                (length - mPlus) (width n))).toReal)
          (pMinus.toReal ^ mMinus *
            (iidSequenceLaw (ν.map fun x : ℝ => -x)
              (FunctionalLimit.Conditioned.nonnegativeTransitionEvent
                (length - mMinus) (width n))).toReal)) ≤
      (iidSequenceLaw ν
        (robustMovingTransitionEvent length (width n) drift start)).toReal := by
    simpa only [pPlus, pMinus, ENNReal.toReal_min hq'finite hminFinite,
      ENNReal.toReal_min hplusFinite
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top hpMinusFinite)
          (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_pow] using hthreeReal
  exact hminimum.trans hconverted

end ProbabilityTheory.RandomWalk.SmallDeviation.Entrance

end
