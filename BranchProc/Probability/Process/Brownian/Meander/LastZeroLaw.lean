/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Brownian.PathLaw.ContinuousModification
public import BranchProc.Probability.Process.Path.Scaling.FiniteHorizon
public import BranchProc.Topology.ContinuousMap.LastZero
public import Mathlib.Probability.BrownianMotion.Basic
import BranchProc.Probability.Process.Brownian.Meander.LastZero

namespace BranchProc

/-!
# The terminal-excursion path law

## Public declarations

The objects and theorems in this file are:

- `BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath`:
  $\omega\mapsto\left(t\mapsto
  |B_{g+(1-g)t}(\omega)|/\sqrt{1-g}\right)$, where $g$ is the
  last zero of the path before time one.
- `BranchProc.ProbabilityTheory.IsBrownianReal.measurable_lastZeroMeanderPath`:
  this path-valued map is Borel measurable.
- `BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPathLaw`:
  $P\circ(\operatorname{lastZeroMeanderPath})^{-1}$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.isProbabilityMeasure_lastZeroMeanderPathLaw`:
  the path law has total mass one.
- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderPathLaw_zero`:
  $m\{f:f(0)=0\}=1$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderPathLaw_pos`:
  $m\{f:f(t)>0\}=1$ for each fixed $t>0$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderPathLaw_nonnegative`:
  $m\{f:\forall t,\ f(t)\ge0\}=1$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderPathLaw_strictlyPositive`:
  $m\{f:\forall t>0,\ f(t)>0\}=1$.

The construction is the Brownian representation on pages 616--617 of
Donald L. Iglehart, *Functional Central Limit Theorems for Random Walks
Conditioned to Stay Positive*, Ann. Probab. 2(4) (1974), 608--619, DOI 10.1214/aop/1176996607,
Section 3, theorem (3.4), p. 616. Iglehart attributes the finite-dimensional distribution
identification with the conditioned-walk limit to Barry Belkin,
*An invariance principle for conditioned recurrent random walk attracted
to a stable law*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 21 (1972),
45--64, Theorem 3.1 and equation (3.21), pages 61--63, DOI 10.1007/BF00535106.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

/-- The path-valued normalized Brownian terminal excursion. -/
noncomputable def IsBrownianReal.lastZeroMeanderPath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t))
    (ω : Ω) : C(unitInterval, ℝ) :=
  ContinuousMap.lastZeroMeanderTransform
    (restrictPathToUnitInterval
      (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hmeasurable ω))

theorem IsBrownianReal.measurable_lastZeroMeanderPath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t)) :
    Measurable (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath (hB := hB) hmeasurable) :=
  ContinuousMap.measurable_lastZeroMeanderTransform.comp
    (continuous_restrictPathToUnitInterval.measurable.comp
      (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hmeasurable))

/-- Iglehart's normalized terminal-excursion law on continuous paths. -/
noncomputable def IsBrownianReal.lastZeroMeanderPathLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t)) :
    Measure C(unitInterval, ℝ) :=
  P.map (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath (hB := hB) hmeasurable)

noncomputable instance IsBrownianReal.isProbabilityMeasure_lastZeroMeanderPathLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t)) :
    IsProbabilityMeasure (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPathLaw (hB := hB) hmeasurable) := by
  unfold IsBrownianReal.lastZeroMeanderPathLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_lastZeroMeanderPath (hB := hB) hmeasurable).aemeasurable).2
    inferInstance

/-- The terminal-excursion law is supported on paths beginning at zero. -/
theorem IsBrownianReal.ae_lastZeroMeanderPathLaw_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t)) :
    ∀ᵐ f ∂BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPathLaw (hB := hB) hmeasurable, f 0 = 0 := by
  change ∀ᵐ f ∂P.map (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath (hB := hB) hmeasurable), f 0 = 0
  apply (MeasureTheory.ae_map_iff
    (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_lastZeroMeanderPath (hB := hB) hmeasurable).aemeasurable
    (p := fun f : C(unitInterval, ℝ) => f 0 = 0)
    ((isClosed_singleton.preimage
      (continuous_eval_const (0 : unitInterval))).measurableSet)).2
  exact (BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderTransform_positive (hB := hB) hmeasurable).mono
    (fun ω hω => hω.1)

/-- Every fixed positive time has a positive value under the
terminal-excursion law. -/
theorem IsBrownianReal.ae_lastZeroMeanderPathLaw_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t))
    (t : unitInterval) (ht : 0 < t) :
    ∀ᵐ f ∂BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPathLaw (hB := hB) hmeasurable, 0 < f t := by
  change ∀ᵐ f ∂P.map (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath (hB := hB) hmeasurable), 0 < f t
  apply (MeasureTheory.ae_map_iff
    (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_lastZeroMeanderPath (hB := hB) hmeasurable).aemeasurable
    (p := fun f : C(unitInterval, ℝ) => 0 < f t)
    ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage
      (continuous_eval_const t) |>.measurableSet)).2
  exact (BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderTransform_positive (hB := hB) hmeasurable).mono
    (fun ω hω => hω.2 t ht)

/-- The Iglehart path law is concentrated on the closed nonnegative cone. -/
theorem IsBrownianReal.ae_lastZeroMeanderPathLaw_nonnegative
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t)) :
    ∀ᵐ f ∂BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPathLaw (hB := hB) hmeasurable,
      ∀ t : unitInterval, 0 ≤ f t := by
  have hclosed : IsClosed
      {f : C(unitInterval, ℝ) | ∀ t : unitInterval, 0 ≤ f t} := by
    have hset :
        {f : C(unitInterval, ℝ) | ∀ t : unitInterval, 0 ≤ f t} =
          ⋂ t : unitInterval, {f : C(unitInterval, ℝ) | 0 ≤ f t} := by
      ext f
      simp
    rw [hset]
    exact isClosed_iInter fun t =>
      (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).preimage
        (continuous_eval_const t)
  change ∀ᵐ f ∂P.map (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath (hB := hB) hmeasurable),
    ∀ t : unitInterval, 0 ≤ f t
  apply (MeasureTheory.ae_map_iff
    (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_lastZeroMeanderPath (hB := hB) hmeasurable).aemeasurable
    hclosed.measurableSet).2
  exact (BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderTransform_positive (hB := hB) hmeasurable).mono
    (fun ω hω t => by
      by_cases ht : t = 0
      · subst t
        exact le_of_eq hω.1.symm
      · exact (hω.2 t (lt_of_le_of_ne bot_le (Ne.symm ht))).le)

/- The strict-positive path event is measurable by expressing it as a countable
intersection of compact-set mapping events. -/
private theorem measurableSet_strictlyPositiveAfterZero :
    MeasurableSet
      {f : C(unitInterval, ℝ) |
        ∀ t : unitInterval, 0 < t → 0 < f t} := by
  let K (n : ℕ) : Set unitInterval :=
    {t | 1 / ((n : ℝ) + 1) ≤ (t : ℝ)}
  have hcompact (n : ℕ) : IsCompact (K n) := by
    exact (isClosed_Ici.preimage continuous_subtype_val).isCompact
  have hset :
      {f : C(unitInterval, ℝ) |
        ∀ t : unitInterval, 0 < t → 0 < f t} =
        ⋂ n : ℕ, {f : C(unitInterval, ℝ) |
          Set.MapsTo f (K n) (Set.Ioi 0)} := by
    ext f
    constructor
    · intro hf
      simp only [Set.mem_iInter]
      intro n t ht
      change 1 / ((n : ℝ) + 1) ≤ (t : ℝ) at ht
      have htpos : (0 : ℝ) < t :=
        lt_of_lt_of_le (by positivity :
          (0 : ℝ) < 1 / ((n : ℝ) + 1)) ht
      exact hf t htpos
    · intro hf t ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t from ht)
      exact (Set.mem_iInter.mp hf n)
        (show t ∈ K n from le_of_lt hn)
  rw [hset]
  exact MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (hcompact n)
      isOpen_Ioi).measurableSet

/-- Iglehart's normalized terminal Brownian excursion is strictly
positive throughout its positive-time interval almost surely. -/
theorem IsBrownianReal.ae_lastZeroMeanderPathLaw_strictlyPositive
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hmeasurable : ∀ t, Measurable (B t)) :
    ∀ᵐ f ∂BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPathLaw (hB := hB) hmeasurable,
      ∀ t : unitInterval, 0 < t → 0 < f t := by
  change ∀ᵐ f ∂P.map (BranchProc.ProbabilityTheory.IsBrownianReal.lastZeroMeanderPath (hB := hB) hmeasurable),
    ∀ t : unitInterval, 0 < t → 0 < f t
  apply (MeasureTheory.ae_map_iff
    (BranchProc.ProbabilityTheory.IsBrownianReal.measurable_lastZeroMeanderPath (hB := hB) hmeasurable).aemeasurable
    measurableSet_strictlyPositiveAfterZero).2
  exact (BranchProc.ProbabilityTheory.IsBrownianReal.ae_lastZeroMeanderTransform_positive (hB := hB) hmeasurable).mono
    (fun ω hω => hω.2)

end ProbabilityTheory

end
