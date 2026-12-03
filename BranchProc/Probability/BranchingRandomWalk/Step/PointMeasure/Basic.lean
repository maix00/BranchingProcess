/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.PointMeasure
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.ExponentialWeight
public import BranchProc.Combinatorics.BranchingWalk.Step.Measurability
public import BranchProc.Probability.BranchingRandomWalk.Step.Presentation.Basic
public import BranchProc.Probability.RandomMeasure.ExponentialTilt

namespace BranchProc

/-!
# The branching point measure in slot coordinates

The point measure of a branching step is the Dirac sum of its realized children,
`stepPointMeasure ξ = Measure.sum (stepAtomMeasure ξ)`, and both of those live in
`Combinatorics/BranchingWalk/Step/Measure/PointMeasure.lean` together with their measurability in the step. This file
records what the child-slot reading of it says: the mass counts slots, so equal positions keep their
multiplicity, and the mass is zero exactly for a step with no child. The statements are generic in the slot
type and in the mark type; the exponential integral at the end is the boundary weight and needs real
marks.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.pointMeasureOf` and
  `pointMeasureOf_measurable`: define the point-measure observation of a random
  optional-step field and prove its measurability for countable slots.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.branchingLawOf` and
  `map_pointMeasureOf`: define its law and identify it with the
  pushforward of the optional-step law.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.branchingLawOf_isProbabilityMeasure`:
  the point-measure law is a probability measure when the sample law is.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepPresentation.pointMeasure` and
  `StepPresentation.branchingLaw`: define the point-measure observation and
  its law for a coordinate presentation.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepPresentation.branchingLaw.isProbabilityMeasure`
  and `StepPresentation.pointMeasure_measurable`: state probability and
  measurability of those observations.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepPresentation.indexedLaw_map_pointMeasure`:
  the point-measure law is the pushforward of the indexed optional-step law.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.stepPointMeasure_apply_children`:
  for measurable $A$, the point measure of a step counts present slots in $A$
  with multiplicity.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.stepPointMeasure_eq_zero_iff`: the
  point measure vanishes exactly when the step has empty support.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.lintegral_stepPointMeasure_exp`:
  integrating $e^{-x}$ against the point measure equals the total exponential
  child weight for real marks.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.lintegral_stepPointMeasure_potential`:
  integrating a measurable potential test equals the sum of its slotwise
  contributions over present children.

-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

/-- Point-measure observation of a random optional-step field. -/
noncomputable def pointMeasureOf
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (S : Ω → Step ι X) : Ω → Measure X :=
  fun ω => stepPointMeasure (S ω)

/-- Measurability of the point-measure observation follows from measurability
of the optional-step field itself. -/
theorem pointMeasureOf_measurable
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : Ω → Step ι X) (hS : Measurable S) :
    Measurable (pointMeasureOf S) :=
  stepPointMeasure_measurable.comp hS

/-- Law of the point measure observed from a random optional-step field. -/
noncomputable def branchingLawOf
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (S : Ω → Step ι X) (P : Measure Ω) : Measure (Measure X) :=
  P.map (pointMeasureOf S)

/-- Taking the point-measure observation commutes with taking the law of a
random optional-step field. -/
theorem map_pointMeasureOf
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : Ω → Step ι X) (hS : Measurable S) (P : Measure Ω) :
    (P.map S).map stepPointMeasure = branchingLawOf S P := by
  rw [branchingLawOf, Measure.map_map stepPointMeasure_measurable hS]
  rfl

/-- The random point-measure law is a probability law when the source is. -/
theorem branchingLawOf_isProbabilityMeasure
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : Ω → Step ι X) (_hS : Measurable S)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (branchingLawOf S P) := by
  unfold branchingLawOf pointMeasureOf
  infer_instance

/-- Point-measure observation of a coordinate sampling presentation. -/
noncomputable def StepPresentation.pointMeasure
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (S : StepPresentation Ω ι X) : Ω → Measure X :=
  pointMeasureOf S.toFun

/-- Point-measure law of a coordinate sampling presentation. -/
noncomputable def StepPresentation.branchingLaw
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : StepPresentation Ω ι X) (P : Measure Ω) :
    Measure (Measure X) :=
  branchingLawOf S.toFun P

instance StepPresentation.branchingLaw.isProbabilityMeasure
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : StepPresentation Ω ι X) (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (S.branchingLaw P) := by
  unfold StepPresentation.branchingLaw
  exact branchingLawOf_isProbabilityMeasure S.toFun S.measurable_toFun P

theorem StepPresentation.pointMeasure_measurable
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : StepPresentation Ω ι X) :
    Measurable S.pointMeasure :=
  pointMeasureOf_measurable S.toFun S.measurable_toFun

/-- Taking the point-measure observation commutes with taking the law of the
assembled optional-step field. -/
theorem StepPresentation.indexedLaw_map_pointMeasure
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] (S : StepPresentation Ω ι X) (P : Measure Ω) :
    (S.indexedLaw P).map stepPointMeasure = S.branchingLaw P :=
  map_pointMeasureOf S.toFun S.measurable_toFun P

/-- Evaluation counts raw slots, so equal positions retain multiplicity. -/
theorem stepPointMeasure_apply_children {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) (s : Set X) (hs : MeasurableSet s) :
    stepPointMeasure ξ s =
      ∑' i : ι, (ξ i).elim 0 (fun x => s.indicator (1 : X → ENNReal) x) := by
  classical
  rw [stepPointMeasure, Measure.sum_apply _ hs]
  refine tsum_congr (fun i => ?_)
  cases h : ξ i with
  | none => simp [stepAtomMeasure, h]
  | some x => simp [stepAtomMeasure, h, Measure.dirac_apply' _ hs]

/-- The Dirac-sum point measure is zero exactly for a step with no child. -/
theorem stepPointMeasure_eq_zero_iff {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) :
    stepPointMeasure ξ = 0 ↔ ξ ∉ nonemptySupport := by
  constructor
  · intro hzero hnonempty
    obtain ⟨i, hi⟩ := hnonempty
    have hmass := stepPointMeasure_apply_children ξ Set.univ MeasurableSet.univ
    rw [hzero] at hmass
    have hterm : (ξ i).elim 0 (fun _ => (1 : ENNReal)) = 1 := by
      rcases hi with ⟨x, hx⟩
      simp [hx]
    have hall : ∀ j : ι, (ξ j).elim 0 (fun _ => (1 : ENNReal)) = 0 :=
      ENNReal.tsum_eq_zero.mp (by simpa using hmass.symm)
    have halli := hall i
    rw [hterm] at halli
    exact one_ne_zero halli
  · intro hempty
    apply Measure.ext
    intro s hs
    rw [stepPointMeasure_apply_children ξ s hs]
    have habsent : ∀ i : ι, ¬ survive ξ i := by
      intro i hi
      exact hempty ⟨i, hi⟩
    have hterm : ∀ i : ι,
        (ξ i).elim 0 (fun x => s.indicator (1 : X → ENNReal) x) = 0 := by
      intro i
      cases h : ξ i with
      | none => rfl
      | some x => exact (habsent i ⟨x, h⟩).elim
    simp [hterm]

/-- Integration of the exponential test against the point measure is exactly
the slotwise total exponential boundary weight `ψ` for real marks. -/
theorem lintegral_stepPointMeasure_exp {ι : Type*} (ξ : Step ι ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-x))
      ∂stepPointMeasure ξ) = totalChildWeight ξ := by
  rw [stepPointMeasure, lintegral_sum_measure]
  unfold totalChildWeight
  congr 1
  funext i
  by_cases hi : survive ξ i
  · obtain ⟨x, hx⟩ := hi
    have hval : value' ξ i = x := value'_some ξ i x hx
    have hsurv : survive ξ i := ⟨x, hx⟩
    simp [stepAtomMeasure, hx, realizedChildWeight, hsurv, hval,
      lintegral_dirac]
  · have hnone : ξ i = none := by
      cases h : ξ i with
      | none => rfl
      | some y => exact absurd ⟨y, h⟩ hi
    simp [stepAtomMeasure, hnone, realizedChildWeight, hi]

/-- Integrating a potential test against the point measure is the slotwise
sum over present children.  This identity itself does not require the slot
type or the ambient mark space to be countable. -/
theorem lintegral_stepPointMeasure_potential
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (θ : ℝ) (ξ : Step ι X)
    {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ x, ProbabilityTheory.RandomMeasure.exponentialWeight φ θ x * f (φ x)
        ∂stepPointMeasure ξ) =
      ∑' i : ι, realizedPotentialWeight φ θ ξ i *
        f (ξ.potentialValue' φ i) := by
  rw [stepPointMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro i
  cases hi : ξ i with
  | none =>
      simp [stepAtomMeasure, hi, realizedPotentialWeight, survive]
  | some x =>
      have hsurvive : survive ξ i := ⟨x, hi⟩
      have hvalue : ξ.potentialValue' φ i = φ x := by
        simp [Step.potentialValue', Step.potentialAt?, hi]
      rw [stepAtomMeasure]
      simp only [hi, Option.elim_some]
      rw [lintegral_dirac' x]
      · simp [realizedPotentialWeight, hsurvive, hvalue,
          ProbabilityTheory.RandomMeasure.exponentialWeight]
      · exact ((ProbabilityTheory.RandomMeasure.exponentialWeight_measurable
          φ.measurable_toFun θ).mul (hf.comp φ.measurable_toFun))

end ProbabilityTheory.BranchingRandomWalk
