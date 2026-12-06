/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Assumptions.CrossWeight
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Structural
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Basic
public import BranchProc.Probability.BranchingRandomWalk.Spine.RandomWalk.IncrementProcess
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.Process.RandomWalk.Path.Window.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Uniform

namespace BranchProc

/-!
# Proof lemmas for cross-child continuation bounds

## Public declarations


`siblingContinuationMean_le_of_weight_bound` gives the conditional bound
`∑_(j≠i) E Z_j≤exp(U−x) q K w_i` from the actual sibling-weight budget.
`siblingContinuationMean_le_of_relativeWeight_le` derives this budget from
the exact siblings-only relative weight.
`siblingContinuationMean_le_of_relative_log_le` additionally gives
`∑_(j≠i) E Z_j≤exp(U−x) q exp(T) w_i` under the relative cutoff
`log W+X_i≤T`, a stronger sufficient cutoff for Mallein v2 Lemma 3.4.
`lintegral_siblingContinuationMean_le_of_cutoff` integrates the exact budget
on a measurable family/child event, retaining its probability factor and
using the selected child's lower position. No independence of that event
and the family is required.
No finite cross moment or finite-variance tail equivalence is used.

`pathGenerationChildMeanOffDiagonal_le_of_uniform_corridor` composes the
child-mean bound with the off-diagonal pair sum: when every shifted tilt of
the continuation corridor has probability at most `q`, the ordered
off-diagonal continuation mean is at most `(exp (U - x) · q)^2` times the
cross-child weight.

This module exposes two general continuation bounds. First,
`lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight`
states that if every shifted spine corridor event has probability at most
$q$ on the first-step window, then the child's continuation mean satisfies
\[
  \int^-_\eta
  \operatorname{pathGenerationChildObservable}(\varphi,n,F,x,i,\xi,\eta)\,
  d(\operatorname{offspringFieldLaw}(\mu))(\eta)
  \le e^{u-x}q\,\operatorname{realizedPotentialWeight}(\xi,i).
\]
Second,
`ennreal_tsum_offDiagonal_mul_le_crossPotentialWeight_of_childMomentBound`
states that if each child mean is at most $K$ times its realized weight, then
\[
  \sum_{i\ne j}m_i m_j
  \le K^2\,\operatorname{crossPotentialWeight}(\xi).
\]

These steps support the root-split estimate in Wang Yiyang, *Asymptotic Speed
of the N-Branching Random Walk with Infinite Offspring* (master's thesis,
Fudan University, 2026), Chapter 4, Lemma 4.5. The intermediate conditional
observable calculations are private to this proof chain.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.Branching
open Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.RandomWalk

/-- The conditional first moment of one child continuation is the spine
many-to-one integral, provided that child is present. -/
private lemma lintegral_pathGenerationChildObservable_eq_manyToOne
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (F : (Fin (n + 2) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (x : ℝ) (i : ℕ) (ξ : Step ℕ X) :
    (∫⁻ η, pathGenerationChildObservable φ n F x i ξ η
      ∂offspringFieldLaw μ) =
      survivingPotentialTest φ
        (fun y => ∫⁻ increment,
          ENNReal.ofReal (Real.exp
            (AdditivePath.displacement n increment)) *
            F (prependHistory x
              (ProbabilityTheory.RandomWalk.history n (x + y) increment))
          ∂tiltedIncrementFieldLaw φ μ) ξ i := by
  let tailTest : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun tail => F (prependHistory x tail)
  have htailTest : Measurable tailTest :=
    hF.comp ((prependHistory_joint_measurable n).comp
      (measurable_const.prodMk measurable_id))
  have hmean (y : ℝ) :
      (∫⁻ η, Spine.pathGeneration φ n tailTest (x + y) η
        ∂offspringFieldLaw μ) =
        ∫⁻ increment,
          ENNReal.ofReal (Real.exp
            (AdditivePath.displacement n increment)) *
            F (prependHistory x
              (ProbabilityTheory.RandomWalk.history n (x + y) increment))
          ∂tiltedIncrementFieldLaw φ μ := by
    simpa [tailTest] using
      (Spine.pathManyToOneCore φ μ hboundary n htailTest (x + y))
  classical
  by_cases hi : survive ξ i
  · simp [pathGenerationChildObservable, survivingPotentialTest,
      tailTest, hi, hmean]
  · simp [pathGenerationChildObservable, survivingPotentialTest, hi]

/-- The terminal cutoff in Wang Yiyang, *Asymptotic Speed of the N-Branching
Random Walk with Infinite Offspring* (master's thesis, Fudan University,
2026), Chapter 4, Lemma 4.5, bounds a child's continuation moment by the
exponential terminal weight times the corresponding spine corridor
probability. -/
private lemma lintegral_pathGenerationChildObservable_le_endpoint_weight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x terminalUpper : ℝ)
    (corridor : Set (Fin (n + 2) → ℝ))
    (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n + 1, by omega⟩ ≤ terminalUpper)
    (i : ℕ) (ξ : Step ℕ X) :
    (∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
      ∂offspringFieldLaw μ) ≤
      survivingPotentialTest φ
        (fun y => ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
          (tiltedIncrementFieldLaw φ μ)
            {increment | prependHistory x
              (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
                corridor}) ξ i := by
  classical
  rw [lintegral_pathGenerationChildObservable_eq_manyToOne
    φ μ hboundary n (corridor.indicator fun _ => (1 : ℝ≥0∞))
      (measurable_const.indicator hcorridor) x i ξ]
  by_cases hi : survive ξ i
  · simp only [survivingPotentialTest, ite_eq_left hi]
    let y : ℝ := ξ.potentialValue' φ i
    let E : Set (ℕ → ℝ) := {increment | prependHistory x
      (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈ corridor}
    have hE : MeasurableSet E :=
      hcorridor.preimage ((prependHistory_joint_measurable n).comp
        (measurable_const.prodMk
          (ProbabilityTheory.RandomWalk.history_measurable n (x + y))))
    have hterminalPath (increment : ℕ → ℝ) (hevent : increment ∈ E) :
        AdditivePath.displacement n increment ≤ terminalUpper - (x + y) := by
      have h := hterminal
        (prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment)) hevent
      have hindex :
          (⟨n + 1, by omega⟩ : Fin (n + 2)) =
            Fin.succ ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        rfl
      rw [hindex, prependHistory_succ, ProbabilityTheory.RandomWalk.history_last,
        AdditivePath.fromIncrements_apply] at h
      linarith
    have htailBound :
        (∫⁻ increment,
          ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
            (corridor.indicator fun _ => (1 : ℝ≥0∞))
              (prependHistory x
                (ProbabilityTheory.RandomWalk.history n (x + y) increment))
          ∂tiltedIncrementFieldLaw φ μ) ≤
        ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
          (tiltedIncrementFieldLaw φ μ) E := by
      calc
        _ ≤ ∫⁻ increment,
            ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
              E.indicator (fun _ => (1 : ℝ≥0∞)) increment
            ∂tiltedIncrementFieldLaw φ μ := by
          apply lintegral_mono
          intro increment
          by_cases hevent : increment ∈ E
          · have hweight :
                ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) ≤
                  ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) :=
              ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr (hterminalPath increment hevent))
            change ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
                corridor.indicator (fun _ => (1 : ℝ≥0∞))
                  (prependHistory x
                    (ProbabilityTheory.RandomWalk.history n (x + y) increment)) ≤
              ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
                E.indicator (fun _ => (1 : ℝ≥0∞)) increment
            have hcorridorMem : prependHistory x
                (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
                  corridor := by
              simpa [E] using hevent
            simp only [Set.indicator_of_mem hcorridorMem,
              Set.indicator_of_mem hevent]
            simpa using hweight
          · have hcorridorNot :
                prependHistory x
                  (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∉
                    corridor := hevent
            change ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
                corridor.indicator (fun _ => (1 : ℝ≥0∞))
                  (prependHistory x
                    (ProbabilityTheory.RandomWalk.history n (x + y) increment)) ≤
              ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
                E.indicator (fun _ => (1 : ℝ≥0∞)) increment
            simp only [Set.indicator_of_notMem hcorridorNot,
              Set.indicator_of_notMem hevent]
            simp
        _ = ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
            (tiltedIncrementFieldLaw φ μ) E := by
          rw [lintegral_const_mul _ (measurable_const.indicator hE)]
          rw [lintegral_indicator_const hE]
          simp
    simpa [y, E] using htailBound
  · simp [survivingPotentialTest, hi]

/-- A continuation corridor must contain the child's position at its first
time coordinate. Thus a probability bound only for starts in the first
window extends to all starts: outside the window the continuation event is
empty. -/
private lemma shiftedCorridorProbability_le_of_firstWindow
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (n : ℕ) (x : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (window : Set ℝ) (q : ℝ≥0∞)
    (hfirst : ∀ history ∈ corridor,
      history ⟨1, by omega⟩ ∈ window)
    (hprob : ∀ y : ℝ, x + y ∈ window →
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q) :
    ∀ y : ℝ,
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q := by
  intro y
  by_cases hy : x + y ∈ window
  · exact hprob y hy
  · have hempty : {increment | prependHistory x
        (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
          corridor} = ∅ := by
      ext increment
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hwindow := hfirst _ hmem
      have hindex : (⟨1, by omega⟩ : Fin (n + 2)) =
          Fin.succ (⟨0, by omega⟩ : Fin (n + 1)) := by
        apply Fin.ext
        rfl
      rw [hindex, prependHistory_succ] at hwindow
      have hwindow' : x + y ∈ window := by simpa using hwindow
      exact hy hwindow'
    rw [hempty]
    simp

/-- If every shifted spine corridor has probability at most `q`, the child
continuation mean is bounded by the endpoint factor, `q`, and the child's
realized exponential weight. This is the input for the cross-child part of
the MRCA estimate. -/
private lemma lintegral_pathGenerationChildObservable_le_uniform_spineProbability_mul_weight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x terminalUpper : ℝ)
    (corridor : Set (Fin (n + 2) → ℝ))
    (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n + 1, by omega⟩ ≤ terminalUpper)
    (q : ℝ≥0∞)
    (hprob : ∀ y : ℝ,
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q)
    (i : ℕ) (ξ : Step ℕ X) :
    (∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
      ∂offspringFieldLaw μ) ≤
        ENNReal.ofReal (Real.exp (terminalUpper - x)) * q *
          realizedPotentialWeight φ (-1) ξ i := by
  have hendpoint := lintegral_pathGenerationChildObservable_le_endpoint_weight
    φ μ hboundary n x terminalUpper corridor hcorridor hterminal i ξ
  by_cases hi : survive ξ i
  · let y : ℝ := ξ.potentialValue' φ i
    have hrealExp : Real.exp (terminalUpper - (x + y)) =
        Real.exp (terminalUpper - x) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hfactor :
        ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) =
          ENNReal.ofReal (Real.exp (terminalUpper - x)) *
            ENNReal.ofReal (Real.exp (-y)) := by
      rw [hrealExp, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hmean : survivingPotentialTest φ
        (fun z => ENNReal.ofReal (Real.exp (terminalUpper - (x + z))) *
          (tiltedIncrementFieldLaw φ μ)
            {increment | prependHistory x
              (ProbabilityTheory.RandomWalk.history n (x + z) increment) ∈
                corridor}) ξ i =
          ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
            (tiltedIncrementFieldLaw φ μ)
              {increment | prependHistory x
                (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
                  corridor} := by
      simp [survivingPotentialTest, hi, y]
    calc
      _ ≤ survivingPotentialTest φ
          (fun z => ENNReal.ofReal (Real.exp (terminalUpper - (x + z))) *
            (tiltedIncrementFieldLaw φ μ)
              {increment | prependHistory x
                (ProbabilityTheory.RandomWalk.history n (x + z) increment) ∈
                  corridor}) ξ i := hendpoint
      _ = ENNReal.ofReal (Real.exp (terminalUpper - (x + y))) *
            (tiltedIncrementFieldLaw φ μ)
              {increment | prependHistory x
                (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
                  corridor} := hmean
      _ ≤ ENNReal.ofReal (Real.exp (terminalUpper - x)) *
            ENNReal.ofReal (Real.exp (-y)) * q := by
          rw [hfactor]
          gcongr
          exact hprob y
      _ = ENNReal.ofReal (Real.exp (terminalUpper - x)) * q *
            realizedPotentialWeight φ (-1) ξ i := by
          simp [realizedPotentialWeight, hi, y]
          ac_rfl
  · simpa [survivingPotentialTest, realizedPotentialWeight, hi] using
      hendpoint

/-- The child moment estimate in Wang Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (master's thesis, Fudan
University, 2026), Chapter 4, Lemma 4.5, needs the uniform corridor
probability only for child positions that lie in the tube at the first time
step. -/
lemma lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x terminalUpper : ℝ)
    (corridor : Set (Fin (n + 2) → ℝ))
    (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n + 1, by omega⟩ ≤ terminalUpper)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hfirst : ∀ history ∈ corridor,
      history ⟨1, by omega⟩ ∈ window)
    (hprob : ∀ y : ℝ, x + y ∈ window →
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q)
    (i : ℕ) (ξ : Step ℕ X) :
    (∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
      ∂offspringFieldLaw μ) ≤
        ENNReal.ofReal (Real.exp (terminalUpper - x)) * q *
          realizedPotentialWeight φ (-1) ξ i := by
  exact lintegral_pathGenerationChildObservable_le_uniform_spineProbability_mul_weight
    φ μ hboundary n x terminalUpper corridor hcorridor hterminal q
    (shiftedCorridorProbability_le_of_firstWindow φ μ n x corridor window q
      hfirst hprob) i ξ

/-- If each child continuation mean is bounded by a common factor times its
realized exponential weight, then the ordered off-diagonal pair sum is
bounded by the cross-child weight. -/
lemma ennreal_tsum_offDiagonal_mul_le_crossPotentialWeight_of_childMomentBound
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (ξ : Step ℕ X) (K : ℝ≥0∞)
    (m : ℕ → ℝ≥0∞)
    (hm : ∀ i, m i ≤ K * realizedPotentialWeight φ (-1) ξ i) :
    (∑' i, ∑' j, if i ≠ j then m i * m j else 0) ≤
      K ^ 2 * crossPotentialWeight φ (-1) ξ := by
  classical
  have hzero (i : ℕ) (hi : ¬ survive ξ i) : m i = 0 := by
    apply le_antisymm
    · have h := hm i
      simpa [realizedPotentialWeight, hi] using h
    · exact bot_le
  have hpair (i j : ℕ) :
      (if i ≠ j then m i * m j else 0) ≤
        K ^ 2 * (if i ≠ j ∧ survive ξ i ∧ survive ξ j then
          ENNReal.ofReal
            (Real.exp (-(ξ.potentialValue' φ i + ξ.potentialValue' φ j)))
          else 0) := by
    by_cases hij : i ≠ j
    · by_cases hi : survive ξ i
      · by_cases hj : survive ξ j
        · have hweight :
              realizedPotentialWeight φ (-1) ξ i *
                  realizedPotentialWeight φ (-1) ξ j =
                ENNReal.ofReal
                  (Real.exp (-(ξ.potentialValue' φ i +
                    ξ.potentialValue' φ j))) := by
            rw [show realizedPotentialWeight φ (-1) ξ i =
                ENNReal.ofReal (Real.exp (-ξ.potentialValue' φ i)) by
                  simp [realizedPotentialWeight, hi],
              show realizedPotentialWeight φ (-1) ξ j =
                ENNReal.ofReal (Real.exp (-ξ.potentialValue' φ j)) by
                  simp [realizedPotentialWeight, hj]]
            have hexp : Real.exp (-ξ.potentialValue' φ i) *
                Real.exp (-ξ.potentialValue' φ j) =
              Real.exp (-(ξ.potentialValue' φ i + ξ.potentialValue' φ j)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [← ENNReal.ofReal_mul
              (Real.exp_nonneg (-ξ.potentialValue' φ i)), hexp]
          have hproducts :
              m i * m j ≤
                (K * realizedPotentialWeight φ (-1) ξ i) *
                  (K * realizedPotentialWeight φ (-1) ξ j) :=
            mul_le_mul (hm i) (hm j) (by positivity) (by positivity)
          have hfactor :
              (K * realizedPotentialWeight φ (-1) ξ i) *
                  (K * realizedPotentialWeight φ (-1) ξ j) =
                K ^ 2 * ENNReal.ofReal
                  (Real.exp (-(ξ.potentialValue' φ i +
                    ξ.potentialValue' φ j))) := by
            calc
              _ = (K * K) *
                  (realizedPotentialWeight φ (-1) ξ i *
                    realizedPotentialWeight φ (-1) ξ j) := by ac_rfl
              _ = K ^ 2 * ENNReal.ofReal
                  (Real.exp (-(ξ.potentialValue' φ i +
                    ξ.potentialValue' φ j))) := by
                rw [pow_two, hweight]
          simpa [hij, hi, hj] using hproducts.trans_eq hfactor
        · simp [hij, hj, hzero j hj]
      · simp [hij, hi, hzero i hi]
    · simp [hij]
  have hinner (i : ℕ) :
      (∑' j, if i ≠ j then m i * m j else 0) ≤
        ∑' j, K ^ 2 * (if i ≠ j ∧ survive ξ i ∧ survive ξ j then
          ENNReal.ofReal
            (Real.exp (-(ξ.potentialValue' φ i + ξ.potentialValue' φ j)))
          else 0) :=
    tsum_le_tsum (fun j => hpair i j)
  calc
    (∑' i, ∑' j, if i ≠ j then m i * m j else 0) ≤
        ∑' i, ∑' j, K ^ 2 * (if i ≠ j ∧ survive ξ i ∧ survive ξ j then
          ENNReal.ofReal
            (Real.exp (-(ξ.potentialValue' φ i + ξ.potentialValue' φ j)))
          else 0) := tsum_le_tsum hinner
    _ = K ^ 2 * crossPotentialWeight φ (-1) ξ := by
      let fLeft : ℕ → ℕ → ℝ≥0∞ := fun i j => by
        letI : Decidable (i = j) := instDecidableEqNat i j
        letI : Decidable (i ≠ j) := instDecidableNot
        letI : Decidable (survive ξ i) := Classical.propDecidable _
        letI : Decidable (survive ξ j) := Classical.propDecidable _
        exact if i ≠ j ∧ survive ξ i ∧ survive ξ j then
          ENNReal.ofReal
            (Real.exp (-(ξ.potentialValue' φ i + ξ.potentialValue' φ j)))
        else 0
      let fRight : ℕ → ℕ → ℝ≥0∞ := fun i j => by
        letI : Decidable (i = j) := Classical.propDecidable _
        letI : Decidable (i ≠ j) := instDecidableNot
        letI : Decidable (survive ξ i) := Classical.propDecidable _
        letI : Decidable (survive ξ j) := Classical.propDecidable _
        exact if i ≠ j ∧ survive ξ i ∧ survive ξ j then
          ENNReal.ofReal
            (Real.exp (-(ξ.potentialValue' φ i + ξ.potentialValue' φ j)))
        else 0
      have hsumLeft : (∑' i, ∑' j, K ^ 2 * fLeft i j) =
          K ^ 2 * (∑' i, ∑' j, fLeft i j) := by
        calc
          (∑' i, ∑' j, K ^ 2 * fLeft i j) =
              ∑' i, K ^ 2 * (∑' j, fLeft i j) := by
            apply tsum_congr
            intro i
            exact ENNReal.tsum_mul_left
          _ = K ^ 2 * (∑' i, ∑' j, fLeft i j) := ENNReal.tsum_mul_left
      have hpairEq : (∑' i, ∑' j, fLeft i j) =
          ∑' i, ∑' j, fRight i j := by
        apply tsum_congr
        intro i
        apply tsum_congr
        intro j
        by_cases h : i ≠ j ∧ survive ξ i ∧ survive ξ j <;>
          simp [fLeft, fRight, h]
      have hcross : (∑' i, ∑' j, fRight i j) =
          crossPotentialWeight φ (-1) ξ := by
        rw [← crossPotentialWeight_real_neg_one_eq_sum φ ξ]
      change (∑' i, ∑' j, K ^ 2 * fLeft i j) =
        K ^ 2 * crossPotentialWeight φ (-1) ξ
      calc
        _ = K ^ 2 * (∑' i, ∑' j, fLeft i j) := hsumLeft
        _ = K ^ 2 * (∑' i, ∑' j, fRight i j) := by rw [hpairEq]
        _ = K ^ 2 * crossPotentialWeight φ (-1) ξ := by rw [hcross]

/-- Conditional sibling continuation bound from an arbitrary sibling-weight budget. -/
theorem siblingContinuationMean_le_of_weight_bound
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (ξ : Step ℕ X) (i : ℕ) (K : ℝ≥0∞)
    (hK : (∑' j : ℕ, if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0) ≤
      K * realizedPotentialWeight φ (-1) ξ i) :
    (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (K * realizedPotentialWeight φ (-1) ξ i) := by
  have hchild := lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight
    φ μ hboundary n x U corridor hc ht window q hw hp
  have hsum :
      (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
        (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      ∑' j : ℕ, (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0) := by
    apply tsum_le_tsum
    intro j
    dsimp only
    split_ifs with hji
    · exact hchild j ξ
    · simp
  rw [ENNReal.tsum_mul_left] at hsum
  exact hsum.trans (mul_le_mul_right hK _)


/-- The exact siblings-only relative weight controls their original-law
continuations, including a family with no siblings. -/
theorem siblingContinuationMean_le_of_relativeWeight_le
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (ξ : Step ℕ X) (i : ℕ) (hi : survive ξ i)
    (K : ℝ≥0∞) (hK : relativeSiblingWeight φ (ξ, i) ≤ K) :
    (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (K * realizedPotentialWeight φ (-1) ξ i) := by
  apply siblingContinuationMean_le_of_weight_bound φ μ hboundary n x U corridor hc ht window q hw hp
    ξ i K
  simpa only [ne_eq, ite_not] using siblingPotentialWeight_le_of_cutoff φ (ξ, i) hi hK

/-- Integrating the actual sibling continuation means on a measurable family/child
 event requires only its sibling budget and the selected child's lower position.
 No cross moment or independence of the event and family is assumed. -/
theorem lintegral_siblingContinuationMean_le_of_cutoff
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U L : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (A : Set (Step ℕ X × ℕ)) (hA : MeasurableSet A) (K : ℝ≥0∞)
    (ha : ∀ p ∈ A, survive p.1 p.2 ∧ relativeSiblingWeight φ p ≤ K ∧
      L ≤ x + p.1.potentialValue' φ p.2) :
    (∫⁻ p, A.indicator (fun p => ∑' j : ℕ, if j ≠ p.2 then
        ∫⁻ η, pathGenerationChildObservable φ n
          (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j p.1 η ∂offspringFieldLaw μ
        else 0) p ∂tiltedFamilyChildLaw φ (-1) μ) ≤
      ((ENNReal.ofReal (Real.exp (U - x)) * q) *
        (K * ENNReal.ofReal (Real.exp (x - L)))) *
          (tiltedFamilyChildLaw φ (-1) μ) A := by
  classical
  calc
    _ ≤ ∫⁻ p, A.indicator (fun _ =>
        (ENNReal.ofReal (Real.exp (U - x)) * q) *
          (K * ENNReal.ofReal (Real.exp (x - L)))) p
          ∂tiltedFamilyChildLaw φ (-1) μ := by
      apply lintegral_mono
      intro p
      by_cases h : p ∈ A
      · simp only [Set.indicator_of_mem h]
        obtain ⟨hs, hK, hL⟩ := ha p h
        have hweight : realizedPotentialWeight φ (-1) p.1 p.2 ≤
            ENNReal.ofReal (Real.exp (x - L)) := by
          simp only [realizedPotentialWeight, hs, ite_true]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          linarith
        exact (siblingContinuationMean_le_of_relativeWeight_le φ μ hboundary n x U
          corridor hc ht window q hw hp p.1 p.2 hs K hK).trans
            (mul_le_mul' le_rfl (mul_le_mul' le_rfl hweight))
      · simp only [Set.indicator_of_notMem h, le_refl]
    _ = _ := by
      rw [lintegral_indicator hA, lintegral_const]
      simp only [Measure.restrict_apply_univ, mul_comm]

/-- The all-family relative-log cutoff is a stronger sufficient condition for
 the exact sibling-weight continuation estimate. -/
theorem siblingContinuationMean_le_of_relative_log_le
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (ξ : Step ℕ X) (i : ℕ) (hi : survive ξ i)
    (hf : totalPotentialWeight φ (-1) ξ ≠ ∞) {T : ℝ}
    (hT : logTotalPotentialWeight φ ξ + ξ.potentialValue' φ i ≤ T) :
    (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (ENNReal.ofReal (Real.exp T) * realizedPotentialWeight φ (-1) ξ i) := by
  apply siblingContinuationMean_le_of_relativeWeight_le φ μ hboundary n x U corridor hc ht window q hw hp
    ξ i hi (ENNReal.ofReal (Real.exp T))
  calc
    relativeSiblingWeight φ (ξ, i) ≤ 1 + relativeSiblingWeight φ (ξ, i) := le_add_left le_rfl
    _ = ENNReal.ofReal (Real.exp (relativeSpinalWeight φ (ξ, i))) :=
      one_add_relativeSiblingWeight φ (ξ, i) hi hf
    _ ≤ ENNReal.ofReal (Real.exp T) := ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr hT)

/-- Uniform continuation-corridor bound for the ordered off-diagonal
continuation-pair mean: if every shifted tilt of the corridor has probability
at most `q`, the pair mean at a fixed ancestor is at most
`(exp (U - x) · q)^2` times the cross-child weight. This is the conditional
continuation estimate used at each MRCA generation of the moving marked
corridor; it needs only the first-window corridor probability `q`. -/
private theorem pathGenerationChildMeanOffDiagonal_le_of_uniform_corridor
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x terminalUpper : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n + 1, by omega⟩ ≤ terminalUpper)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hfirst : ∀ history ∈ corridor, history ⟨1, by omega⟩ ∈ window)
    (hprob : ∀ y : ℝ, x + y ∈ window →
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q)
    (ξ : Step ℕ X) :
    pathGenerationChildMeanOffDiagonal φ μ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x ξ ≤
      (ENNReal.ofReal (Real.exp (terminalUpper - x)) * q) ^ 2 *
        crossPotentialWeight φ (-1) ξ := by
  classical
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (terminalUpper - x)) * q
  let childMean (i : ℕ) : ℝ≥0∞ :=
    ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
      ∂offspringFieldLaw μ
  have hchild (i : ℕ) : childMean i ≤ K * realizedPotentialWeight φ (-1) ξ i :=
    lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight
      φ μ hboundary n x terminalUpper corridor hcorridor hterminal window q
      hfirst hprob i ξ
  have hsum :
      pathGenerationChildMeanOffDiagonal φ μ n
        (corridor.indicator fun _ => (1 : ℝ≥0∞)) x ξ ≤
        ∑' i, ∑' j, if i ≠ j then
          (K * realizedPotentialWeight φ (-1) ξ i) *
            (K * realizedPotentialWeight φ (-1) ξ j)
          else 0 := by
    unfold pathGenerationChildMeanOffDiagonal
    change (∑' i, ∑' j, if i ≠ j then childMean i * childMean j else 0) ≤ _
    refine tsum_le_tsum (fun i => tsum_le_tsum (fun j => ?_))
    split_ifs with hij
    · exact mul_le_mul' (hchild i) (hchild j)
    · exact le_rfl
  exact hsum.trans
    (ennreal_tsum_offDiagonal_mul_le_crossPotentialWeight_of_childMomentBound
      φ ξ K (fun i => K * realizedPotentialWeight φ (-1) ξ i) (fun i => le_rfl))

/-- The first-window continuation probability for the absolute position
corridor is the normalized closed-grid probability at initial point
`(x + y) / scale n`. This discharges the `hprob` input of
`pathGenerationChildMeanOffDiagonal_le_of_uniform_corridor` from the
stable-domain closed-grid upper bound. -/
theorem tiltedIncrementFieldLaw_prependHistory_corridor_le_of_closedGrid
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (n : ℕ) (x y : ℝ) (initialWindow : Set ℝ)
    (lower upper : unitInterval → ℝ) (scale : ℕ → ℝ) (q : ℝ≥0∞)
    (hx : x ∈ initialWindow)
    (hclosed : (tiltedIncrementFieldLaw φ μ)
      (closedGridCorridorEvent lower upper scale n ((x + y) / scale n)) ≤ q) :
    (tiltedIncrementFieldLaw φ μ)
      {increment | prependHistory x (history n (x + y) increment) ∈
        {p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}} ≤ q := by
  have heq : {increment : ℕ → ℝ |
      prependHistory x (history n (x + y) increment) ∈
        {p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}} =
      {increment : ℕ → ℝ |
        increment ∈ closedGridCorridorEvent lower upper scale n
          ((x + y) / scale n)} := by
    ext increment
    change (prependHistory x (history n (x + y) increment) ∈
        {p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}) ↔
      increment ∈ closedGridCorridorEvent lower upper scale n ((x + y) / scale n)
    rw [ProbabilityTheory.RandomWalk.prependHistory_history_mem_div_corridor_iff
      lower upper scale n initialWindow x y increment]
    simp [hx]
  rw [heq]
  exact hclosed

/-- Uniform off-diagonal continuation bound from the normalized closed-grid
probability: if every closed-grid corridor probability is at most `q`, the
ordered off-diagonal continuation mean of the absolute position corridor is at
most `(exp (upper 1 · scale n - x) · q)^2` times the cross-child weight. -/
theorem pathGenerationChildMeanOffDiagonal_le_of_closedGrid
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    {n : ℕ} (hn : 0 < n) (x : ℝ) (initialWindow : Set ℝ)
    (hinit : MeasurableSet initialWindow)
    (lower upper : unitInterval → ℝ) (scale : ℕ → ℝ) (q : ℝ≥0∞)
    (hscale : 0 < scale n) (hx : x ∈ initialWindow)
    (hclosed : ∀ z : ℝ, (tiltedIncrementFieldLaw φ μ)
      (closedGridCorridorEvent lower upper scale n z) ≤ q)
    (ξ : Step ℕ X) :
    pathGenerationChildMeanOffDiagonal φ μ n
      ({p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
        ∀ k : Fin (n + 1), p k.succ / scale n ∈
          Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
            (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}.indicator
        (fun _ => (1 : ℝ≥0∞))) x ξ ≤
      (ENNReal.ofReal (Real.exp
        (upper (Set.projIcc 0 1 zero_le_one 1) * scale n - x)) * q) ^ 2 *
        crossPotentialWeight φ (-1) ξ := by
  classical
  let corridor : Set (Fin (n + 2) → ℝ) :=
    {p | p ⟨0, by omega⟩ ∈ initialWindow ∧
      ∀ k : Fin (n + 1), p k.succ / scale n ∈
        Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
          (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}
  let terminalUpper : ℝ := upper (Set.projIcc 0 1 zero_le_one 1) * scale n
  let window : Set ℝ :=
    Set.Icc (lower (Set.projIcc 0 1 zero_le_one 0) * scale n)
      (upper (Set.projIcc 0 1 zero_le_one 0) * scale n)
  have hcorridor : MeasurableSet corridor := by
    have h0 : Measurable (fun p : Fin (n + 2) → ℝ => p ⟨0, by omega⟩) :=
      measurable_pi_apply _
    have htail : MeasurableSet {p : Fin (n + 2) → ℝ |
        ∀ k : Fin (n + 1), p k.succ / scale n ∈
          Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
            (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))} := by
      rw [show {p : Fin (n + 2) → ℝ |
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))} =
          ⋂ k : Fin (n + 1),
            (fun p : Fin (n + 2) → ℝ => p k.succ / scale n) ⁻¹'
              Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
                (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n))) from by
        ext p
        simp [Set.mem_iInter]]
      exact MeasurableSet.iInter fun k : Fin (n + 1) =>
        measurableSet_Icc.preimage
          ((measurable_pi_apply k.succ).div measurable_const)
    exact (hinit.preimage h0).inter htail
  have hnn : ((n : ℝ) / n) = 1 := by
    rw [div_self]; positivity
  have h0n : ((0 : ℝ) / n) = 0 := by simp
  have hterminal : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ terminalUpper := by
    intro p hp
    have h := hp.2 ⟨n, Nat.lt_succ_self n⟩
    have hidx : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) : ℝ) = n := rfl
    rw [hidx, hnn] at h
    have hidx2 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ =
        (⟨n + 1, by omega⟩ : Fin (n + 2)) := rfl
    rw [hidx2] at h
    simpa only [terminalUpper] using (div_le_iff₀ hscale).mp h.2
  have hfirst : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window := by
    intro p hp
    have h := hp.2 ⟨0, Nat.succ_pos n⟩
    have hidx : ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) : ℝ) = 0 := by simp
    rw [hidx, h0n] at h
    have hidx2 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).succ =
        (⟨1, by omega⟩ : Fin (n + 2)) := rfl
    rw [hidx2] at h
    simp only [window, Set.mem_Icc]
    exact ⟨(le_div_iff₀ hscale).mp h.1, (div_le_iff₀ hscale).mp h.2⟩
  exact pathGenerationChildMeanOffDiagonal_le_of_uniform_corridor φ μ hboundary n x
    terminalUpper corridor hcorridor hterminal window q hfirst
    (fun y _ => tiltedIncrementFieldLaw_prependHistory_corridor_le_of_closedGrid
      φ μ n x y initialWindow lower upper scale q hx (hclosed ((x + y) / scale n)))
    ξ

/-- Eventual version of `pathGenerationChildMeanOffDiagonal_le_of_closedGrid`:
if the normalized closed-grid corridor probability is eventually bounded by
`q n` at every initial point and the terminal level is eventually below `U n`,
then the off-diagonal continuation mean is eventually bounded by
`(exp (U n - x) · q n)^2` times the cross-child weight, uniformly over the
initial point and window. -/
theorem eventually_pathGenerationChildMeanOffDiagonal_le_of_closedGrid
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (lower upper : unitInterval → ℝ) (scale : ℕ → ℝ) (q : ℕ → ℝ≥0∞)
    (U : ℕ → ℝ)
    (hclosed : ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, (tiltedIncrementFieldLaw φ μ)
      (closedGridCorridorEvent lower upper scale n z) ≤ q n)
    (hU : ∀ᶠ n : ℕ in Filter.atTop,
      upper (Set.projIcc 0 1 zero_le_one 1) * scale n ≤ U n)
    (ξ : Step ℕ X) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (x : ℝ) (initialWindow : Set ℝ),
      MeasurableSet initialWindow → x ∈ initialWindow → 0 < n → 0 < scale n →
      pathGenerationChildMeanOffDiagonal φ μ n
        (({p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}).indicator
          (fun _ => (1 : ℝ≥0∞))) x ξ ≤
        (ENNReal.ofReal (Real.exp (U n - x)) * q n) ^ 2 *
          crossPotentialWeight φ (-1) ξ := by
  filter_upwards [hclosed, hU] with n hc hUn
  intro x initialWindow hinit hx hnpos hscale
  calc pathGenerationChildMeanOffDiagonal φ μ n
        (({p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}).indicator
          (fun _ => (1 : ℝ≥0∞))) x ξ
      ≤ (ENNReal.ofReal (Real.exp
          (upper (Set.projIcc 0 1 zero_le_one 1) * scale n - x)) * q n) ^ 2 *
          crossPotentialWeight φ (-1) ξ :=
        pathGenerationChildMeanOffDiagonal_le_of_closedGrid φ μ hboundary hnpos x
          initialWindow hinit lower upper scale (q n) hscale hx hc ξ
    _ ≤ (ENNReal.ofReal (Real.exp (U n - x)) * q n) ^ 2 *
          crossPotentialWeight φ (-1) ξ := by
        gcongr

section StableDomainInstantiation

open _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology

/-- The moving continuation estimate with the raw stable clock of the
stable-domain closed-grid theorem: eventually in `n`, uniformly over the
initial point and window, the off-diagonal continuation mean is at most
`(exp (U_n - x) · exp (D n / κ_n))^2` times the cross-child weight, where
`κ_n = stableScaleTime α ν (scale n)`. -/
theorem eventually_pathGenerationChildMeanOffDiagonal_le_of_stableDomain
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    [IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ)]
    {α d C D : ℝ} {normalization scale : ℕ → ℝ}
    (μlim : Measure ℝ) [IsProbabilityMeasure μlim]
    {R : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure R]
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    (hDOA : IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) μlim
      normalization (fun _ => 0))
    (hd : 0 < d)
    (hclock : Filter.Tendsto (fun n : ℕ =>
      stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (normalization n) /
        (n : ℝ)) Filter.atTop (nhds d))
    (hEscape : HasStableProcessEscapeRate α μlim R C)
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D)
    (ξ : Step ℕ X) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ℝ) (initialWindow : Set ℝ),
      MeasurableSet initialWindow → x ∈ initialWindow → 0 < n → 0 < scale n →
      pathGenerationChildMeanOffDiagonal φ μ n
        (({p : Fin (n + 2) → ℝ | p ⟨0, by omega⟩ ∈ initialWindow ∧
          ∀ k : Fin (n + 1), p k.succ / scale n ∈
            Set.Icc ((lower : unitInterval → ℝ)
                (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
              ((upper : unitInterval → ℝ)
                (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))}).indicator
          (fun _ => (1 : ℝ≥0∞))) x ξ ≤
        (ENNReal.ofReal (Real.exp
            ((upper : unitInterval → ℝ) (Set.projIcc 0 1 zero_le_one 1) * scale n - x)) *
          ENNReal.ofReal (Real.exp (D * (n : ℝ) /
            stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (scale n)))) ^ 2 *
          crossPotentialWeight φ (-1) ξ := by
  refine (BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_closedGridProbability_le_exp_of_stableDomain
    (ν := tiltedPotentialLaw φ (-1) μ) hsmall hDOA hd hclock hEscape lower upper
    hw hD).mono ?_
  intro n hn x initialWindow hinit hx hnpos hscale
  refine pathGenerationChildMeanOffDiagonal_le_of_closedGrid φ μ hboundary hnpos x
    initialWindow hinit (⇑lower) (⇑upper) scale _ hscale hx ?_ ξ
  intro z
  exact hn z

end StableDomainInstantiation

end ProbabilityTheory.BranchingRandomWalk.Spine
