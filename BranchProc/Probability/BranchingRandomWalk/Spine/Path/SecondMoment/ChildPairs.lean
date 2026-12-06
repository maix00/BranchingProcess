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
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.ChildContinuation

namespace BranchProc

/-!
# Cross-child continuation bounds for the root-split MRCA term

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationChildMean_offDiagonal_le_crossPotentialWeight`:
  if all shifted-spine corridor probabilities on a first-step window are at
  most $q$, then the ordered sum of distinct-child continuation means is at
  most $(e^{u-x}q)^2$ times `crossPotentialWeight φ (-1) ξ`.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_pathGenerationChildMean_offDiagonal_le_crossPotentialWeight`:
  integrating the same estimate over the root-step law bounds the expected
  ordered off-diagonal contribution by $(e^{u-x}q)^2$ times the integral of
  `crossPotentialWeight φ (-1)`.

These are the cross-child estimates used for the root-split term in Wang
Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite
Offspring* (master's thesis, Fudan University, 2026), Chapter 4, Lemma 4.5.
The shared conditional-observable estimates are public reusable mathematics
in the sibling `ChildContinuation` module.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.Branching
open Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.RandomWalk

/-- The root's ordered off-diagonal continuation terms are controlled by the
cross-child exponential weight once the shifted spine corridor probabilities
have a uniform bound. This is the fixed-ancestor estimate in Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*
(master's thesis, Fudan University, 2026), Chapter 4, Lemma 4.5. -/
theorem pathGenerationChildMean_offDiagonal_le_crossPotentialWeight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x terminalUpper : ℝ)
    (corridor : Set (Fin (n + 2) → ℝ))
    (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n + 1, by omega⟩ ≤ terminalUpper)
    (window : Set ℝ)
    (q : ℝ≥0∞)
    (hfirst : ∀ history ∈ corridor,
      history ⟨1, by omega⟩ ∈ window)
    (hprob : ∀ y : ℝ, x + y ∈ window →
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q)
    (ξ : Step ℕ X) :
    (∑' i, ∑' j, if i ≠ j then
      (∫⁻ η, pathGenerationChildObservable φ n
        (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
        ∂offspringFieldLaw μ) *
      (∫⁻ ζ, pathGenerationChildObservable φ n
        (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ ζ
        ∂offspringFieldLaw μ)
      else 0) ≤
        (ENNReal.ofReal (Real.exp (terminalUpper - x)) * q) ^ 2 *
          crossPotentialWeight φ (-1) ξ := by
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (terminalUpper - x)) * q
  let m : ℕ → ℝ≥0∞ := fun i =>
    ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
      ∂offspringFieldLaw μ
  have hm (i : ℕ) : m i ≤ K * realizedPotentialWeight φ (-1) ξ i := by
    simpa [m, K] using
      lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight
        φ μ hboundary n x terminalUpper corridor hcorridor hterminal
        window q hfirst hprob i ξ
  simpa [K, m] using
    ennreal_tsum_offDiagonal_mul_le_crossPotentialWeight_of_childMomentBound
      φ ξ K m hm

/-- Integrating the fixed-ancestor off-diagonal estimate over the root step
gives the expected cross-child contribution in the MRCA decomposition. -/
theorem lintegral_pathGenerationChildMean_offDiagonal_le_crossPotentialWeight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x terminalUpper : ℝ)
    (corridor : Set (Fin (n + 2) → ℝ))
    (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n + 1, by omega⟩ ≤ terminalUpper)
    (window : Set ℝ)
    (q : ℝ≥0∞)
    (hfirst : ∀ history ∈ corridor,
      history ⟨1, by omega⟩ ∈ window)
    (hprob : ∀ y : ℝ, x + y ∈ window →
      (tiltedIncrementFieldLaw φ μ)
        {increment | prependHistory x
          (ProbabilityTheory.RandomWalk.history n (x + y) increment) ∈
            corridor} ≤ q) :
    (∑' i, ∑' j, if i ≠ j then
      ∫⁻ ξ, (∫⁻ η, pathGenerationChildObservable φ n
        (corridor.indicator fun _ => (1 : ℝ≥0∞)) x i ξ η
        ∂offspringFieldLaw μ) *
        (∫⁻ ζ, pathGenerationChildObservable φ n
          (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ ζ
          ∂offspringFieldLaw μ) ∂μ
      else 0) ≤
        (ENNReal.ofReal (Real.exp (terminalUpper - x)) * q) ^ 2 *
          (∫⁻ ξ, crossPotentialWeight φ (-1) ξ ∂μ) := by
  let F : (Fin (n + 2) → ℝ) → ℝ≥0∞ :=
    corridor.indicator fun _ => (1 : ℝ≥0∞)
  let childMean (i : ℕ) (ξ : Step ℕ X) : ℝ≥0∞ :=
    ∫⁻ η, pathGenerationChildObservable φ n F x i ξ η
      ∂offspringFieldLaw μ
  let offTerm (i j : ℕ) (ξ : Step ℕ X) : ℝ≥0∞ :=
    if i ≠ j then childMean i ξ * childMean j ξ else 0
  have hF : Measurable F := measurable_const.indicator hcorridor
  have hchildMean (i : ℕ) : Measurable (childMean i) := by
    apply Measurable.lintegral_prod_right
    simpa [F] using pathGenerationChildObservable_measurable
      φ n (corridor.indicator fun _ => (1 : ℝ≥0∞))
      (measurable_const.indicator hcorridor) x i
  have hoffTerm (i j : ℕ) : Measurable (offTerm i j) := by
    by_cases hij : i ≠ j
    · simp only [offTerm, ite_eq_left hij]
      exact (hchildMean i).mul (hchildMean j)
    · have hEq : i = j := by
        by_contra hne
        exact hij hne
      simp [offTerm, hEq]
  have hoffInner (i : ℕ) :
      Measurable (fun ξ => ∑' j, offTerm i j ξ) := by
    apply Measurable.tsum
    intro j
    exact hoffTerm i j
  have hoffSum : Measurable (fun ξ => ∑' i, ∑' j, offTerm i j ξ) := by
    apply Measurable.tsum
    intro i
    exact hoffInner i
  have hoffInnerIntegral (i : ℕ) :
      (∫⁻ ξ, ∑' j, offTerm i j ξ ∂μ) =
        ∑' j, ∫⁻ ξ, offTerm i j ξ ∂μ := by
    rw [lintegral_tsum]
    intro j
    exact (hoffTerm i j).aemeasurable
  have hoffIntegral :
      (∫⁻ ξ, ∑' i, ∑' j, offTerm i j ξ ∂μ) =
        ∑' i, ∑' j, ∫⁻ ξ, offTerm i j ξ ∂μ := by
    rw [lintegral_tsum]
    · apply tsum_congr
      intro i
      exact hoffInnerIntegral i
    · intro i
      exact (hoffInner i).aemeasurable
  have hoffTermIntegral (i j : ℕ) :
      (∫⁻ ξ, offTerm i j ξ ∂μ) =
        if i ≠ j then ∫⁻ ξ, childMean i ξ * childMean j ξ ∂μ else 0 := by
    by_cases hij : i ≠ j
    · simp [offTerm, hij]
    · have hEq : i = j := by
        by_contra hne
        exact hij hne
      simp [offTerm, hEq]
  have hsum :
      (∑' i, ∑' j, if i ≠ j then
        ∫⁻ ξ, childMean i ξ * childMean j ξ ∂μ else 0) =
        ∫⁻ ξ, ∑' i, ∑' j, offTerm i j ξ ∂μ := by
    calc
      _ = ∑' i, ∑' j, ∫⁻ ξ, offTerm i j ξ ∂μ := by
        apply tsum_congr
        intro i
        apply tsum_congr
        intro j
        rw [hoffTermIntegral]
      _ = ∫⁻ ξ, ∑' i, ∑' j, offTerm i j ξ ∂μ := hoffIntegral.symm
  have hpointwise (ξ : Step ℕ X) :
      (∑' i, ∑' j, offTerm i j ξ) ≤
        (ENNReal.ofReal (Real.exp (terminalUpper - x)) * q) ^ 2 *
          crossPotentialWeight φ (-1) ξ := by
    simpa [offTerm, childMean, F] using
      pathGenerationChildMean_offDiagonal_le_crossPotentialWeight
        φ μ hboundary n x terminalUpper corridor hcorridor hterminal
        window q hfirst hprob ξ
  have hbound := calc
      (∑' i, ∑' j, if i ≠ j then
        ∫⁻ ξ, childMean i ξ * childMean j ξ ∂μ else 0) ≤
          ∫⁻ ξ, (ENNReal.ofReal (Real.exp (terminalUpper - x)) * q) ^ 2 *
            crossPotentialWeight φ (-1) ξ ∂μ := by
        rw [hsum]
        exact lintegral_mono hpointwise
      _ = (ENNReal.ofReal (Real.exp (terminalUpper - x)) * q) ^ 2 *
          (∫⁻ ξ, crossPotentialWeight φ (-1) ξ ∂μ) := by
        rw [lintegral_const_mul _ (crossPotentialWeight_measurable φ (-1))]
  simpa [F, childMean] using hbound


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
  unfold pathGenerationChildMeanOffDiagonal
  exact pathGenerationChildMean_offDiagonal_le_crossPotentialWeight φ μ hboundary n x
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
