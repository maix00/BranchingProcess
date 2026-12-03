/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Identity
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.FamilySelection
public import BranchProc.Probability.BranchingRandomWalk.Spine.RandomWalk.Basic

public import Mathlib.Basic.Countable.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

namespace BranchProc

/-!
# One-root path events and the spine walk

This file records the many-to-one estimate for an arbitrary measurable
finite-history corridor. It is the first-moment input used when bounding the
number of particles whose ancestral paths satisfy the prescribed corridor
condition in a branching random walk.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measure_hasPathHistoryIn_selectFamily_le`:
  `P_(μ.map(selectFamily A))(H_C) ≤ P_μ(H_C)` for every measurable family
  event `A` and finite-history corridor `C`, without moment assumptions.

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.hasPathHistoryIn` is the event that some surviving generation-$n$ address
  has its complete ancestral history in the specified set.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measurableSet_hasPathHistoryIn` proves this event measurable when the
  history set is measurable and the address type is countable.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measure_hasPathHistoryIn_le_exp_mul_spineProbability` bounds its
  probability by $e^{b-x}$ times the tilted-spine probability of the same
  history event, assuming every history in the event has terminal value at
  most $b$.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.RandomWalk

/-- There is a surviving particle at generation `n` whose ancestral history
belongs to `corridor`. -/
def hasPathHistoryIn {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (initial : ℝ)
    (corridor : Set (Fin (n + 1) → ℝ)) : Set (StepField ι X) :=
  {ω | ∃ u : TreeNode ι, u.length = n ∧ surviveAlong ω [] u ∧
    Spine.pathHistory φ n initial ω u ∈ corridor}

theorem measurableSet_hasPathHistoryIn
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (initial : ℝ)
    (corridor : Set (Fin (n + 1) → ℝ)) (hcorridor : MeasurableSet corridor) :
    MeasurableSet (hasPathHistoryIn (ι := ι) φ n initial corridor) := by
  rw [show hasPathHistoryIn (ι := ι) φ n initial corridor =
      ⋃ u : TreeNode ι,
        {ω | u.length = n ∧ surviveAlong ω [] u ∧
          Spine.pathHistory φ n initial ω u ∈ corridor} by
    ext ω
    simp [hasPathHistoryIn]]
  apply MeasurableSet.iUnion
  intro u
  have hlength : MeasurableSet {ω : StepField ι X | u.length = n} := by
    by_cases hu : u.length = n <;> simp [hu]
  have hsurvive : MeasurableSet {ω : StepField ι X | surviveAlong ω [] u} :=
    Spine.measurableSet_surviveAlong (X := X) [] u
  have hcorridor' : MeasurableSet
      {ω : StepField ι X | Spine.pathHistory φ n initial ω u ∈ corridor} :=
    hcorridor.preimage (Spine.pathHistory_measurable φ n initial u)
  rw [show {ω : StepField ι X | u.length = n ∧ surviveAlong ω [] u ∧
      Spine.pathHistory φ n initial ω u ∈ corridor} =
      {ω | u.length = n} ∩ {ω | surviveAlong ω [] u} ∩
        {ω | Spine.pathHistory φ n initial ω u ∈ corridor} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]]
  exact (hlength.inter hsurvive).inter hcorridor'

/-- Whole-family selection can only remove surviving paths; every retained
ancestral position is unchanged. No normalization or moment assumption is used. -/
theorem measure_hasPathHistoryIn_selectFamily_le
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    {accepted : Set (Step ι X)} (ha : MeasurableSet accepted)
    (n : ℕ) (initial : ℝ) (corridor : Set (Fin (n + 1) → ℝ))
    (hcorridor : MeasurableSet corridor) :
    offspringFieldLaw (μ.map (Step.selectFamily accepted))
      (hasPathHistoryIn (ι := ι) φ n initial corridor) ≤
      offspringFieldLaw μ (hasPathHistoryIn (ι := ι) φ n initial corridor) := by
  have hm : Measurable (fun field : StepField ι X =>
      fun u => Step.selectFamily accepted (field u)) :=
    measurable_pi_iff.mpr fun _ =>
      (Step.selectFamily_measurable ha).comp (measurable_pi_apply _)
  rw [← offspringFieldLaw_map_selectFamily μ ha,
    Measure.map_apply hm (measurableSet_hasPathHistoryIn φ n initial corridor hcorridor)]
  apply measure_mono
  rintro field ⟨u, hu, hs, hp⟩
  refine ⟨u, hu, (surviveAlong_selectFamily_iff accepted field [] u).mp hs |>.1, ?_⟩
  rwa [pathHistory_selectFamily_eq_of_survive φ accepted n initial field u hs] at hp

/-- A one-root many-to-one estimate for an arbitrary finite-history event.
The terminal upper bound controls the reciprocal exponential weight in the
unweighted branching formula. -/
theorem measure_hasPathHistoryIn_le_exp_mul_spineProbability
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X)
    (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (initial terminalUpper : ℝ)
    (corridor : Set (Fin (n + 1) → ℝ))
      (hcorridor : MeasurableSet corridor)
    (hterminal : ∀ history ∈ corridor,
      history ⟨n, Nat.lt_succ_self n⟩ ≤ terminalUpper) :
    (offspringFieldLaw μ) (hasPathHistoryIn (ι := ι) φ n initial corridor) ≤
      ENNReal.ofReal (Real.exp (terminalUpper - initial)) *
        (tiltedIncrementFieldLaw φ μ)
          {increment | ProbabilityTheory.RandomWalk.history n initial increment ∈
            corridor} := by
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := corridor.indicator fun _ => 1
  let spineEvent : Set (ℕ → ℝ) :=
    {increment | ProbabilityTheory.RandomWalk.history n initial increment ∈
      corridor}
  have hF : Measurable F := measurable_const.indicator hcorridor
  have hspineEvent : MeasurableSet spineEvent :=
    hcorridor.preimage (ProbabilityTheory.RandomWalk.history_measurable n initial)
  have htilted : IsProbabilityMeasure (tiltedIncrementFieldLaw φ μ) :=
    Spine.tiltedIncrementFieldLaw_isProbability φ μ hboundary
  let _ : IsProbabilityMeasure (tiltedIncrementFieldLaw φ μ) := htilted
  have hpathCount : ∀ ω : StepField ι X,
      (hasPathHistoryIn (ι := ι) φ n initial corridor).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ≤ Spine.pathGeneration φ n F initial ω := by
    intro ω
    by_cases hω : ω ∈ hasPathHistoryIn (ι := ι) φ n initial corridor
    · obtain ⟨u, hu, hsurvive, hcorridorPath⟩ := hω
      have hterm : Spine.pathGenerationTerm φ n F initial u ω = 1 := by
        simp [Spine.pathGenerationTerm, Set.indicator, hu, hsurvive, F,
          hcorridorPath]
      have hleft :
          (hasPathHistoryIn (ι := ι) φ n initial corridor).indicator
            (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
        have hmem : ω ∈ hasPathHistoryIn (ι := ι) φ n initial corridor :=
          ⟨u, hu, hsurvive, hcorridorPath⟩
        simp [Set.indicator, hmem]
      rw [hleft]
      rw [Spine.pathGeneration]
      calc
        (1 : ℝ≥0∞) = Spine.pathGenerationTerm φ n F initial u ω := hterm.symm
        _ ≤ ∑' p : TreeNode ι,
            Spine.pathGenerationTerm φ n F initial p ω :=
          ENNReal.le_tsum (f := fun p =>
            Spine.pathGenerationTerm φ n F initial p ω) u
    · simp [Set.indicator, hω]
  have hset : MeasurableSet
      (hasPathHistoryIn (ι := ι) φ n initial corridor) :=
    measurableSet_hasPathHistoryIn φ n initial corridor hcorridor
  have hterminalPath (increment : ℕ → ℝ)
      (hevent : increment ∈ spineEvent) :
      AdditivePath.displacement n increment ≤ terminalUpper - initial := by
    have h := hterminal (ProbabilityTheory.RandomWalk.history n initial increment)
      (by simpa [spineEvent] using hevent)
    rw [ProbabilityTheory.RandomWalk.history_last,
      AdditivePath.fromIncrements_apply] at h
    linarith
  calc
    (offspringFieldLaw μ)
        (hasPathHistoryIn (ι := ι) φ n initial corridor) =
      ∫⁻ ω, (hasPathHistoryIn (ι := ι) φ n initial corridor).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂offspringFieldLaw μ := by
          rw [lintegral_indicator_const hset]
          simp
    _ ≤ ∫⁻ ω, Spine.pathGeneration φ n F initial ω ∂offspringFieldLaw μ :=
      lintegral_mono hpathCount
    _ = ∫⁻ increment,
          ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
            F (ProbabilityTheory.RandomWalk.history n initial increment)
          ∂tiltedIncrementFieldLaw φ μ :=
      Spine.pathManyToOneCore φ μ hboundary n hF initial
    _ ≤ ∫⁻ increment,
          ENNReal.ofReal (Real.exp (terminalUpper - initial)) *
            spineEvent.indicator (fun _ => (1 : ℝ≥0∞)) increment
          ∂tiltedIncrementFieldLaw φ μ := by
      apply lintegral_mono
      intro increment
      change ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
          F (ProbabilityTheory.RandomWalk.history n initial increment) ≤
        ENNReal.ofReal (Real.exp (terminalUpper - initial)) *
          spineEvent.indicator (fun _ => (1 : ℝ≥0∞)) increment
      by_cases hevent : increment ∈ spineEvent
      · have hhistory : ProbabilityTheory.RandomWalk.history n initial increment ∈
            corridor := by
          simpa [spineEvent] using hevent
        have hexp : ENNReal.ofReal
              (Real.exp (AdditivePath.displacement n increment)) ≤
            ENNReal.ofReal (Real.exp (terminalUpper - initial)) :=
          ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (hterminalPath increment hevent))
        have htest : F (ProbabilityTheory.RandomWalk.history n initial increment) = 1 := by
          change corridor.indicator (fun _ => (1 : ℝ≥0∞))
            (ProbabilityTheory.RandomWalk.history n initial increment) = 1
          rw [Set.indicator_of_mem hhistory]
        have hindicator : spineEvent.indicator (fun _ => (1 : ℝ≥0∞)) increment = 1 := by
          simp [Set.indicator, hevent]
        rw [htest, hindicator]
        simpa using hexp
      · have hhistory : ProbabilityTheory.RandomWalk.history n initial increment ∉
            corridor := by
          intro h
          exact hevent (by simpa [spineEvent] using h)
        have htest : F (ProbabilityTheory.RandomWalk.history n initial increment) = 0 := by
          change corridor.indicator (fun _ => (1 : ℝ≥0∞))
            (ProbabilityTheory.RandomWalk.history n initial increment) = 0
          rw [Set.indicator_of_notMem hhistory]
        have hindicator : spineEvent.indicator (fun _ => (1 : ℝ≥0∞)) increment = 0 := by
          simp [Set.indicator, hevent]
        rw [htest, hindicator]
        simp
    _ = ENNReal.ofReal (Real.exp (terminalUpper - initial)) *
          (tiltedIncrementFieldLaw φ μ) spineEvent := by
      rw [lintegral_const_mul _ (measurable_const.indicator hspineEvent)]
      rw [lintegral_indicator_const hspineEvent]
      simp

end ProbabilityTheory.BranchingRandomWalk.Spine

end
