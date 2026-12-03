/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.ParameterizedRootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Roots.Nonempty

namespace BranchProc
/-!
# Measurable endpoint minimum

The minimum endpoint of the totalized first-`N` selected population is
defined to be zero when that population is empty. Under the branching
assumptions used for the speed theorem, emptiness has probability zero, so
this totalization agrees almost surely with the ordinary finite-population
minimum.

## Public declarations

Let \(P_H(\omega)\) be the selected population at generation \(H\), and
\(X_H(\omega,p)\) its endpoint position. The totalized minimum and its
endpoint-below event satisfy
\[
M_H(\omega)=
\begin{cases}
\min_{p\in P_H(\omega)}X_H(\omega,p),&P_H(\omega)\ne\varnothing,\\
0,&P_H(\omega)=\varnothing,
\end{cases}
\qquad
M_H(\omega)\le x
\iff
\omega\in E_{H,x}\ \lor\
(P_H(\omega)=\varnothing\land 0\le x).
\]

The declarations in
`ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation` are:

- `firstNSelectedEndpointMinimum m N H`: the minimum of the generation-`H`
  selected endpoint positions, with value zero when the selected population
  is empty.
- `firstNSelectedEndpointMinimum_eq_endpointWithParameter_zero` identifies the
  same minimum $M_H$ with the parameterized endpoint at the zero initial vector.
- `firstNSelectedEndpointMinimum_eq_inf'_of_nonempty`: on a nonempty
  selected population, this value is its `Finset.inf'` endpoint position.
- `firstNSelectedEndpointMinimum_le_iff`: for every `x`,
  `M(field) ≤ x` iff the endpoint-below event holds or the population is
  empty and `0 ≤ x`.
- `measurable_firstNSelectedEndpointMinimum`: the totalized endpoint
  minimum is measurable.
- `firstNSelectedEndpointMinimum_eq_population_inf'_ae`: for `m,N>0`,
  boundary normalization, and nonempty offspring support, almost surely the
  totalized value equals the population `inf'`.
- `firstNSelectedEndpointMinimum_le_iff_endpointBelow_ae`: under the same
  assumptions, almost surely
  `field ∈ firstNSelectedEndpointBelow m N H x ↔ M(field) ≤ x`.

Here `M(field) = firstNSelectedEndpointMinimum m N H field`; the
probability-one conclusions use the finite-root product law.
-/

open _root_.MeasureTheory

@[expose] public section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris

/-- The minimum endpoint among the generation-`H` first-`N` selected
population. The value on an empty population is set to zero. -/
noncomputable def firstNSelectedEndpointMinimum (m N H : ℕ)
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (field : FiniteRootStepField m ℕ ℝ) : ℝ := by
  classical
  let population := firstNSelectedPopulation m N H field
  exact if h : population.Nonempty then
    population.inf' h (fun p =>
      RootIndexed.position (fun _ : Fin m => (0 : ℝ)) id field p.1 p.2)
  else 0

/-- At the zero initial configuration the two endpoint representations agree. -/
theorem firstNSelectedEndpointMinimum_eq_endpointWithParameter_zero
    (m N H : ℕ) [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (field : FiniteRootStepField m ℕ ℝ) :
    firstNSelectedEndpointMinimum m N H field =
      RootIndexed.selectedPopulationEndpointWithParameter m N H ((fun _ => 0), field) := by
  classical
  have hpop : RootIndexed.selectedPopulationWithParameter m N H ((fun _ => 0), field) =
      firstNSelectedPopulation m N H field := by
    unfold RootIndexed.selectedPopulationWithParameter firstNSelectedPopulation
    congr 1
  unfold firstNSelectedEndpointMinimum RootIndexed.selectedPopulationEndpointWithParameter
  rw [hpop]
  dsimp only
  by_cases h : (firstNSelectedPopulation m N H field).Nonempty
  · rw [dite_eq_left h, dite_eq_left h]
    apply Finset.inf'_congr h rfl
    intro p hp
    have hd := RootIndexed.selectedPopulationTotalized_depth N Finset.univ
      (fun _ => (0 : ℝ)) id id H field p hp
    exact (RootIndexed.observedPositionAtGeneration_eq (fun _ => (0 : ℝ)) id id H field p hd).symm
  · rw [dite_eq_right h, dite_eq_right h]

theorem firstNSelectedEndpointMinimum_eq_inf'_of_nonempty
    (m N H : ℕ)
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (field : FiniteRootStepField m ℕ ℝ)
    (hpopulation : (firstNSelectedPopulation m N H field).Nonempty) :
    firstNSelectedEndpointMinimum m N H field =
      (firstNSelectedPopulation m N H field).inf' hpopulation
        (fun p => RootIndexed.position (fun _ : Fin m => (0 : ℝ))
          id field p.1 p.2) := by
  classical
  simp [firstNSelectedEndpointMinimum, hpopulation]

theorem firstNSelectedEndpointMinimum_le_iff
    (m N H : ℕ)
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (field : FiniteRootStepField m ℕ ℝ) (x : ℝ) :
    firstNSelectedEndpointMinimum m N H field ≤ x ↔
      field ∈ firstNSelectedEndpointBelow m N H x ∨
        (¬ (firstNSelectedPopulation m N H field).Nonempty ∧ 0 ≤ x) := by
  classical
  unfold firstNSelectedEndpointMinimum
  dsimp only
  by_cases h : (firstNSelectedPopulation m N H field).Nonempty
  · rw [dite_eq_left h, Finset.inf'_le_iff]
    constructor
    · intro hmin
      exact Or.inl (by simpa [firstNSelectedEndpointBelow] using hmin)
    · intro hbelow
      rcases hbelow with hbelow | ⟨hfalse, _⟩
      · simpa [firstNSelectedEndpointBelow] using hbelow
      · exact False.elim (hfalse h)
  · rw [dite_eq_right h]
    constructor
    · intro hx
      exact Or.inr ⟨h, hx⟩
    · intro hx
      rcases hx with hbelow | ⟨_, hx⟩
      · simp only [firstNSelectedEndpointBelow] at hbelow
        rcases hbelow with ⟨p, hp, _⟩
        exact (h ⟨p, hp⟩).elim
      · exact hx

theorem measurable_firstNSelectedEndpointMinimum
    (m N H : ℕ)
    [MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)] :
    Measurable (firstNSelectedEndpointMinimum m N H) := by
  classical
  apply measurable_of_Iic
  intro x
  rw [show (firstNSelectedEndpointMinimum m N H) ⁻¹' Set.Iic x =
      firstNSelectedEndpointBelow m N H x ∪
        (if 0 ≤ x then
          {field : FiniteRootStepField m ℕ ℝ |
            ¬ (firstNSelectedPopulation m N H field).Nonempty}
        else ∅) by
    ext field
    rw [Set.mem_preimage, Set.mem_Iic]
    have hiff := firstNSelectedEndpointMinimum_le_iff m N H field x
    rw [hiff]
    by_cases hx : 0 ≤ x <;> simp [hx]]
  have hbelow : MeasurableSet (firstNSelectedEndpointBelow m N H x) :=
    measurableSet_firstNSelectedEndpointBelow m N H x
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    apply hbelow.union
    have hpopulation : Measurable (firstNSelectedPopulation m N H) :=
      firstNSelectedPopulation_measurable m N H
    have hempty : MeasurableSet
        {field : FiniteRootStepField m ℕ ℝ |
          ¬ (firstNSelectedPopulation m N H field).Nonempty} := by
      rw [show {field : FiniteRootStepField m ℕ ℝ |
          ¬ (firstNSelectedPopulation m N H field).Nonempty} =
          {field | firstNSelectedPopulation m N H field = ∅} by
        ext field
        simp [Finset.not_nonempty_iff_eq_empty]]
      exact hpopulation (measurableSet_singleton (∅ : Finset
        (RootIndexed.TreeNode (Fin m) ℕ)))
    exact hempty
  · rw [ite_eq_right hx]
    exact hbelow.union MeasurableSet.empty

theorem firstNSelectedEndpointMinimum_eq_population_inf'_ae
    (m N H : ℕ) (hm : 0 < m) (hN : 0 < N)
    [MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin m) ℕ)]
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1) :
    ∀ᵐ field ∂finiteRootStepFieldLaw μ m,
      ∃ hpopulation : (firstNSelectedPopulation m N H field).Nonempty,
        firstNSelectedEndpointMinimum m N H field =
          (firstNSelectedPopulation m N H field).inf' hpopulation
            (fun p => RootIndexed.position (fun _ : Fin m => (0 : ℝ))
              id field p.1 p.2) := by
  letI : DecidableEq (RootIndexed.TreeNode (Fin m) ℕ) := instDecidableEqProd
  filter_upwards [finiteRootStepFieldLaw_firstNSelectedPopulation_nonempty_ae
    m N hm hN μ hboundary hnonempty] with field hpopulation
  have hpopulation' : (firstNSelectedPopulation m N H field).Nonempty := by
    simpa [firstNSelectedPopulation] using hpopulation H
  exact ⟨hpopulation',
    firstNSelectedEndpointMinimum_eq_inf'_of_nonempty m N H field
      hpopulation'⟩

theorem firstNSelectedEndpointMinimum_le_iff_endpointBelow_ae
    (m N H : ℕ) (hm : 0 < m) (hN : 0 < N)
    [MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin m) ℕ)]
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1) (x : ℝ) :
    ∀ᵐ field ∂finiteRootStepFieldLaw μ m,
      (field ∈ firstNSelectedEndpointBelow m N H x ↔
        firstNSelectedEndpointMinimum m N H field ≤ x) := by
  letI : DecidableEq (RootIndexed.TreeNode (Fin m) ℕ) := instDecidableEqProd
  filter_upwards [finiteRootStepFieldLaw_firstNSelectedPopulation_nonempty_ae
    m N hm hN μ hboundary hnonempty] with field hpopulation
  have hpopulation' : (firstNSelectedPopulation m N H field).Nonempty := by
    simpa [firstNSelectedPopulation] using hpopulation H
  rw [firstNSelectedEndpointMinimum_le_iff]
  simp [hpopulation']

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation

end
