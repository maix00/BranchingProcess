/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Offspring.Count
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Minimum.Address
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Roots.Nonempty
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Trajectory.Population
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Trajectory.Lemmas.CapacityHit.Growth
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Trajectory.Lemmas.CapacityHit.Mark
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Combinatorics.BranchingWalk.Step.Basic

namespace BranchProc

/-!
# Hitting the capacity from a smaller initial population

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.finiteRootStepFieldLaw_ae_smallInitialPopulation_hits_capacity`:
  under supercriticality, almost-surely nonempty offspring, and boundary
  normalization, $0<m\le N$ implies the selected population reaches size $N$
  in finite time almost surely.

The actual selected population grows through recurrent split opportunities.
Once it reaches size $N$, the trajectory and fresh-field statements are
proved in the sibling modules under `Field/`.

-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.Filter
open scoped _root_.ENNReal

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.ProbabilityTheory

open ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Offspring

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma exists_eq_capacity_of_frequently_growing
    {N : ℕ} (populationSize : ℕ → ℕ) (split : ℕ → Prop)
    (hinitial : 0 < populationSize 0)
    (hcapacity : ∀ n, populationSize n ≤ N)
    (hmonotone : ∀ n, populationSize n ≤ populationSize (n + 1))
    (hgrowth : ∀ n, 0 < populationSize n → populationSize n < N →
      split n → populationSize n < populationSize (n + 1))
    (hfrequently : ∃ᶠ n in atTop, split n) :
    ∃ n, populationSize n = N := by
  have hmono : ∀ {m n}, m ≤ n → populationSize m ≤ populationSize n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n hmn ih =>
        exact le_trans ih (hmonotone n)
  have hpositive : ∀ n, 0 < populationSize n := by
    intro n
    exact lt_of_lt_of_le hinitial (hmono (Nat.zero_le n))
  have hreach : ∀ q, q ≤ N → ∃ n, q ≤ populationSize n := by
    intro q
    induction q with
    | zero =>
        intro _
        exact ⟨0, Nat.zero_le _⟩
    | succ q ih =>
        intro hq
        have hqN : q ≤ N := Nat.le_trans (Nat.le_succ q) hq
        obtain ⟨n, hn⟩ := ih hqN
        by_cases htarget : q + 1 ≤ populationSize n
        · exact ⟨n, htarget⟩
        · have hcurrent : populationSize n = q := by omega
          obtain ⟨m, hsplit, hnm⟩ :=
            (hfrequently.and_eventually (eventually_ge_atTop n)).exists
          have hge : q ≤ populationSize m := by
            exact hn.trans (hmono hnm)
          by_cases htargetAtM : q + 1 ≤ populationSize m
          · exact ⟨m, htargetAtM⟩
          · have hcurrentAtM : populationSize m = q := by omega
            have hqLtN : q < N := by omega
            have hnext := hgrowth m (hpositive m) (by omega) hsplit
            refine ⟨m + 1, ?_⟩
            omega
  obtain ⟨n, hn⟩ := hreach N le_rfl
  exact ⟨n, le_antisymm (hcapacity n) hn⟩

/-- Starting from any nonempty population of size at most N, the actual
root-indexed N-selection population reaches size N in finite time almost
surely. The only offspring assumptions are supercriticality and almost-sure
nonemptiness; boundary normalization is the existing admissibility hypothesis
for the selected process. -/
theorem finiteRootStepFieldLaw_ae_smallInitialPopulation_hits_capacity
    (m N : ℕ) (initialPosition : Fin m → ℝ) (hm : 0 < m) (hmN : m ≤ N)
    [MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ)]
    [MeasurableSingletonClass (Fin m × TreeNode ℕ)]
    [Countable (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1)
    (hsupercritical : (1 : ℝ≥0∞) <
      ∫⁻ ξ, (Step.childCount ξ : ℝ≥0∞) ∂μ) :
    ∀ᵐ field ∂finiteRootStepFieldLaw μ m,
      ∃ n, (smallInitialPopulation m N n initialPosition field).card = N := by
  have hN : 0 < N := lt_of_lt_of_le hm hmN
  have hgoodAE := RootIndexed.selectedPopulationTotalized_succ_spec_ae
    μ hboundary N Finset.univ initialPosition
  have hpopulationAE := RootIndexed.selectedPopulationTotalized_nonempty_ae N Finset.univ
        ⟨(⟨0, hm⟩ : Fin m), Finset.mem_univ _⟩ initialPosition hN μ hboundary hnonempty
  have hmarksAE := finiteRootStepFieldLaw_ae_all_of_measure_one
    nonemptySupport_measurable μ hnonempty m
  have hsplitAE := ae_frequently_smallInitialActiveSplitEvent
    m N initialPosition hm μ hsupercritical
  filter_upwards [hgoodAE, hpopulationAE, hmarksAE, hsplitAE]
    with field hgood hpopulation hmarks hsplit
  let populationSize : ℕ → ℕ := fun n =>
    (smallInitialPopulation m N n initialPosition field).card
  let split : ℕ → Prop := fun n =>
    field ∈ smallInitialActiveSplitEvent m N n initialPosition hm
  have hinitial : 0 < populationSize 0 := by
    simp [populationSize, smallInitialPopulation,
      RootIndexed.selectedPopulationTotalized_zero, RootIndexed.selectedPopulationTotalized_succ,
      RootIndexed.initialPopulation_card]
    exact hm
  have hcapacity : ∀ n, populationSize n ≤ N := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [populationSize, smallInitialPopulation,
        RootIndexed.selectedPopulationTotalized_zero, RootIndexed.selectedPopulationTotalized_succ,
        RootIndexed.initialPopulation_card]
      exact hmN
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hfirst := hgood k
      change IsFirstNBy N
        (RootIndexed.observedPositionAtGeneration
          initialPosition id id (k + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (smallInitialPopulation m N k initialPosition field) field)
        (smallInitialPopulation m N (k + 1) initialPosition field) at hfirst
      simpa [populationSize, smallInitialPopulation] using hfirst.card_le
  have hmonotone : ∀ n, populationSize n ≤ populationSize (n + 1) := by
    intro n
    let parents := smallInitialPopulation m N n initialPosition field
    let selected := smallInitialPopulation m N (n + 1) initialPosition field
    let value := RootIndexed.observedPositionAtGeneration
      initialPosition id id (n + 1) field
    have hfirst : IsFirstNBy N value
        (Combinatorics.Branching.Population.childrenAtGeneration n parents field) selected := by
      simpa [parents, selected, value, smallInitialPopulation] using hgood n
    have hdepth : ∀ p ∈ parents, p.2.length = n := by
      intro p hp
      exact RootIndexed.selectedPopulationTotalized_depth N Finset.univ
        initialPosition id id n field p hp
    have hchildren : ∀ p ∈ parents,
        ∃ i : ℕ, survive (field p.1 p.2) i := by
      intro p hp
      exact hmarks p.1 p.2
    have hparentsCapacity : parents.card ≤ N := by
      simpa [parents, populationSize] using hcapacity n
    have hle := smallInitialFirstN_card_ge N n parents field value selected
      hfirst hdepth hchildren hparentsCapacity
    simpa [parents, selected, populationSize] using hle
  have hgrowth : ∀ n, 0 < populationSize n → populationSize n < N →
      split n → populationSize n < populationSize (n + 1) := by
    intro n hpositive hsmall hsplitn
    let parents := smallInitialPopulation m N n initialPosition field
    let selected := smallInitialPopulation m N (n + 1) initialPosition field
    let value := RootIndexed.observedPositionAtGeneration
      initialPosition id id (n + 1) field
    have hfirst : IsFirstNBy N value
        (Combinatorics.Branching.Population.childrenAtGeneration n parents field) selected := by
      simpa [parents, selected, value, smallInitialPopulation] using hgood n
    have hdepth : ∀ p ∈ parents, p.2.length = n := by
      intro p hp
      exact RootIndexed.selectedPopulationTotalized_depth N Finset.univ
        initialPosition id id n field p hp
    have hchildren : ∀ p ∈ parents,
        ∃ i : ℕ, survive (field p.1 p.2) i := by
      intro p hp
      exact hmarks p.1 p.2
    have hchosen : smallInitialActiveAddress m N n initialPosition hm field ∈ parents := by
      exact (smallInitialActiveAddress_mem_and_min m N n initialPosition hm field
        (hpopulation n)).1
    have hsplit' : 2 ≤ Step.childCount
        (field (smallInitialActiveAddress m N n initialPosition hm field).1
          (smallInitialActiveAddress m N n initialPosition hm field).2) := by
      change field ∈ smallInitialActiveSplitEvent m N n initialPosition hm at hsplitn
      simpa [smallInitialActiveSplitEvent, smallInitialActiveMark,
        offspringSplitSet] using hsplitn
    have hparentsSmall : parents.card < N := by
      simpa [parents, populationSize] using hsmall
    have hlt := smallInitialFirstN_card_gt_of_split N n parents field
      value selected hfirst hdepth hchildren _ hchosen hsplit' hparentsSmall
    simpa [parents, selected, populationSize] using hlt
  have hfrequently : ∃ᶠ n in atTop, split n := by
    simpa [split] using hsplit
  obtain ⟨n, hn⟩ := exists_eq_capacity_of_frequently_growing
    populationSize split hinitial hcapacity hmonotone hgrowth hfrequently
  exact ⟨n, hn⟩


end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed

end
