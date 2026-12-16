/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Population
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Predicate
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Admissible.Real

namespace BranchProc

/-!
# Causal interface for first-N BRW populations

The totalized first-\(N\) BRW population is a finite causal population on the
same pre-sampled field. It serves as the \(N\)-selected BRW population in
rank-installed couplings.


## Public declarations

* `RootIndexed.locallyFinitePositionSublevel_eq_selectedPopulation_ae`: the guarded position predicate agrees almost surely with the ordinary sublevel, and the resulting selection equals first-N with realized capacities.

* `RootIndexed.selectedBy_eq_selectedPopulationTotalizedWithCapacity_of_lowerPredicate`: every lower predicate selection is a first-N selection with its realized capacities.

* `RootIndexed.selectedBy_threshold_eq_selectedPopulationTotalizedWithCapacity`: threshold killing is
  first-N selection with each realized surviving population size.
* `RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation` and
  its finite-slice theorem: the same causal interface for an adapted capacity.

* `RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation` and
  `RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices`:
  the finite causal interface for deterministic varying capacity.

The totalized first-\(N\) BRW is a finite causal population, and every
positive-generation slice obeys the capacity bound:

\[
\forall n,\omega,\quad
P_{n+1}(\omega)\text{ is finite},\qquad
|P_{n+1}(\omega)|\le N.
\]

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation`:
  views the totalized first-`N` population on the left coordinate of a
  two-copy pre-sampled field as a causal population.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation_finiteSlices`:
  proves that every generation slice of that causal BRW population is finite.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedPopulationTotalized_card_le`:
  every positive-generation totalized selected slice satisfies
  `card (selectedPopulationTotalized (n + 1) field) ≤ N`, including fields
  where the selector uses its empty-set fallback.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- The totalized population with an adapted capacity schedule from a finite set of roots, viewed on
the left half of a two-copy pre-sampled field as a causal population. -/
noncomputable def RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → RootIndexed.StepField Root α Mark → ℕ)
    (hcapacity : ∀ n, Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark) n] (capacity n))
    (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left := by
  let leftMeasurable (n : ℕ) : @Measurable
      (RootIndexed.StepField (Root ⊕ Root) α Mark)
      (RootIndexed.StepField Root α Mark)
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n)
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark) n)
      RootIndexed.StepField.left := by
    rw [show RootIndexed.StepField.left =
      (RootIndexed.StepField.reindex Sum.inl :
        RootIndexed.StepField (Root ⊕ Root) α Mark →
          RootIndexed.StepField Root α Mark) by rfl]
    exact RootIndexed.StepField.reindex_filtration_measurable
      (X := Mark) Sum.inl n
  refine {
    toPopulation := ?_
    adapted := ?_
  }
  · intro field
    refine {
      particles := fun n =>
        ((RootIndexed.selectedPopulationTotalizedWithCapacity (fun k => capacity k (RootIndexed.StepField.left field)) roots initial d φ n
          (RootIndexed.StepField.left field) :
            Finset (RootIndexed.TreeNode Root α)) :
          Set (RootIndexed.TreeNode Root α))
      depth := ?_
      successor := ?_
    }
    · intro n p hp
      exact RootIndexed.selectedPopulationTotalizedWithCapacity_depth (fun k => capacity k (RootIndexed.StepField.left field)) roots initial d φ n
        (RootIndexed.StepField.left field) p hp
    · intro n p hp
      have hchild := RootIndexed.selectedPopulationTotalizedWithCapacity_succ_subset (fun k => capacity k (RootIndexed.StepField.left field)) roots
        initial d φ n (RootIndexed.StepField.left field) hp
      rw [Combinatorics.Branching.Population.childrenAtGeneration_eq_offspringAddressSet n
        (RootIndexed.selectedPopulationTotalizedWithCapacity (fun k => capacity k (RootIndexed.StepField.left field)) roots initial d φ n
          (RootIndexed.StepField.left field))
        (RootIndexed.StepField.left field)] at hchild
      · exact hchild
      · intro q hq
        exact RootIndexed.selectedPopulationTotalizedWithCapacity_depth (fun k => capacity k (RootIndexed.StepField.left field)) roots initial d φ n
          (RootIndexed.StepField.left field) q hq
  · intro p n
    let _ : MeasurableSpace (RootIndexed.StepField (Root ⊕ Root) α Mark) :=
      RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n
    have hmeas : Measurable[RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n]
        (fun field => RootIndexed.selectedPopulationTotalizedWithCapacity (fun k => capacity k (RootIndexed.StepField.left field)) roots initial
          d φ n (RootIndexed.StepField.left field)) := by
      exact (RootIndexed.selectedPopulationTotalizedWithAdaptedCapacity_adapted capacity hcapacity roots initial d hd
        φ hφ n).comp (leftMeasurable n)
    exact (measurable_finset_iff.mp hmeas p)

/-- The selected BRW with an adapted capacity schedule has finite slices on every raw field. -/
theorem RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation_finiteSlices
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → RootIndexed.StepField Root α Mark → ℕ)
    (hcapacity : ∀ n, Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark) n] (capacity n))
    (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation.FiniteSlices
      (RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation (Root := Root) (α := α)
        (Mark := Mark) (Position := Position) (Value := Value)
        capacity hcapacity roots initial d hd φ hφ) := by
  intro n field
  change ((RootIndexed.selectedPopulationTotalizedWithCapacity (fun k => capacity k (RootIndexed.StepField.left field)) roots initial d φ n
    (RootIndexed.StepField.left field) : Finset (RootIndexed.TreeNode Root α)) :
      Set (RootIndexed.TreeNode Root α)).Finite
  exact (RootIndexed.selectedPopulationTotalizedWithCapacity (fun k => capacity k (RootIndexed.StepField.left field)) roots initial d φ n
    (RootIndexed.StepField.left field)).finite_toSet

noncomputable def RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left :=
  RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation
    (fun k _ => capacity k) (fun _ => measurable_const) roots initial d hd φ hφ

/-- The selected BRW with a deterministic capacity schedule has finite slices on every raw field. -/
theorem RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation.FiniteSlices
      (RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation (Root := Root) (α := α)
        (Mark := Mark) (Position := Position) (Value := Value)
        capacity roots initial d hd φ hφ) :=
  RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation_finiteSlices
    (fun k _ => capacity k) (fun _ => measurable_const) roots initial d hd φ hφ

/-- The totalized first-N population from a finite set of roots, viewed on
the left half of a two-copy pre-sampled field as a causal population. -/
noncomputable def RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left :=
  RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
    (fun _ => N) roots initial d hd φ hφ

/-- The selected first-\(N\) BRW has finite slices on every raw field. -/
theorem RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation_finiteSlices
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation.FiniteSlices
      (RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation (Root := Root) (α := α)
        (Mark := Mark) (Position := Position) (Value := Value)
        N roots initial d hd φ hφ) :=
  RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
    (fun _ => N) roots initial d hd φ hφ

/-- Every positive-generation slice of totalized first-N selection contains
at most N particles, including on raw fields where selection falls back to
the empty set. -/
theorem RootIndexed.selectedPopulationTotalized_card_le
    {Root α Mark Position Value : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (field : RootIndexed.StepField Root α Mark) :
    (RootIndexed.selectedPopulationTotalized N roots initial d φ (n + 1)
      field).card ≤ N := by
  classical
  let value := RootIndexed.observedPositionAtGeneration initial d φ (n + 1) field
  let candidates := Combinatorics.Branching.Population.childrenAtGeneration n
    (RootIndexed.selectedPopulationTotalized N roots initial d φ n field) field
  by_cases hgood : IsLowerFiniteBy value candidates
  · have hspec := RootIndexed.selectedPopulationTotalized_succ_spec
      N roots initial d φ n field (by simpa [value, candidates] using hgood)
    exact hspec.card_le
  · simp [RootIndexed.selectedPopulationTotalized_succ,
      selectFirstNFromSetTotalized_empty_of_not_lowerFinite,
      value, candidates, hgood]

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed

open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Branching

variable {Root α Mark Position Value : Type*}

/-- A lower predicate selection equals first-N selection at its realized capacities. -/
theorem selectedBy_eq_selectedPopulationTotalizedWithCapacity_of_lowerPredicate
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position] [MeasurableSpace Mark]
    (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (keep : ℕ → StepField Root α Mark → RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents (field : StepField Root α Mark),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧ keep (n + 1) field q}.Finite)
    (field : StepField Root α Mark)
    (hgood : ∀ n,
      IsLowerFiniteBy (observedPositionAtGeneration initial d φ (n + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration n
          (CausalPopulation.selectedBy (initialPopulation roots) keep hfinite n field) field))
    (hlower : ∀ n p q,
      keep n field p → valueKey (observedPositionAtGeneration initial d φ n field) q <
        valueKey (observedPositionAtGeneration initial d φ n field) p → keep n field q) :
    let P := fun k => CausalPopulation.selectedBy (initialPopulation roots) keep hfinite k field
    ∀ n, P n = selectedPopulationTotalizedWithCapacity (fun k => (P k).card)
      roots initial d φ n field := by
  dsimp only
  let P := fun k => CausalPopulation.selectedBy (initialPopulation roots) keep hfinite k field
  change ∀ n, P n = selectedPopulationTotalizedWithCapacity (fun k => (P k).card)
    roots initial d φ n field
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectedPopulationTotalizedWithCapacity]
    let value := observedPositionAtGeneration (α := α) initial d φ (n + 1)
    let candidates := fun (w : StepField Root α Mark) => Combinatorics.Branching.Population.childrenAtGeneration n
      (selectedPopulationTotalizedWithCapacity (fun k => (P k).card) roots initial d φ n w) w
    have hc : candidates field = Combinatorics.Branching.Population.childrenAtGeneration n (P n) field := by
      dsimp [candidates]
      rw [← ih]
    have hspec : IsFirstNBy (P (n + 1)).card (value field)
        (Combinatorics.Branching.Population.childrenAtGeneration n (P n) field)
        (P (n + 1)) :=
      isFirstNBy_of_finite_lowerPredicate (value field) _ (keep (n + 1) field)
        (hfinite n (P n) field) (fun p _ q _ hp hkey => hlower (n+1) p q hp hkey)
    have htarget := selectFirstNFromSetTotalized_spec (P (n + 1)).card value candidates field
      (by rw [hc]; exact hgood n)
    rw [hc] at htarget
    exact hspec.unique htarget

/-- Threshold killing equals first-N selection with its realized generation sizes,
provided the surviving and lower candidate sublevel sets are finite. -/
theorem selectedBy_threshold_eq_selectedPopulationTotalizedWithCapacity
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position] [MeasurableSpace Mark]
    (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (threshold : ℕ → Value)
    (hfinite : ∀ n parents (field : StepField Root α Mark),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        observedPositionAtGeneration initial d φ (n + 1) field q ≤ threshold (n + 1)}.Finite)
    (field : StepField Root α Mark)
    (hgood : ∀ n,
      IsLowerFiniteBy (observedPositionAtGeneration initial d φ (n + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration n
          (CausalPopulation.selectedBy (initialPopulation roots)
            (fun k w q => observedPositionAtGeneration initial d φ k w q ≤ threshold k)
            hfinite n field) field)) :
    let P := fun k => CausalPopulation.selectedBy (initialPopulation roots)
      (fun k w q => observedPositionAtGeneration initial d φ k w q ≤ threshold k)
      hfinite k field
    ∀ n, P n = selectedPopulationTotalizedWithCapacity (fun k => (P k).card)
      roots initial d φ n field := by
  exact selectedBy_eq_selectedPopulationTotalizedWithCapacity_of_lowerPredicate
    roots initial d φ (fun k w q => observedPositionAtGeneration initial d φ k w q ≤ threshold k)
    hfinite field hgood (fun n p q hp hkey =>
      ((Prod.Lex.le_iff.mp hkey.le).elim le_of_lt (fun h => h.1.le)).trans hp)


/-- Under almost-sure left local finiteness the guarded predicate is the ordinary sublevel,
and its selected population is first-N selection at its realized capacities. -/
theorem locallyFinitePositionSublevel_eq_selectedPopulation_ae
    {Root α : Type*} [Countable α]
    [Countable (RootIndexed.TreeNode Root α)] [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ] (hleft : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (roots : Finset Root) (initial : Root → ℝ) (threshold : ℕ → ℝ) :
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ,
      let P := fun n => CausalPopulation.selectedBy (initialPopulation roots)
        (locallyFinitePositionSublevel initial threshold)
        (by intro n parents field; exact locallyFinitePositionSublevel_finite initial threshold n parents field) n field
      (∀ n q, locallyFinitePositionSublevel initial threshold n field q ↔
        observedPositionAtGeneration initial id id n field q ≤ threshold n) ∧
      ∀ n, P n = selectedPopulationTotalizedWithCapacity (fun k => (P k).card)
        roots initial id id n field := by
  have : Countable Root := (show Function.Injective (fun r : Root => (r, ([] : List α)))
    from fun _ _ h => congrArg Prod.fst h).countable
  have hμ : μ {ξ | ξ.IsLeftLocallyFinite} = 1 := by
    simpa using (ae_mem_iff_measure_eq
      Step.measurableSet_isLeftLocallyFinite.nullMeasurableSet).mp hleft
  filter_upwards [RootIndexed.stepFieldLaw_ae_all_of_measure_one (Root := Root)
    Step.measurableSet_isLeftLocallyFinite μ hμ] with field hfield
  refine ⟨?_, ?_⟩
  · intro n q
    exact ⟨fun h => h.2, fun h => ⟨fun p _ => hfield p.1 p.2, h⟩⟩
  · exact selectedBy_eq_selectedPopulationTotalizedWithCapacity_of_lowerPredicate roots initial id id
      (locallyFinitePositionSublevel initial threshold)
      (locallyFinitePositionSublevel_finite initial threshold) field
      (fun n => childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite n _ field initial
        (fun p _ => hfield p.1 p.2))
      (locallyFinitePositionSublevel_lower initial threshold · field)

end ProbabilityTheory.BranchingRandomWalk.RootIndexed

end
