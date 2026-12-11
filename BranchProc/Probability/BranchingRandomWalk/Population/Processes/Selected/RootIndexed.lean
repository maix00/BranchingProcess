/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.Offspring

public import BranchProc.Combinatorics.BranchingWalk.Population.Candidates.Generation
public import BranchProc.Probability.BranchingRandomWalk.Population.Candidates.RootIndexed.Measurability
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.Selection

namespace BranchProc

/-!
# Root-indexed selected population process

## Public declarations

- `initialPopulation` and `mem_initialPopulation_iff`: a finite root set is
  embedded as the corresponding empty-address vertices.
- `selectedPopulationTotalizedWithCapacity`: recursive selection with a deterministic
  generation-dependent capacity $N_k$.
- `selectedPopulationTotalizedWithCapacity_card_le` and
  `selectedPopulationTotalizedWithCapacity_adapted`: $|P_k|\le N_k$ and
  measurability with respect to the generation-$k$ filtration.
- `selectedPopulationTotalizedWithAdaptedCapacity_adapted`: a schedule whose
  capacity at generation $k$ is measurable with respect to that generation's
  filtration yields an adapted population by evaluating the same recursion
  samplewise. It may depend on the observed children.
- `selectedPopulationTotalizedWithCapacity_succ_subset` and
  `selectedPopulationTotalizedWithCapacity_depth`: selected children lie in the
  candidate set and have the correct generation.
- `selectedPopulationTotalized` and `selectedPopulation`: recursive
  root-indexed populations formed by retaining the first $N$ children at each
  generation, with and without totalized first-$N$ selection.
- `selectedPopulationTotalized_zero` and `selectedPopulationTotalized_succ`: initial and
  successor equations for the constant schedule.
- `selectedPopulationTotalized_card_le` bounds every generation by capacity
  when the initial population has at most N roots.
- `selectedPopulationTotalized_succ_spec`,
  `selectedPopulationTotalized_succ_subset`, `selectedPopulationTotalized_depth`,
  `selectedPopulationTotalized_root_mem`, and
  `selectedPopulationTotalized_adapted`: successor, inclusion, generation,
  root, and domain-filtration measurability properties of the totalized process.
- `selectedPopulationTotalized_surviveAlong`: every selected vertex has
  a surviving ancestral path.
- `selectedPopulation_succ_spec`, `selectedPopulation_succ_subset`,
  `selectedPopulation_adapted`, `selectedPopulation_adapted_of_countable`,
  `selectedPopulation_depth`, `selectedPopulation_succ_spec_offspringAddressSet`,
  `selectedPopulation_succ_spec_position`, and `selectedPopulation_card_le`:
  corresponding recursive, measurability, depth, ordering, and cardinality
  properties of the first-$N$ selected process.

The deterministic capacity schedule is the construction needed in B. Mallein,
“Branching random walk with selection at critical rate,” arXiv:1502.07390v3,
Section 4 (including Theorem 4.2); the constant schedule is ordinary N-selection.

At every generation this process forms the set of all surviving children of
the retained population, allowing infinitely many children, then retains its
intrinsic first `N` particles by observed position. The construction is
causal on the pre-sampled root-indexed step field.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection

noncomputable section

variable {Root α Mark Position Value : Type*}

/-- Label a finite set of initial roots by their empty addresses. -/
def initialPopulation [DecidableEq (RootIndexed.TreeNode Root α)]
    (roots : Finset Root) : Finset (RootIndexed.TreeNode Root α) :=
  roots.map ⟨fun r => (r, []), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_initialPopulation_iff
    [DecidableEq (RootIndexed.TreeNode Root α)]
    {roots : Finset Root} {p : RootIndexed.TreeNode Root α} :
    p ∈ initialPopulation (α := α) roots ↔ ∃ r ∈ roots, p = (r, []) := by
  rw [initialPopulation, Finset.mem_map]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, h.symm⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, h.symm⟩

@[simp] theorem initialPopulation_card
    [DecidableEq (RootIndexed.TreeNode Root α)]
    (roots : Finset Root) : (initialPopulation (α := α) roots).card = roots.card := by
  simp [initialPopulation]

/-- The totalized selected population with a deterministic capacity at each generation.  It is defined on every raw field;
at a generation whose candidate population is not lower-finite, the selected
population is empty.  Under suitable offspring laws this fallback occurs
only on a null set. -/
noncomputable def selectedPopulationTotalizedWithCapacity
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value) :
    ℕ → RootIndexed.StepField Root α Mark →
      Finset (RootIndexed.TreeNode Root α)
  | 0, _ => initialPopulation roots
  | n + 1, ω =>
      Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized (capacity (n + 1))
        (observedPositionAtGeneration initial d φ (n + 1))
        (fun field => Combinatorics.Branching.Population.childrenAtGeneration n
          (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n field) field) ω

/-- Fixed-capacity N-selection is the constant-schedule instance. -/
noncomputable def selectedPopulationTotalized
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value) :
    ℕ → RootIndexed.StepField Root α Mark →
      Finset (RootIndexed.TreeNode Root α) :=
  selectedPopulationTotalizedWithCapacity (fun _ => N) roots initial d φ

/-- The fixed-capacity population begins at its specified root set. -/
@[simp] theorem selectedPopulationTotalized_zero
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value) (ω : StepField Root α Mark) :
    selectedPopulationTotalized N roots initial d φ 0 ω = initialPopulation roots := rfl

/-- The fixed-capacity successor retains the first N children. -/
theorem selectedPopulationTotalized_succ
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value) (n : ℕ) (ω : StepField Root α Mark) :
    selectedPopulationTotalized N roots initial d φ (n + 1) ω =
      Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized N
        (observedPositionAtGeneration initial d φ (n + 1))
        (fun field => Combinatorics.Branching.Population.childrenAtGeneration n
          (selectedPopulationTotalized N roots initial d φ n field) field) ω := rfl

/-- The capacity bound at every generation, including the initial roots. -/
theorem selectedPopulationTotalizedWithCapacity_card_le
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value) (hroots : roots.card ≤ capacity 0)
    (n : ℕ) (field : StepField Root α Mark) :
    (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n field).card ≤ capacity n := by
  cases n with
  | zero => simpa only [selectedPopulationTotalizedWithCapacity, initialPopulation_card] using hroots
  | succ n => exact selectFirstNFromSetTotalized_card_le (capacity (n + 1)) _ _ field

/-- The generation population is measurable with respect to its filtration. -/
theorem selectedPopulationTotalizedWithCapacity_adapted
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n]
      (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have hcandidates := childrenAtGeneration_measurable n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n) ih
      exact RootIndexed.measurable_selectFirstNFromSetTotalized
        (capacity (n + 1)) initial d hd φ hφ (n + 1)
        (fun ω => Combinatorics.Branching.Population.childrenAtGeneration n
          (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω)
        hcandidates

/-- Evaluating the deterministic recursion at an adapted capacity schedule gives
an adapted selected population without a second recursive definition. -/
theorem selectedPopulationTotalizedWithAdaptedCapacity_adapted
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → StepField Root α Mark → ℕ)
    (hcapacity : ∀ n, Measurable[stepFiltration (Root := Root) (α := α) (X := Mark) n] (capacity n))
    (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    ∀ n, Measurable[stepFiltration (Root := Root) (α := α) (X := Mark) n]
      (fun ω => selectedPopulationTotalizedWithCapacity (fun k => capacity k ω)
        roots initial d φ n ω) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let P := fun ω => selectedPopulationTotalizedWithCapacity (fun k => capacity k ω)
      roots initial d φ n ω
    have hcandidates := childrenAtGeneration_measurable n P ih
    let _ : MeasurableSpace (StepField Root α Mark) :=
      stepFiltration (Root := Root) (α := α) (X := Mark) (n + 1)
    have hs := measurable_selectFirstNFromSetTotalized_of_measurable_capacity
      (capacity (n + 1)) (hcapacity (n + 1))
      (observedPositionAtGeneration initial d φ (n + 1))
      (fun ω => Combinatorics.Branching.Population.childrenAtGeneration n (P ω) ω)
      hcandidates (fun p q => by
        apply measurable_valueKey_lt
        intro r
        exact hφ.comp (positionAtGeneration_measurable initial d hd (n + 1) r.1 r.2))
    convert hs using 1
    funext ω
    rw [selectedPopulationTotalizedWithCapacity]
    apply selectFirstNFromSetTotalized_congr
    · rfl
    · intro p hp
      rfl

/-- Every generation respects capacity when the initial population does.
The empty fallback off the admissible domain also satisfies this bound. -/
theorem selectedPopulationTotalized_card_le
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value) (hroots : roots.card ≤ N)
    (n : ℕ) (field : StepField Root α Mark) :
    (selectedPopulationTotalized N roots initial d φ n field).card ≤ N :=
  selectedPopulationTotalizedWithCapacity_card_le (fun _ => N)
    roots initial d φ hroots n field

theorem selectedPopulationTotalizedWithCapacity_succ_spec
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (hgood : Combinatorics.Selection.NSelection.IsLowerFiniteBy
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω)) :
    IsFirstNBy (capacity (n + 1))
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω)
      (selectedPopulationTotalizedWithCapacity capacity roots initial d φ (n + 1) ω) := by
  exact Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_spec
    (capacity (n + 1)) (observedPositionAtGeneration initial d φ (n + 1))
    (fun field => Combinatorics.Branching.Population.childrenAtGeneration n
      (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n field) field) ω hgood

/-- Fixed-capacity specialization. -/
theorem selectedPopulationTotalized_succ_spec
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (hgood : Combinatorics.Selection.NSelection.IsLowerFiniteBy
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalized N roots initial d φ n ω) ω)) :
    IsFirstNBy N
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalized N roots initial d φ n ω) ω)
      (selectedPopulationTotalized N roots initial d φ (n + 1) ω) :=
  selectedPopulationTotalizedWithCapacity_succ_spec  (fun _ => N) roots initial d φ n ω hgood

theorem selectedPopulationTotalizedWithCapacity_succ_subset
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    ↑(selectedPopulationTotalizedWithCapacity capacity roots initial d φ (n + 1) ω) ⊆
      Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω := by
  classical
  by_cases hgood : Combinatorics.Selection.NSelection.IsLowerFiniteBy
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω)
  · exact (Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_spec
      (capacity (n + 1)) (observedPositionAtGeneration initial d φ (n + 1))
      (fun field => Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n field) field) ω hgood).subset
  · have hEmpty :=
      Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_empty_of_not_lowerFinite (capacity (n + 1))
        (observedPositionAtGeneration initial d φ (n + 1))
        (fun field => Combinatorics.Branching.Population.childrenAtGeneration n
          (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n field) field)
        ω hgood
    rw [selectedPopulationTotalizedWithCapacity, hEmpty]
    simp

theorem selectedPopulationTotalizedWithCapacity_depth
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) :
    p.2.length = n := by
  cases n with
  | zero =>
      change p ∈ initialPopulation roots at hp
      rw [initialPopulation, Finset.mem_map] at hp
      obtain ⟨r, _, rfl⟩ := hp
      rfl
  | succ n =>
      apply Combinatorics.Branching.Population.childrenAtGeneration_depth n
        (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω p
      exact selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial d φ n ω hp

theorem selectedPopulationTotalized_succ_subset
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    ↑(selectedPopulationTotalized N roots initial d φ (n + 1) ω) ⊆
      Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalized N roots initial d φ n ω) ω :=
  selectedPopulationTotalizedWithCapacity_succ_subset (fun _ => N) roots initial d φ n ω

theorem selectedPopulationTotalized_depth
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulationTotalized N roots initial d φ n ω) :
    p.2.length = n :=
  selectedPopulationTotalizedWithCapacity_depth (fun _ => N) roots initial d φ n ω p hp

/-- Totalized selection never introduces a root outside its finite initial
root set, even on a raw field where admissibility fails. -/
theorem selectedPopulationTotalizedWithCapacity_root_mem
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) :
    p.1 ∈ roots := by
  induction n generalizing p with
  | zero =>
      change p ∈ initialPopulation roots at hp
      rw [initialPopulation, Finset.mem_map] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      exact hr
  | succ n ih =>
      have hchild := selectedPopulationTotalizedWithCapacity_succ_subset
        capacity roots initial d φ n ω hp
      obtain ⟨q, hq, hqdepth, i, hi, rfl⟩ :=
        (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n
          (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω p).mp hchild
      exact ih q hq

/-- Every selected vertex has a surviving ancestral path. -/
theorem selectedPopulationTotalizedWithCapacity_surviveAlong
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) :
    surviveAlong (ω p.1) [] p.2 := by
  induction n generalizing p with
  | zero =>
      obtain ⟨r, _, rfl⟩ := mem_initialPopulation_iff.mp hp
      exact surviveAlong_nil _ []
  | succ n ih =>
      have hc := selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial d φ n ω hp
      obtain ⟨q, hq, _, i, hi, rfl⟩ :=
        (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n
          (selectedPopulationTotalizedWithCapacity capacity roots initial d φ n ω) ω p).mp hc
      exact (surviveAlong_append_singleton (ω q.1) [] q.2 i).2 ⟨ih q hq, hi⟩

theorem selectedPopulationTotalized_root_mem
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulationTotalized N roots initial d φ n ω) :
    p.1 ∈ roots :=
  selectedPopulationTotalizedWithCapacity_root_mem (fun _ => N) roots initial d φ n ω p hp

/-- Every selected vertex has a surviving ancestral path. -/
theorem selectedPopulationTotalized_surviveAlong
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulationTotalized N roots initial d φ n ω) :
    surviveAlong (ω p.1) [] p.2 :=
  selectedPopulationTotalizedWithCapacity_surviveAlong (fun _ => N) roots initial d φ n ω p hp

theorem selectedPopulationTotalized_adapted
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n]
      (selectedPopulationTotalized N roots initial d φ n) :=
  selectedPopulationTotalizedWithCapacity_adapted
    (fun _ => N) roots initial d hd φ hφ

/-- The selected population obtained from all surviving children. Existence
of the first-`N` segment is an explicit pointwise premise; lower local
finiteness is a standard way to supply it. -/
noncomputable def selectedPopulation
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω)) :
    ℕ → RootIndexed.StepField Root α Mark →
      Finset (RootIndexed.TreeNode Root α)
  | 0, _ => initialPopulation roots
  | n + 1, ω =>
      let parents := selectedPopulation N roots initial d φ hadmits n ω
      selectFirstNFromSet N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω) (hadmits n ω parents)

theorem selectedPopulation_succ_spec
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    IsFirstNBy N
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulation N roots initial d φ hadmits n ω) ω)
      (selectedPopulation N roots initial d φ hadmits (n + 1) ω) := by
  exact selectFirstNFromSet_spec N
    (observedPositionAtGeneration initial d φ (n + 1) ω)
    (Combinatorics.Branching.Population.childrenAtGeneration n
      (selectedPopulation N roots initial d φ hadmits n ω) ω)
    (hadmits n ω
      (selectedPopulation N roots initial d φ hadmits n ω))

theorem selectedPopulation_succ_subset
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    ↑(selectedPopulation N roots initial d φ hadmits (n + 1) ω) ⊆
      Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulation N roots initial d φ hadmits n ω) ω :=
  (selectedPopulation_succ_spec N roots initial d φ hadmits n ω).subset

theorem selectedPopulation_adapted
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (hselect : ∀ (n : ℕ)
        (parents : RootIndexed.StepField Root α Mark →
          Finset (RootIndexed.TreeNode Root α)),
      Measurable[RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark) n] parents →
      Measurable[RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark) (n + 1)] fun ω =>
        selectFirstNFromSet N
          (observedPositionAtGeneration initial d φ (n + 1) ω)
          (Combinatorics.Branching.Population.childrenAtGeneration n (parents ω) ω)
          (hadmits n ω (parents ω))) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n]
      (selectedPopulation N roots initial d φ hadmits n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      change Measurable[RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark) (n + 1)] (fun ω =>
          selectFirstNFromSet N
            (observedPositionAtGeneration initial d φ (n + 1) ω)
            (Combinatorics.Branching.Population.childrenAtGeneration n
              (selectedPopulation N roots initial d φ hadmits n ω) ω)
            (hadmits n ω
              (selectedPopulation N roots initial d φ hadmits n ω)))
      exact hselect n (selectedPopulation N roots initial d φ hadmits n) ih

/-- Countable particle labels supply the abstract measurable-selection premise
through measurable lower-set cardinalities. -/
theorem selectedPopulation_adapted_of_countable
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω)) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n]
      (selectedPopulation N roots initial d φ hadmits n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have hcandidates := childrenAtGeneration_measurable n
        (selectedPopulation N roots initial d φ hadmits n) ih
      exact RootIndexed.measurable_selectFirstNFromSet
        N initial d hd φ hφ (n + 1)
        (fun ω => Combinatorics.Branching.Population.childrenAtGeneration n
          (selectedPopulation N roots initial d φ hadmits n ω) ω)
        (fun ω => hadmits n ω
          (selectedPopulation N roots initial d φ hadmits n ω))
        hcandidates

theorem selectedPopulation_depth
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
    (p : RootIndexed.TreeNode Root α)
    (hp : p ∈ selectedPopulation N roots initial d φ hadmits n ω) :
    p.2.length = n := by
  cases n with
  | zero =>
      change p ∈ initialPopulation roots at hp
      rw [initialPopulation, Finset.mem_map] at hp
      obtain ⟨r, _, rfl⟩ := hp
      rfl
  | succ n =>
      apply Combinatorics.Branching.Population.childrenAtGeneration_depth n
        (selectedPopulation N roots initial d φ hadmits n ω) ω p
      exact (selectFirstNFromSet_spec N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n
          (selectedPopulation N roots initial d φ hadmits n ω) ω)
        (hadmits n ω
          (selectedPopulation N roots initial d φ hadmits n ω))).subset hp

/-- Successor selection stated with the abstract offspring address set used
by the multi-root coupling API. -/
theorem selectedPopulation_succ_spec_offspringAddressSet
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    IsFirstNBy N
      (observedPositionAtGeneration initial d φ (n + 1) ω)
      (Combinatorics.Branching.Population.offspringAddressSet
        (↑(selectedPopulation N roots initial d φ hadmits n ω))
        (fun p => {i | survive (ω p.1 p.2) i}))
      (selectedPopulation N roots initial d φ hadmits (n + 1) ω) := by
  rw [← Combinatorics.Branching.Population.childrenAtGeneration_eq_offspringAddressSet n
    (selectedPopulation N roots initial d φ hadmits n ω) ω]
  · exact selectedPopulation_succ_spec N roots initial d φ hadmits n ω
  · intro p hp
    exact selectedPopulation_depth N roots initial d φ hadmits n ω p hp

/-- Successor selection expressed with the actual position function of the
branching walk bundled from the pre-sampled field. This is the exact first-\(N\) admissibility premise required by the pathwise
multi-root coupling theorem. -/
theorem selectedPopulation_succ_spec_position
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    IsFirstNBy N
      (fun q => φ
        ((Combinatorics.Branching.RootIndexed.BranchingWalk.ofStepField
          initial ω).position d q.1 q.2))
      (Combinatorics.Branching.Population.offspringAddressSet
        (↑(selectedPopulation N roots initial d φ hadmits n ω))
        (fun p => {i | survive (ω p.1 p.2) i}))
      (selectedPopulation N roots initial d φ hadmits (n + 1) ω) := by
  apply (selectedPopulation_succ_spec_offspringAddressSet
    N roots initial d φ hadmits n ω).congr_value
  intro q hq
  apply observedPositionAtGeneration_eq
  rw [← Combinatorics.Branching.Population.childrenAtGeneration_eq_offspringAddressSet n
    (selectedPopulation N roots initial d φ hadmits n ω) ω] at hq
  · exact Combinatorics.Branching.Population.childrenAtGeneration_depth n
      (selectedPopulation N roots initial d φ hadmits n ω) ω q hq
  · intro p hp
    exact selectedPopulation_depth N roots initial d φ hadmits n ω p hp

theorem selectedPopulation_card_le
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (n : ℕ) (ω : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (observedPositionAtGeneration initial d φ (n + 1) ω)
        (Combinatorics.Branching.Population.childrenAtGeneration n parents ω))
    (n : ℕ) (ω : RootIndexed.StepField Root α Mark) :
    (selectedPopulation N roots initial d φ hadmits (n + 1) ω).card ≤ N :=
  (selectFirstNFromSet_spec N
    (observedPositionAtGeneration initial d φ (n + 1) ω)
    (Combinatorics.Branching.Population.childrenAtGeneration n
      (selectedPopulation N roots initial d φ hadmits n ω) ω)
    (hadmits n ω
      (selectedPopulation N roots initial d φ hadmits n ω))).card_le

end

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
