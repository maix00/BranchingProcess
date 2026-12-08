/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.Candidates.ExponentialWeight
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.Measurability
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.LeftLocalFiniteness

namespace BranchProc

/-!
# Lower-finite child positions in a root-indexed step field

## Public declarations

- `childrenAtGeneration_threshold_finite_of_leftLocallyFinite`: each position sublevel is finite under left local finiteness.
- `generationLeftFinite_measurable`: left local finiteness of the already observed families is measurable.
- `locallyFinitePositionSublevel` and its finiteness, adaptedness, and lower-predicate theorems: a raw-field totalization of the position sublevel, rejecting only on exceptional fields where some observed family is not locally finite.

- `childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite`
  gives finite lower position sections from left local finiteness of the
  offspring at each parent.

Let \(C_{n+1}\) be the child set of the finite parent set and let
\(x(q)\) be the observed real position at generation \(n+1\). Under finite
negative exponential weight at every parent, each lower section in the
position-address lexicographic order is finite:

\[q\in C_{n+1}\Longrightarrow
  \left\{q'\in C_{n+1}:
    \operatorname{toLex}(x(q'),q')\le_{\mathrm{lex}}
    \operatorname{toLex}(x(q),q)\right\}\text{ is finite}.\]

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.childrenAtGeneration_isLowerFiniteBy_real`
  states that finite negative exponential offspring weight at every parent
  makes the generation-truncated real-position order on the next generation's
  child set lower finite. It specializes the deterministic branching-walk
  position theorem to the field observable used by the N-selection process.

-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Set
open _root_.BranchProc.Combinatorics.Branching

open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Selection.NSelection
open scoped _root_.ENNReal

theorem childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (n : ℕ) (parents : Finset (RootIndexed.TreeNode Root α))
    (field : StepField Root α ℝ) (initial : Root → ℝ)
    (hfinite : ∀ p ∈ parents, (field p.1 p.2).IsLeftLocallyFinite) :
    IsLowerFiniteBy
      (observedPositionAtGeneration initial id id (n + 1) field)
      (Combinatorics.Branching.Population.childrenAtGeneration n parents field) := by
  let β := Combinatorics.Branching.RootIndexed.BranchingWalk.ofStepField
    initial field
  let value := fun p : RootIndexed.TreeNode Root α => β.position id p.1 p.2
  have hbase :=
    Combinatorics.Branching.Population.childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite
      n parents field initial hfinite
  have hobserved (q : RootIndexed.TreeNode Root α)
      (hq : q ∈ Combinatorics.Branching.Population.childrenAtGeneration
        n parents field) :
      observedPositionAtGeneration initial id id (n + 1) field q = value q := by
    rw [observedPositionAtGeneration_eq initial id id (n + 1) field q
      (Combinatorics.Branching.Population.childrenAtGeneration_depth
        n parents field q hq)]
    rfl
  intro p hp
  have hfinite := hbase p hp
  apply hfinite.subset
  intro q hq
  refine ⟨hq.1, ?_⟩
  change toLex (value q, q) ≤ toLex (value p, p)
  rw [← hobserved q hq.1, ← hobserved p hp]
  exact hq.2

theorem childrenAtGeneration_isLowerFiniteBy_real
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (n : ℕ) (parents : Finset (RootIndexed.TreeNode Root α))
    (field : StepField Root α ℝ) (initial : Root → ℝ)
    (hweight : ∀ p ∈ parents,
      Combinatorics.Branching.totalPotentialWeight
        Combinatorics.Branching.realPotential (-1) (field p.1 p.2) ≠ ∞) :
    IsLowerFiniteBy
      (observedPositionAtGeneration initial id id (n + 1) field)
      (Combinatorics.Branching.Population.childrenAtGeneration n parents field) := by
  apply childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite
  intro p hp
  exact (field p.1 p.2).isLeftLocallyFinite_of_totalPotentialWeight_ne_top
    (β := 1) zero_lt_one (hweight p hp)


/-- A real position sublevel of the child candidates is finite under left local finiteness. -/
theorem childrenAtGeneration_threshold_finite_of_leftLocallyFinite
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    (n : ℕ) (parents : Finset (RootIndexed.TreeNode Root α))
    (field : StepField Root α ℝ) (initial : Root → ℝ) (threshold : ℝ)
    (hfinite : ∀ p ∈ parents, p.2.length = n → (field p.1 p.2).IsLeftLocallyFinite) :
    {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
      observedPositionAtGeneration initial id id (n + 1) field q ≤ threshold}.Finite := by
  let β := Combinatorics.Branching.RootIndexed.BranchingWalk.ofStepField initial field
  let value : RootIndexed.TreeNode Root α → ℝ := fun q => β.position id q.1 q.2
  have hbase : {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
      value q ∈ Iic threshold}.Finite := by
    apply Combinatorics.Branching.Population.childrenAtGeneration_filter_finite_of_upperBound
      n parents field value (Iic threshold) threshold Subset.rfl
    intro p hp hdepth a
    let ξ := field p.1 p.2
    apply (hfinite p hp hdepth (a - value p)).subset
    intro i hi
    refine ⟨hi.1, ?_⟩
    have hchildpos : value (RootIndexed.childAddress p i) = value p + value' (ξ.map id) i := by
      simpa [value, β, RootIndexed.childAddress] using
        (Combinatorics.Branching.RootIndexed.BranchingWalk.position_child id β p.1 p.2 i)
    exact (le_sub_iff_add_le).2 (by simpa [add_comm, hchildpos] using hi.2)
  apply hbase.subset
  intro q hq
  refine ⟨hq.1, ?_⟩
  change value q ≤ threshold
  have heq : observedPositionAtGeneration initial id id (n + 1) field q = value q := by
    rw [observedPositionAtGeneration_eq initial id id (n + 1) field q
      (Combinatorics.Branching.Population.childrenAtGeneration_depth n parents field q hq.1)]
    rfl
  exact heq ▸ hq.2

/-- All already observed families are left locally finite on a measurable event. -/
theorem generationLeftFinite_measurable
    {Root α : Type*} [Countable α] [Countable (RootIndexed.TreeNode Root α)]
    (n : ℕ) :
    Measurable[stepFiltration (Root := Root) (α := α) (X := ℝ) n]
      (fun field => ∀ p : RootIndexed.TreeNode Root α,
        p.2.length < n → (field p.1 p.2).IsLeftLocallyFinite) := by
  let _ : MeasurableSpace (StepField Root α ℝ) := stepFiltration n
  apply measurable_to_prop
  simp only [preimage_singleton_true]
  have heq : {field : StepField Root α ℝ | ∀ p : RootIndexed.TreeNode Root α,
      p.2.length < n → (field p.1 p.2).IsLeftLocallyFinite} =
      ⋂ p : {p : RootIndexed.TreeNode Root α // p.2.length < n},
        {field | (field p.1.1 p.1.2).IsLeftLocallyFinite} := by
    ext field
    simp
  rw [heq]
  apply MeasurableSet.iInter
  intro p
  exact Step.measurableSet_isLeftLocallyFinite.preimage (step_measurable p.1.1 p.1.2 p.2)


/-- A position sublevel predicate totalized only on null exceptional raw fields. -/
def locallyFinitePositionSublevel {Root α : Type*}
    (initial : Root → ℝ) (threshold : ℕ → ℝ)
    (n : ℕ) (field : StepField Root α ℝ) (q : RootIndexed.TreeNode Root α) : Prop :=
  (∀ p : RootIndexed.TreeNode Root α, p.2.length < n → (field p.1 p.2).IsLeftLocallyFinite) ∧
    observedPositionAtGeneration initial id id n field q ≤ threshold n

/-- The guarded sublevel predicate gives a finite set of child candidates on every raw field. -/
theorem locallyFinitePositionSublevel_finite
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    (initial : Root → ℝ) (threshold : ℕ → ℝ)
    (n : ℕ) (parents : Finset (RootIndexed.TreeNode Root α)) (field : StepField Root α ℝ) :
    {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
      locallyFinitePositionSublevel initial threshold (n+1) field q}.Finite := by
  by_cases h : ∀ p : RootIndexed.TreeNode Root α,
      p.2.length < n+1 → (field p.1 p.2).IsLeftLocallyFinite
  · apply (childrenAtGeneration_threshold_finite_of_leftLocallyFinite n parents field initial
      (threshold (n+1)) (fun p _ hp => h p (by omega))).subset
    intro q hq
    exact ⟨hq.1, hq.2.2⟩
  · have hempty : {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
      locallyFinitePositionSublevel initial threshold (n+1) field q} = ∅ := by
      ext q
      constructor
      · intro hq
        exact (h hq.2.1).elim
      · intro hq
        exact (Set.notMem_empty q hq).elim
    rw [hempty]
    exact Set.finite_empty

/-- The guarded position sublevel is observable at its generation. -/
theorem locallyFinitePositionSublevel_adapted
    {Root α : Type*} [Countable α] [Countable (RootIndexed.TreeNode Root α)]
    (initial : Root → ℝ) (threshold : ℕ → ℝ) (n : ℕ) (q : RootIndexed.TreeNode Root α) :
    Measurable[stepFiltration (Root := Root) (α := α) (X := ℝ) n]
      (fun field => locallyFinitePositionSublevel initial threshold n field q) := by
  let _ : MeasurableSpace (StepField Root α ℝ) := stepFiltration n
  have h : Measurable (fun field : StepField Root α ℝ => observedPositionAtGeneration initial id id n field q) :=
    positionAtGeneration_measurable initial id measurable_id n q.1 q.2
  have hthreshold : Measurable
      (fun field : StepField Root α ℝ => observedPositionAtGeneration initial id id n field q ≤ threshold n) :=
    measurable_to_prop (by simpa only [Set.preimage_singleton_true]
      using measurableSet_le h (measurable_const (a := threshold n)))
  exact (generationLeftFinite_measurable n).and hthreshold

/-- The guarded position sublevel is lower for the candidate ranking. -/
theorem locallyFinitePositionSublevel_lower
    {Root α : Type*} [LinearOrder (RootIndexed.TreeNode Root α)]
    (initial : Root → ℝ) (threshold : ℕ → ℝ) (n : ℕ)
    (field : StepField Root α ℝ) (p q : RootIndexed.TreeNode Root α)
    (hp : locallyFinitePositionSublevel initial threshold n field p)
    (hkey : valueKey (observedPositionAtGeneration initial id id n field) q <
      valueKey (observedPositionAtGeneration initial id id n field) p) :
    locallyFinitePositionSublevel initial threshold n field q := by
  refine ⟨hp.1, ?_⟩
  have hval : observedPositionAtGeneration initial id id n field q ≤
      observedPositionAtGeneration initial id id n field p :=
    (Prod.Lex.le_iff.mp hkey.le).elim le_of_lt (fun h => h.1.le)
  exact hval.trans hp.2

end ProbabilityTheory.BranchingRandomWalk.RootIndexed

end
