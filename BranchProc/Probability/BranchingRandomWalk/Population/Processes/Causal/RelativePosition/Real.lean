/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.UlamHarris.Relation

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.RelativePosition.Finite
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.ExponentialWeight
public import BranchProc.Probability.Process.Path.Restart.Basic
import BranchProc.Combinatorics.UlamHarris.Relation

namespace BranchProc

/-!
# Real-valued restarted relative-position populations

## Public declarations

- `RootIndexed.CausalPopulation.ofRestartedRealPositionSetsOfFiniteWeight`:
  constructs a real-valued restarted population when the negative-exponential
  offspring weight is finite at every parent.
- `RootIndexed.CausalPopulation.ofRestartedRealPositionSets`: a total
  construction that selects the empty set of children at a parent with infinite
  negative-exponential weight; it has finite slices for countable child labels.
- `ofRestartedRealPositionSets_finiteSlices`: each generation of that total
  construction is finite.
- `mem_ofRestartedRealPositionSets_window` and
  `mem_ofRestartedRealPositionSets_all_windows`: retained particles, and their
  positive-time prefixes, satisfy the corresponding relative-position windows.

This file specializes the finite relative-position construction to negative
exponential offspring weights and proves the finite-slice and window-membership
interfaces used by the path and coupling layers.

For the total restarted real-valued construction `P`, every retained particle
and each of its positive-time prefixes satisfy their corresponding window
constraint; when the child-label type is countable, every slice is finite:

\[\begin{aligned}
q\in P_n(\omega),\ 0<k\le n
&\Longrightarrow
  \operatorname{relPos}_{a_c(k),k}(q_{\le k},\omega)\in W_k,\\
\forall n,\omega&\qquad P_n(\omega)\text{ is finite}.
\end{aligned}\]
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory
namespace RootIndexed.CausalPopulation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.Process.Path

attribute [local instance] Classical.propDecidable Classical.decEq
noncomputable def ofRestartedRealPositionSetsOfFiniteWeight
    {Root α Mark : Type*} [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    (hweight : ∀ (field : RootIndexed.StepField Root α Mark)
        (p : RootIndexed.TreeNode Root α),
      totalPotentialWeight (⟨d, hd⟩ : Potential Mark) (-1)
        (field p.1 p.2) ≠ ∞) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark)) id := by
  apply ofRestartedPositionSetsOfStepLowerFinite initialPosition d hd initial
    hinitialDepth cutoff window hwindow upper hupper
  intro field p a
  let ξ := field p.1 p.2
  have hfinite := finite_realized_children_potential_below
    (φ := (⟨d, hd⟩ : Potential Mark)) ξ (by norm_num) (hweight field p) a
  have heq :
      {i | survive (ξ.map d) i ∧ value' (ξ.map d) i ≤ a} =
        {i | survive ξ i ∧ ξ.potentialValue' (⟨d, hd⟩ : Potential Mark) i ≤ a} := by
    ext i
    cases hi : ξ i <;>
      simp [Step.map, survive, value', Step.potentialValue',
        Step.potentialAt?, hi]
  rw [heq]
  exact hfinite

/-- A total version of the real-valued restarted tube process.  At a parent
whose negative exponential offspring weight is infinite, the selected child
set is empty. This keeps the construction finite for every pre-sampled field;
boundary normalization later proves that this exceptional guard is almost
surely inactive at all countably labelled coordinates. -/
noncomputable def ofRestartedRealPositionSets
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n)) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark)) id := by
  let potential : Potential Mark := ⟨d, hd⟩
  let keep : ℕ → RootIndexed.StepField Root α Mark →
      RootIndexed.TreeNode Root α → Prop := fun n field q =>
    (n = 0 ∨ q.2.length ≠ n ∨ totalPotentialWeight potential (-1)
        (field (RootIndexed.parent q).1 (RootIndexed.parent q).2) ≠ ∞) ∧
      RootIndexed.relativePositionAtGeneration initialPosition d
        (restartAnchor cutoff n) n q field ∈ window n
  apply ofPredicate initial hinitialDepth keep
  · intro n parents field
    let goodParents := parents.filter fun p =>
      totalPotentialWeight potential (-1) (field p.1 p.2) ≠ ∞
    have hfinite :
        {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n goodParents field ∧
          RootIndexed.relativePositionAtGeneration initialPosition d
            (restartAnchor cutoff (n + 1)) (n + 1) q field ∈
              window (n + 1)}.Finite := by
      apply Combinatorics.Branching.Population.childrenAtGeneration_filter_finite_of_upperBound
        n goodParents field
        (fun q => RootIndexed.relativePositionAtGeneration initialPosition d
          (restartAnchor cutoff (n + 1)) (n + 1) q field)
        (window (n + 1)) (upper (n + 1)) (hupper (n + 1))
      intro p hp hpdepth a
      have hpweight : totalPotentialWeight potential (-1)
          (field p.1 p.2) ≠ ∞ := (Finset.mem_filter.mp hp).2
      let parentRelative := RootIndexed.relativePositionAtGeneration
        initialPosition d (restartAnchor cutoff (n + 1)) n p field
      have hstep := finite_realized_children_potential_below
        (φ := potential) (field p.1 p.2) (by norm_num) hpweight (a - parentRelative)
      apply hstep.subset
      intro i hi
      refine ⟨hi.1, ?_⟩
      have hpotential :
          (field p.1 p.2).potentialValue' potential i =
            value' ((field p.1 p.2).map d) i := by
        cases hslot : field p.1 p.2 i <;>
          simp [Step.map, value', Step.potentialValue', Step.potentialAt?,
            potential, hslot]
      rw [hpotential]
      apply le_sub_iff_add_le.mpr
      rw [add_comm]
      rw [← RootIndexed.relativePositionAtGeneration_child initialPosition d field
        (restartAnchor_succ_le_parent cutoff n) p hpdepth i]
      exact hi.2
    apply hfinite.subset
    intro q hq
    obtain ⟨p, hp, hpdepth, i, hi, rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n parents field q).mp hq.1
    have hpweight : totalPotentialWeight potential (-1)
        (field p.1 p.2) ≠ ∞ := by
      have hguard := hq.2.1
      simp [hpdepth] at hguard
      exact hguard
    refine ⟨Combinatorics.Branching.Population.childAddress_mem_childrenAtGeneration n goodParents field
      p (Finset.mem_filter.mpr ⟨hp, hpweight⟩) hpdepth i hi, hq.2.2⟩
  · intro n q
    let _ : MeasurableSpace (RootIndexed.StepField Root α Mark) :=
      RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark) n
    have hposition : MeasurableSet
        {field : RootIndexed.StepField Root α Mark |
          RootIndexed.relativePositionAtGeneration initialPosition d
            (restartAnchor cutoff n) n q field ∈ window n} :=
      (RootIndexed.relativePositionAtGeneration_measurable
        initialPosition d hd (restartAnchor_le cutoff n) q)
          (hwindow n)
    by_cases hn : n = 0
    · apply measurableSet_setOfPred.mp
      simpa [keep, hn] using hposition
    by_cases hdepth : q.2.length = n
    · have hparent : (RootIndexed.parent q).2.length < n := by
        simp [RootIndexed.parent]
        omega
      have hweight : MeasurableSet
          {field : RootIndexed.StepField Root α Mark |
            totalPotentialWeight potential (-1)
              (field (RootIndexed.parent q).1 (RootIndexed.parent q).2) ≠ ∞} :=
        ((totalPotentialWeight_measurable potential (-1)).comp
            (RootIndexed.step_measurable (X := Mark)
              (RootIndexed.parent q).1 (RootIndexed.parent q).2 hparent))
          (measurableSet_singleton (∞ : ENNReal)) |>.compl
      have hweight' : Measurable fun field : RootIndexed.StepField Root α Mark =>
          totalPotentialWeight potential (-1)
            (field (RootIndexed.parent q).1 (RootIndexed.parent q).2) ≠ ∞ :=
        measurableSet_setOfPred.mp hweight
      have hposition' : Measurable fun field : RootIndexed.StepField Root α Mark =>
          RootIndexed.relativePositionAtGeneration initialPosition d
            (restartAnchor cutoff n) n q field ∈ window n :=
        measurableSet_setOfPred.mp hposition
      simpa [keep, hn, hdepth] using hweight'.and hposition'
    · apply measurableSet_setOfPred.mp
      simpa [keep, hn, hdepth] using hposition

/-- The total restarted construction has finite slices, although its public
type is the general set-valued causal population. -/
theorem ofRestartedRealPositionSets_finiteSlices
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n)) :
    (ofRestartedRealPositionSets initialPosition d hd initial hinitialDepth
      cutoff window hwindow upper hupper).FiniteSlices := by
  intro n field
  change (↑(selectedBy initial _ _ n field) :
    Set (RootIndexed.TreeNode Root α)).Finite
  exact (selectedBy initial _ _ n field).finite_toSet

/-- Every retained positive-generation particle lies in its prescribed
relative-position window. -/
theorem mem_ofRestartedRealPositionSets_window
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    {n : ℕ} {field : RootIndexed.StepField Root α Mark}
    {q : RootIndexed.TreeNode Root α}
    (hq : q ∈ ofRestartedRealPositionSets initialPosition d hd initial
      hinitialDepth cutoff window hwindow upper hupper (n + 1) field) :
    RootIndexed.relativePositionAtGeneration initialPosition d
      (restartAnchor cutoff (n + 1)) (n + 1) q field ∈
        window (n + 1) := by
  let potential : Potential Mark := ⟨d, hd⟩
  let keep : ℕ → RootIndexed.StepField Root α Mark →
      RootIndexed.TreeNode Root α → Prop := fun k sample p =>
    (k = 0 ∨ p.2.length ≠ k ∨ totalPotentialWeight potential (-1)
        (sample (RootIndexed.parent p).1 (RootIndexed.parent p).2) ≠ ∞) ∧
      RootIndexed.relativePositionAtGeneration initialPosition d
        (restartAnchor cutoff k) k p sample ∈ window k
  change q ∈ selectedBy initial keep _ (n + 1) field at hq
  exact (keep_of_mem_selectedBy_succ initial keep _ hq).2

/-- Every positive-time prefix of a retained particle satisfies the window
assigned to that time. -/
theorem mem_ofRestartedRealPositionSets_all_windows
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    {n : ℕ} {field : RootIndexed.StepField Root α Mark}
    {q : RootIndexed.TreeNode Root α}
    (hq : q ∈ ofRestartedRealPositionSets initialPosition d hd initial
      hinitialDepth cutoff window hwindow upper hupper n field)
    {k : ℕ} (hkpos : 0 < k) (hkn : k ≤ n) :
    RootIndexed.relativePositionAtGeneration initialPosition d
      (restartAnchor cutoff k) k (q.1, q.2.take k) field ∈
        window k := by
  let P := ofRestartedRealPositionSets initialPosition d hd initial
    hinitialDepth cutoff window hwindow upper hupper
  have hprefix : (q.1, q.2.take k) ∈ P k field :=
    P.prefix_mem_of_mem hq (k := k) hkn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  exact mem_ofRestartedRealPositionSets_window initialPosition d hd initial
    hinitialDepth cutoff window hwindow upper hupper hprefix

end RootIndexed.CausalPopulation
end ProbabilityTheory.BranchingRandomWalk
