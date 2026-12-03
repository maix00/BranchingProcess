/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Decomposition.Generation
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.Position
import all BranchProc.Topology.Algebra.InfiniteSum.ENNReal.PairPartition

namespace BranchProc

/-!
# Branching decomposition of ancestral-path observables

The first selected child slot is quantified over.  No slot is distinguished in the
model.  The remaining history is evaluated in the corresponding descendant
field and then prefixed with the initial position.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.weightedPathGeneration_succ`
  decomposes the weighted generation-$(n+1)$ path sum over first-child slots:
  $\widehat Z_{n+1}(F,x,\omega)=\sum_i
    e^{-V(\omega_{\varnothing},i)}\widehat Z_n(F_x,
    x+V(\omega_{\varnothing},i),\omega_{[i]})$.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGeneration_succ` gives the
  corresponding unweighted recursion, with each child contribution gated by
  its survival event.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathPotential_subtreeStepFieldVector_eq_position_sub`
  identifies a descendant path potential in a rebased subtree with the
  difference between its endpoint and root positions in the original field.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationChildObservable`
  defines the generation-`n` path count after fixing the root step and one
  child slot.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationChildObservable_measurable`
  states that this observable is measurable in the root step and descendant
  field whenever the terminal path observable is measurable.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGeneration_succ_sq_eq_childPairSum`
  identifies the squared generation-$(n+1)$ path count with the ordered sum
  $\sum_{i,j} C_i C_j$ of first-child continuation counts.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGeneration_succ_sq_eq_diagonal_add_offDiagonal`
  splits this square into equal-child and distinct-child terms:
  $Z_{n+1}^2=\sum_i C_i^2+\sum_{i\ne j}C_iC_j$.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.RandomWalk

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

/-- The path potential in a subtree rooted at `(r, q)` equals the difference
between the original endpoint position and the original position at `(r, q)`.
This identity works for any measurable real-valued potential on the edge
marks. -/
theorem pathPotential_subtreeStepFieldVector_eq_position_sub
    {Root ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (field : RootIndexed.StepField Root ι X)
    (r : Root) (q v : TreeNode ι) :
    pathPotential φ
        (RootIndexed.subtreeStepFieldVector
          (fun _ : Unit => (r, q)) field ()) v =
      RootIndexed.position (fun _ : Root => (0 : ℝ)) φ field r (q ++ v) -
        RootIndexed.position (fun _ : Root => (0 : ℝ)) φ field r q := by
  let roots : Unit → Root × TreeNode ι := fun _ => (r, q)
  have hposition := RootIndexed.position_subtreeStepFieldVector
    (initial := fun _ : Root => (0 : ℝ)) (d := φ) field roots () v
  have hroot := RootIndexed.position_subtreeStepFieldVector
    (initial := fun _ : Root => (0 : ℝ)) (d := φ) field roots () []
  have hsplit :
      RootIndexed.position
          (RootIndexed.subtreeInitialPosition
            (fun _ : Root => (0 : ℝ)) φ field roots) φ
          (RootIndexed.subtreeStepFieldVector roots field) () v =
        RootIndexed.position
            (RootIndexed.subtreeInitialPosition
              (fun _ : Root => (0 : ℝ)) φ field roots) φ
            (RootIndexed.subtreeStepFieldVector roots field) () [] +
          pathPotential φ (RootIndexed.subtreeStepFieldVector roots field ()) v := by
    simp [RootIndexed.position, RootIndexed.subtreeInitialPosition,
      RootIndexed.displace, pathPotential,
      Combinatorics.Branching.displaceWith]
  rw [hsplit, hroot] at hposition
  have hposition' :
      RootIndexed.position (fun _ : Root => (0 : ℝ)) φ field r q +
          pathPotential φ (RootIndexed.subtreeStepFieldVector
            (fun _ : Unit => (r, q)) field ()) v =
        RootIndexed.position (fun _ : Root => (0 : ℝ)) φ field r (q ++ v) := by
    simpa [roots] using hposition
  linarith

/-- The weighted path observable at generation `n + 1` decomposes over every
surviving first-generation child and its descendant field. -/
theorem weightedPathGeneration_succ
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 2) → ℝ) → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) :
    weightedPathGeneration φ (n + 1) F x ω =
      ∑' i : ι, realizedPotentialWeight φ (-1) (ω []) i *
        weightedPathGeneration φ n
          (fun tail => F (prependHistory x tail))
          (x + (ω []).potentialValue' φ i)
          (subtreeStepField [i] ω) := by
  classical
  rw [weightedPathGeneration]
  let generation : Set (TreeNode ι) := {u | u.length = n + 1}
  calc
    (∑' u : TreeNode ι, weightedPathGenerationTerm φ (n + 1) F x u ω) =
        ∑' u : TreeNode ι, generation.indicator
          (fun u => weightedPathGenerationTerm φ (n + 1) F x u ω) u := by
      apply tsum_congr
      intro u
      by_cases hu : u.length = n + 1
      · simp [generation, hu]
      · simp [generation, hu, weightedPathGenerationTerm, Set.indicator]
    _ = ∑' u : generation,
        weightedPathGenerationTerm φ (n + 1) F x u.1 ω := by
      exact (tsum_subtype generation
        (fun u => weightedPathGenerationTerm φ (n + 1) F x u ω)).symm
    _ = ∑' p : ι × {v : TreeNode ι // v.length = n},
        weightedPathGenerationTerm φ (n + 1) F x
          ((generationConsEquiv ι n) p).1 ω := by
      exact (Equiv.tsum_eq (generationConsEquiv ι n)
        (fun u : generation =>
          weightedPathGenerationTerm φ (n + 1) F x u.1 ω)).symm
    _ = ∑' i : ι, ∑' v : {v : TreeNode ι // v.length = n},
        weightedPathGenerationTerm φ (n + 1) F x (i :: v.1) ω := by
      change (∑' p : ι × {v : TreeNode ι // v.length = n},
        weightedPathGenerationTerm φ (n + 1) F x (p.1 :: p.2.1) ω) = _
      exact ENNReal.tsum_prod (f := fun i
          (v : {v : TreeNode ι // v.length = n}) =>
        weightedPathGenerationTerm φ (n + 1) F x (i :: v.1) ω)
    _ = ∑' i : ι, realizedPotentialWeight φ (-1) (ω []) i *
        weightedPathGeneration φ n
          (fun tail => F (prependHistory x tail))
          (x + (ω []).potentialValue' φ i)
          (subtreeStepField [i] ω) := by
      apply tsum_congr
      intro i
      rw [weightedPathGeneration, ← ENNReal.tsum_mul_left]
      calc
        (∑' v : {v : TreeNode ι // v.length = n},
            weightedPathGenerationTerm φ (n + 1) F x (i :: v.1) ω) =
            ∑' v : {v : TreeNode ι // v.length = n},
              realizedPotentialWeight φ (-1) (ω []) i *
                weightedPathGenerationTerm φ n
                  (fun tail => F (prependHistory x tail))
                  (x + (ω []).potentialValue' φ i) v.1
                  (subtreeStepField [i] ω) := by
          apply tsum_congr
          intro v
          by_cases hi : survive (ω []) i
          · by_cases hv : surviveAlong (subtreeStepField [i] ω) [] v.1
            · have hv' : surviveAlong ω [i] v.1 :=
                (surviveAlong_rebase ω [i] [] v.1).mp hv
              have hpath : surviveAlong ω [] (i :: v.1) := by
                simpa [surviveAlong] using And.intro hi hv'
              have hmem : (i :: v.1).length = n + 1 ∧
                  surviveAlong ω [] (i :: v.1) :=
                ⟨by simp [v.2], hpath⟩
              have hmemSub : v.1.length = n ∧
                  surviveAlong (subtreeStepField [i] ω) [] v.1 :=
                ⟨v.2, hv⟩
              simp only [weightedPathGenerationTerm, Set.indicator_apply,
                Set.mem_ofPred_eq, hmem, hmemSub]
              rw [pathPotential_cons, pathHistory_cons]
              simp only [realizedPotentialWeight, hi, ite_true, neg_one_mul]
              rw [show -((ω []).potentialValue' φ i +
                    pathPotential φ (subtreeStepField [i] ω) v.1) =
                  -(ω []).potentialValue' φ i +
                    -pathPotential φ (subtreeStepField [i] ω) v.1 by ring]
              rw [Real.exp_add, ENNReal.ofReal_mul
                (Real.exp_nonneg (-(ω []).potentialValue' φ i))]
              simp [mul_assoc]
            · have hv' : ¬ surviveAlong ω [i] v.1 := by
                intro h
                exact hv ((surviveAlong_rebase ω [i] [] v.1).mpr h)
              have hpath : ¬ surviveAlong ω [] (i :: v.1) := by
                simpa [surviveAlong, hi] using hv'
              simp [weightedPathGenerationTerm, v.2, hpath, hv,
                realizedPotentialWeight, hi]
          · have hpath : ¬ surviveAlong ω [] (i :: v.1) := by
              simp [surviveAlong, hi]
            simp [weightedPathGenerationTerm, v.2, hpath,
              realizedPotentialWeight, hi]
        _ = ∑' v : TreeNode ι, {v | v.length = n}.indicator
              (fun v => realizedPotentialWeight φ (-1) (ω []) i *
                weightedPathGenerationTerm φ n
                  (fun tail => F (prependHistory x tail))
                  (x + (ω []).potentialValue' φ i) v
                  (subtreeStepField [i] ω)) v := by
          exact tsum_subtype {v : TreeNode ι | v.length = n}
            (fun v => realizedPotentialWeight φ (-1) (ω []) i *
              weightedPathGenerationTerm φ n
                (fun tail => F (prependHistory x tail))
                (x + (ω []).potentialValue' φ i) v
                (subtreeStepField [i] ω))
        _ = ∑' v : TreeNode ι,
              realizedPotentialWeight φ (-1) (ω []) i *
                weightedPathGenerationTerm φ n
                  (fun tail => F (prependHistory x tail))
                  (x + (ω []).potentialValue' φ i) v
                  (subtreeStepField [i] ω) := by
          apply tsum_congr
          intro v
          by_cases hv : v.length = n
          · simp [hv]
          · simp [hv, weightedPathGenerationTerm]

/-- The corresponding first-generation decomposition without exponential
weights. -/
theorem pathGeneration_succ
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 2) → ℝ) → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) :
    pathGeneration φ (n + 1) F x ω =
      ∑' i : ι, survivingPotentialTest φ
        (fun y => pathGeneration φ n
          (fun tail => F (prependHistory x tail)) (x + y)
          (subtreeStepField [i] ω)) (ω []) i := by
  classical
  rw [pathGeneration]
  let generation : Set (TreeNode ι) := {u | u.length = n + 1}
  calc
    (∑' u : TreeNode ι, pathGenerationTerm φ (n + 1) F x u ω) =
        ∑' u : TreeNode ι, generation.indicator
          (fun u => pathGenerationTerm φ (n + 1) F x u ω) u := by
      apply tsum_congr
      intro u
      by_cases hu : u.length = n + 1
      · simp [generation, hu]
      · simp [generation, hu, pathGenerationTerm, Set.indicator]
    _ = ∑' u : generation,
        pathGenerationTerm φ (n + 1) F x u.1 ω := by
      exact (tsum_subtype generation
        (fun u => pathGenerationTerm φ (n + 1) F x u ω)).symm
    _ = ∑' p : ι × {v : TreeNode ι // v.length = n},
        pathGenerationTerm φ (n + 1) F x
          ((generationConsEquiv ι n) p).1 ω := by
      exact (Equiv.tsum_eq (generationConsEquiv ι n)
        (fun u : generation =>
          pathGenerationTerm φ (n + 1) F x u.1 ω)).symm
    _ = ∑' i : ι, ∑' v : {v : TreeNode ι // v.length = n},
        pathGenerationTerm φ (n + 1) F x (i :: v.1) ω := by
      change (∑' p : ι × {v : TreeNode ι // v.length = n},
        pathGenerationTerm φ (n + 1) F x (p.1 :: p.2.1) ω) = _
      exact ENNReal.tsum_prod (f := fun i
          (v : {v : TreeNode ι // v.length = n}) =>
        pathGenerationTerm φ (n + 1) F x (i :: v.1) ω)
    _ = ∑' i : ι, survivingPotentialTest φ
        (fun y => pathGeneration φ n
          (fun tail => F (prependHistory x tail)) (x + y)
          (subtreeStepField [i] ω)) (ω []) i := by
      apply tsum_congr
      intro i
      unfold survivingPotentialTest
      by_cases hi : survive (ω []) i
      · simp only [hi, ite_true]
        rw [pathGeneration]
        calc
          (∑' v : {v : TreeNode ι // v.length = n},
              pathGenerationTerm φ (n + 1) F x (i :: v.1) ω) =
              ∑' v : {v : TreeNode ι // v.length = n},
                pathGenerationTerm φ n
                  (fun tail => F (prependHistory x tail))
                  (x + (ω []).potentialValue' φ i) v.1
                  (subtreeStepField [i] ω) := by
            apply tsum_congr
            intro v
            by_cases hv : surviveAlong (subtreeStepField [i] ω) [] v.1
            · have hv' : surviveAlong ω [i] v.1 :=
                  (surviveAlong_rebase ω [i] [] v.1).mp hv
              have hpath : surviveAlong ω [] (i :: v.1) := by
                simpa [surviveAlong] using And.intro hi hv'
              simp [pathGenerationTerm, v.2, hpath, hv, pathHistory_cons]
            · have hv' : ¬ surviveAlong ω [i] v.1 := by
                intro h
                exact hv ((surviveAlong_rebase ω [i] [] v.1).mpr h)
              have hpath : ¬ surviveAlong ω [] (i :: v.1) := by
                simpa [surviveAlong, hi] using hv'
              simp [pathGenerationTerm, v.2, hpath, hv]
          _ = ∑' v : TreeNode ι, {v | v.length = n}.indicator
                (fun v => pathGenerationTerm φ n
                  (fun tail => F (prependHistory x tail))
                  (x + (ω []).potentialValue' φ i) v
                  (subtreeStepField [i] ω)) v := by
            exact tsum_subtype {v : TreeNode ι | v.length = n}
              (fun v => pathGenerationTerm φ n
                (fun tail => F (prependHistory x tail))
                (x + (ω []).potentialValue' φ i) v
                (subtreeStepField [i] ω))
          _ = ∑' v : TreeNode ι, pathGenerationTerm φ n
                (fun tail => F (prependHistory x tail))
                (x + (ω []).potentialValue' φ i) v
                (subtreeStepField [i] ω) := by
            apply tsum_congr
            intro v
            by_cases hv : v.length = n
            · simp [hv]
            · simp [hv, pathGenerationTerm]
      · simp only [hi, ite_false]
        apply ENNReal.tsum_eq_zero.mpr
        intro v
        simp [pathGenerationTerm, hi, surviveAlong]
/-- The one-child generation-`n` path count after a fixed root
reproduction step. -/
noncomputable def pathGenerationChildObservable
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 2) → ℝ) → ℝ≥0∞)
    (x : ℝ) (i : ℕ) (ξ : Step ℕ X) (η : StepField ℕ X) : ℝ≥0∞ :=
  survivingPotentialTest φ
    (fun y => Spine.pathGeneration φ n
      (fun tail => F (prependHistory x tail)) (x + y) η) ξ i

theorem pathGenerationChildObservable_measurable
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 2) → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (x : ℝ) (i : ℕ) :
    Measurable (Function.uncurry
      (pathGenerationChildObservable φ n F x i)) := by
  let tailTest : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun tail => F (prependHistory x tail)
  have htailTest : Measurable tailTest :=
    hF.comp ((prependHistory_joint_measurable n).comp
      (measurable_const.prodMk measurable_id))
  unfold pathGenerationChildObservable survivingPotentialTest
  exact ((Spine.pathGeneration_joint_measurable φ n htailTest).comp
    (((measurable_const.add
      ((Step.potentialValue'_measurable φ i).comp measurable_fst))).prodMk
        measurable_snd)).ite
    ((survive_measurableSet i).preimage measurable_fst)
    measurable_const


/-- The square of a generation-`n + 1` path count expands into ordered
pairs of first-generation child subtrees. This is the first split in the
most-recent-common-ancestor decomposition of the path-count second moment. -/
theorem pathGeneration_succ_sq_eq_childPairSum
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 2) → ℝ) → ℝ≥0∞)
    (x : ℝ) (ω : StepField ι X) :
    let childCount : ι → ℝ≥0∞ := fun i =>
      survivingPotentialTest φ
        (fun y => Spine.pathGeneration φ n
          (fun tail => F (prependHistory x tail)) (x + y)
          (subtreeStepField [i] ω)) (ω []) i
    Spine.pathGeneration φ (n + 1) F x ω ^ 2 =
      ∑' p : ι × ι, childCount p.1 * childCount p.2 := by
  dsimp only
  let childCount : ι → ℝ≥0∞ := fun i =>
    survivingPotentialTest φ
      (fun y => Spine.pathGeneration φ n
        (fun tail => F (prependHistory x tail)) (x + y)
        (subtreeStepField [i] ω)) (ω []) i
  rw [Spine.pathGeneration_succ]
  change (∑' i : ι, childCount i) ^ 2 =
    ∑' p : ι × ι, childCount p.1 * childCount p.2
  rw [pow_two]
  calc
    (∑' i : ι, childCount i) * (∑' i : ι, childCount i) =
        ∑' i : ι, childCount i * (∑' j : ι, childCount j) := by
      rw [← ENNReal.tsum_mul_right]
    _ = ∑' i : ι, ∑' j : ι, childCount i * childCount j := by
      apply tsum_congr
      intro i
      rw [← ENNReal.tsum_mul_left]
    _ = ∑' p : ι × ι, childCount p.1 * childCount p.2 :=
      ENNReal.tsum_prod.symm

/-- The generation-`n + 1` path count square separates into pairs that
remain in one child subtree and pairs whose paths diverge at the root. -/
theorem pathGeneration_succ_sq_eq_diagonal_add_offDiagonal
    {ι X : Type*} [Countable ι] [DecidableEq ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 2) → ℝ) → ℝ≥0∞)
    (x : ℝ) (ω : StepField ι X) :
    let childCount : ι → ℝ≥0∞ := fun i =>
      survivingPotentialTest φ
        (fun y => Spine.pathGeneration φ n
          (fun tail => F (prependHistory x tail)) (x + y)
          (subtreeStepField [i] ω)) (ω []) i
    Spine.pathGeneration φ (n + 1) F x ω ^ 2 =
      (∑' i, childCount i ^ 2) +
        ∑' i, ∑' j, if i ≠ j then childCount i * childCount j else 0 := by
  classical
  let childCount : ι → ℝ≥0∞ := fun i =>
    survivingPotentialTest φ
      (fun y => Spine.pathGeneration φ n
        (fun tail => F (prependHistory x tail)) (x + y)
        (subtreeStepField [i] ω)) (ω []) i
  change Spine.pathGeneration φ (n + 1) F x ω ^ 2 =
    (∑' i, childCount i ^ 2) +
      ∑' i, ∑' j, if i ≠ j then childCount i * childCount j else 0
  calc
    Spine.pathGeneration φ (n + 1) F x ω ^ 2 =
        ∑' p : ι × ι, childCount p.1 * childCount p.2 := by
          exact pathGeneration_succ_sq_eq_childPairSum φ n F x ω
    _ = (∑' i, childCount i ^ 2) +
        ∑' i, ∑' j, if i ≠ j then childCount i * childCount j else 0 :=
      by
        simpa [pow_two] using
          ENNReal.tsum_prod_eq_tsum_diagonal_add_offDiagonal
            (fun p => childCount p.1 * childCount p.2)
end ProbabilityTheory.BranchingRandomWalk.Spine
