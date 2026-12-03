/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.Iteration
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.Position
public import BranchProc.Combinatorics.UlamHarris.Generation

namespace BranchProc

@[expose] public section

/-!
# Original coordinates of iterated selected subtrees

Every finite adaptive subtree replacement is accompanied by a cumulative
root/address map back into the original field.  Both the step coordinates and
absolute positions are preserved exactly.
## Public declarations

Writing \(\rho_j(i)=(r_j(i),u_j(i))\) for the cumulative original root and
address after \(j\) replacements, the field and position coordinates obey

\[\begin{aligned}
\omega^{(j)}_i(v)&=\omega_{r_j(i)}(u_j(i)\mathbin{+\!\!+}v),\\
\operatorname{position}^{(j)}_i(v)
  &=\operatorname{position}_{r_j(i)}(u_j(i)\mathbin{+\!\!+}v).
\end{aligned}\]

* `RootIndexed.iteratedSelectedRoots` and `RootIndexed.iteratedSelectedAddress`
  recursively record the original root and path corresponding to a root or
  particle after finitely many adaptive subtree replacements.
  `iteratedSelectedRoots_zero` gives the initial address, and
  `iteratedSelectedSubtreeStepField_apply` and
  `iteratedSelectedSubtreeStepField_eq_at_address` identify every iterated
  field coordinate with its original coordinate.
* `map_iteratedSelectedSubtreeStepField` transfers any deterministic
  functional of a step through this coordinate identification.
* `iteratedSelectedInitialPosition` records the absolute starting positions;
  `position_iteratedSelectedSubtreeStepField` and
  `position_iteratedSelectedAddress` prove exact position preservation.
* `iteratedSelectedAddress_injective` proves that same-generation injective
  choices at every stage give an injective cumulative address map.
-/

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

/-- Cumulative original root and address of a root after finitely many
adaptive subtree replacements. -/
def RootIndexed.iteratedSelectedRoots
    {Root α X : Type*}
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α) :
    ℕ → RootIndexed.StepField Root α X → Root → Root × TreeNode α
  | 0, _, i => (i, [])
  | j + 1, step, i =>
      let current := chosen j
        (RootIndexed.iteratedSelectedSubtreeStepField chosen j step) i
      let previous := RootIndexed.iteratedSelectedRoots chosen j step current.1
      (previous.1, previous.2 ++ current.2)

@[simp] theorem RootIndexed.iteratedSelectedRoots_zero
    {Root α X : Type*}
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α)
    (step : RootIndexed.StepField Root α X) (i : Root) :
    RootIndexed.iteratedSelectedRoots chosen 0 step i = (i, []) :=
  rfl

/-- Reading the iterated field is exactly reading the corresponding rebased
coordinate of the original field. -/
theorem RootIndexed.iteratedSelectedSubtreeStepField_apply
    {Root α X : Type*}
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α) :
    ∀ j (step : RootIndexed.StepField Root α X) (i : Root)
      (v : TreeNode α),
      RootIndexed.iteratedSelectedSubtreeStepField chosen j step i v =
        step (RootIndexed.iteratedSelectedRoots chosen j step i).1
          ((RootIndexed.iteratedSelectedRoots chosen j step i).2 ++ v) := by
  intro j
  induction j with
  | zero =>
      intro step i v
      rfl
  | succ j ih =>
      intro step i v
      simp only [RootIndexed.iteratedSelectedSubtreeStepField_succ,
        Function.comp_apply, RootIndexed.selectedSubtreeStepFieldVector,
        RootIndexed.subtreeStepFieldVector]
      rw [ih]
      simp only [RootIndexed.iteratedSelectedRoots, List.append_assoc]

/-- Embed an arbitrary particle address of the iterated field into the
original root-indexed field. -/
def RootIndexed.iteratedSelectedAddress
    {Root α X : Type*}
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α)
    (j : ℕ) (step : RootIndexed.StepField Root α X)
    (p : RootIndexed.TreeNode Root α) : RootIndexed.TreeNode Root α :=
  let original := RootIndexed.iteratedSelectedRoots chosen j step p.1
  (original.1, original.2 ++ p.2)

/-- Every step read at an iterated particle is definitionally the step at its
embedded original address. -/
theorem RootIndexed.iteratedSelectedSubtreeStepField_eq_at_address
    {Root α X : Type*}
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α)
    (j : ℕ) (step : RootIndexed.StepField Root α X)
    (p : RootIndexed.TreeNode Root α) :
    RootIndexed.iteratedSelectedSubtreeStepField chosen j step p.1 p.2 =
      step (RootIndexed.iteratedSelectedAddress chosen j step p).1
        (RootIndexed.iteratedSelectedAddress chosen j step p).2 :=
  RootIndexed.iteratedSelectedSubtreeStepField_apply
    chosen j step p.1 p.2

/-- Applying any deterministic functional to a step gives the same result at
an iterated particle and its embedded original address. -/
theorem RootIndexed.map_iteratedSelectedSubtreeStepField
    {Root α X Y : Type*}
    (F : Step α X → Y)
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α)
    (j : ℕ) (step : RootIndexed.StepField Root α X)
    (p : RootIndexed.TreeNode Root α) :
    F (RootIndexed.iteratedSelectedSubtreeStepField chosen j step p.1 p.2) =
      F (step (RootIndexed.iteratedSelectedAddress chosen j step p).1
        (RootIndexed.iteratedSelectedAddress chosen j step p).2) := by
  rw [RootIndexed.iteratedSelectedSubtreeStepField_eq_at_address]

/-- Absolute initial positions of the iterated roots, expressed directly in
the original field. -/
def RootIndexed.iteratedSelectedInitialPosition
    {Root α Mark Position : Type*} [AddCommMonoid Position]
    (initial : Root → Position) (d : Mark → Position)
    (chosen : ℕ → RootIndexed.StepField Root α Mark →
      Root → Root × TreeNode α)
    (j : ℕ) (step : RootIndexed.StepField Root α Mark) : Root → Position :=
  fun i =>
    let original := RootIndexed.iteratedSelectedRoots chosen j step i
    RootIndexed.position initial d step original.1 original.2

/-- Iteration preserves every absolute position after translating the new
root to its cumulative original position. -/
theorem RootIndexed.position_iteratedSelectedSubtreeStepField
    {Root α Mark Position : Type*} [AddCommMonoid Position]
    (initial : Root → Position) (d : Mark → Position)
    (chosen : ℕ → RootIndexed.StepField Root α Mark →
      Root → Root × TreeNode α)
    (j : ℕ) (step : RootIndexed.StepField Root α Mark)
    (i : Root) (v : TreeNode α) :
    RootIndexed.position
        (RootIndexed.iteratedSelectedInitialPosition initial d chosen j step) d
        (RootIndexed.iteratedSelectedSubtreeStepField chosen j step) i v =
      RootIndexed.position initial d step
        (RootIndexed.iteratedSelectedRoots chosen j step i).1
        ((RootIndexed.iteratedSelectedRoots chosen j step i).2 ++ v) := by
  let original := RootIndexed.iteratedSelectedRoots chosen j step i
  have hfield :
      (RootIndexed.iteratedSelectedSubtreeStepField chosen j step) i =
        fun w => step original.1 (original.2 ++ w) := by
    funext w
    exact RootIndexed.iteratedSelectedSubtreeStepField_apply
      chosen j step i w
  rw [RootIndexed.position_append]
  unfold RootIndexed.iteratedSelectedInitialPosition
  change RootIndexed.position initial d step original.1 original.2 +
      Combinatorics.Branching.displaceWith d
        ((RootIndexed.iteratedSelectedSubtreeStepField chosen j step) i) [] v =
    _
  rw [hfield]

/-- Tuple form of the absolute-position correspondence, aligned with cloud
and coupling interfaces. -/
theorem RootIndexed.position_iteratedSelectedAddress
    {Root α Mark Position : Type*} [AddCommMonoid Position]
    (initial : Root → Position) (d : Mark → Position)
    (chosen : ℕ → RootIndexed.StepField Root α Mark →
      Root → Root × TreeNode α)
    (j : ℕ) (step : RootIndexed.StepField Root α Mark)
    (p : RootIndexed.TreeNode Root α) :
    RootIndexed.position
        (RootIndexed.iteratedSelectedInitialPosition initial d chosen j step) d
        (RootIndexed.iteratedSelectedSubtreeStepField chosen j step)
        p.1 p.2 =
      RootIndexed.position initial d step
        (RootIndexed.iteratedSelectedAddress chosen j step p).1
        (RootIndexed.iteratedSelectedAddress chosen j step p).2 :=
  RootIndexed.position_iteratedSelectedSubtreeStepField
    initial d chosen j step p.1 p.2

/-- Injective same-generation root choices at every stage give an injective
cumulative embedding of all iterated particle addresses into the original
field. -/
theorem RootIndexed.iteratedSelectedAddress_injective
    {Root α X : Type*}
    (chosen : ℕ → RootIndexed.StepField Root α X →
      Root → Root × TreeNode α)
    (generation : ℕ → ℕ)
    (hdepth : ∀ j step i,
      (chosen j step i).2.length = generation j)
    (hinj : ∀ j step, Function.Injective (chosen j step)) :
    ∀ j (step : RootIndexed.StepField Root α X),
      Function.Injective
        (RootIndexed.iteratedSelectedAddress chosen j step) := by
  intro j
  induction j with
  | zero =>
      intro step p q h
      simpa [RootIndexed.iteratedSelectedAddress] using h
  | succ j ih =>
      intro step
      let current := RootIndexed.iteratedSelectedSubtreeStepField chosen j step
      let roots := chosen j current
      have hstage : Function.Injective (fun p : RootIndexed.TreeNode Root α =>
          ((roots p.1).1, (roots p.1).2 ++ p.2)) :=
        Combinatorics.UlamHarris.RootIndexed.appendAddresses_injective roots
          (hdepth j current) (hinj j current)
      intro p q h
      apply hstage
      apply ih step
      simpa [RootIndexed.iteratedSelectedAddress,
        RootIndexed.iteratedSelectedRoots, current, roots,
        List.append_assoc] using h

end ProbabilityTheory.BranchingRandomWalk
