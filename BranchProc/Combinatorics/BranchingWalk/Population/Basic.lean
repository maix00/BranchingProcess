/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.Offspring
public import BranchProc.Combinatorics.BranchingWalk.StepField
public import BranchProc.Combinatorics.BranchingWalk.Step.Basic

namespace BranchProc

/-!
# Populations in a branching field

## Public declarations

A population follows the generation index, stays in the corresponding depth,
and each next slice lies among the present children of the current slice:

\[
P_n\subseteq\{p:|p.2|=n\},
\qquad
P_{n+1}\subseteq
\{(r,u\mathbin{++}[i]):(r,u)\in P_n,\ i\in\operatorname{support}(\operatorname{stepField}(r,u))\}.
\]

A population is indexed by the natural-number generations of one fixed
branching field.  It contains no probability space, filtration, measurability,
position, order, or selection mechanism.

The public API is:

- `Population stepField` is a sequence of sets of root-indexed tree nodes;
  its `depth` field says every node in generation `n` has address length `n`,
  and `successor` says generation `n + 1` is contained in the children of
  generation `n` allowed by `stepField`.
- The coercion to `ℕ → Set (RootIndexed.TreeNode Root α)` lets `P n` denote
  generation `n`.
- `Population.FiniteSlices P` asserts that each generation is finite.
  `FiniteSlices.toFinset` represents one such generation as a `Finset`, and
  `mem_toFinset` and `coe_toFinset` identify its membership and set value with
  the original generation.
-/

@[expose] public section

namespace Combinatorics.Branching

open _root_.BranchProc.Combinatorics.UlamHarris

/-- A set-valued population following a fixed root-indexed branching field. -/
structure Population {Root α X : Type*}
    (stepField : Root → StepField α X) where
  particles : ℕ → Set (RootIndexed.TreeNode Root α)
  depth : ∀ n p, p ∈ particles n → p.2.length = n
  successor : ∀ n,
    particles (n + 1) ⊆
      Population.offspringAddressSet (particles n)
        (fun p => support (stepField p.1 p.2))

namespace Population

variable {Root α X : Type*} {stepField : Root → StepField α X}

instance : CoeFun (Population stepField)
    (fun _ => ℕ → Set (RootIndexed.TreeNode Root α)) :=
  ⟨Population.particles⟩

/-- Layerwise finiteness is a property of a population, rather than a
restriction on the underlying set-valued population type. -/
def FiniteSlices (P : Population stepField) : Prop :=
  ∀ n, (P n).Finite

namespace FiniteSlices

/-- A finite representation of one slice, constructed only when an operation
actually needs `Finset`. -/
noncomputable def toFinset {P : Population stepField}
    (hP : P.FiniteSlices) (n : ℕ) :
    Finset (RootIndexed.TreeNode Root α) :=
  (hP n).toFinset

@[simp] theorem mem_toFinset {P : Population stepField}
    (hP : P.FiniteSlices) (n : ℕ)
    (p : RootIndexed.TreeNode Root α) :
    p ∈ hP.toFinset n ↔ p ∈ P n :=
  Set.Finite.mem_toFinset _

@[simp] theorem coe_toFinset {P : Population stepField}
    (hP : P.FiniteSlices) (n : ℕ) :
    ↑(hP.toFinset n) = P n :=
  Set.Finite.coe_toFinset _

end FiniteSlices

end Population
end Combinatorics.Branching
