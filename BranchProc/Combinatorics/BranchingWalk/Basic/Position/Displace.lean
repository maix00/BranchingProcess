/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.State.Recursion
public import Mathlib.Algebra.BigOperators.Fin

namespace BranchProc

/-!
# Displacement along a path

## Public declarations

The path displacement is accumulated edge by edge, and the partial form
records whether every edge is present:

\[
\operatorname{displace}(\beta,v,[])=0,\qquad
\operatorname{displace}(\beta,v,i::p)
=\operatorname{value}'(\beta(v),i)+\operatorname{displace}(\beta,v++[i],p),
\qquad
\operatorname{displace?}(\beta,v,p)=\operatorname{some}(x)
\iff \operatorname{surviveAlong}(\beta,v,p)\land
\operatorname{displace}(\beta,v,p)=x.
\]

`displace β v p` is the displacement from the address `v` to the address
`v ++ p`: it sums the zero-defaulted marks of the slots of `p`, reading each
slot at the address it is met at. The current address is carried along
explicitly, so no index arithmetic (`take`, `getElem!`) is needed. Absent slots
contribute zero, so it is the algebraic extension of the displacement.
The additive specialization, partial observation, and append/rebase identities need
only an `AddMonoid`; the unordered finite-sum formulas below require an
`AddCommMonoid`.

The root displacement is `displace β [] u`, written out at the call sites
rather than packaged in a second definition. The sum over prefixes
is kept as a bridge lemma, in a `Finset.range` and a `Fin` form. The partial
observation that records absence is `displace? β v p`, with the root form
`displace? β [] u`. Root-indexed displacement is the single-root displacement
read at one fixed root, so it is not defined here either: the
`ProbabilityTheory.BranchingRandomWalk.RootIndexed` layer wraps these
definitions root by root.

The public declarations are:

- `displace β v p` specializes `stateAlong` to $F(s,e)=s+e$, reading each edge
  at the address reached so far. `displace_nil` gives `displace β v [] = 0`,
  and `displace_cons` gives
  `displace β v (i :: p) = value' (β v) i + displace β (v ++ [i]) p`.
- `displace_append` splits a path at concatenation, and `displace_rebase`
  identifies a shifted step field with a shifted starting address.
- `displace_eq_sum` and `displace_eq_sum_fin`, under an `AddCommMonoid`, give
  the corresponding sums over `Finset.range p.length` and `Fin p.length`.
- `displace_append_singleton` and `displace_append_two` give the one-edge and
  two-edge root formulas.
- `displace? β v p` returns `some` of the displacement when every edge is
  present and `none` otherwise. `displace?_nil` and `displace?_cons` give its
  recursion; `displace?_eq_none_iff` and `displace?_isSome_iff` characterize
  absence and presence, while `displace?_eq_some_iff` states
  `displace? β v p = some x ↔ surviveAlong β v p ∧ displace β v p = x`.
- `displace?_eq_some_sum_iff` and `displace?_eq_some_sum_fin_iff` give the
  finite-sum forms of the realized-path characterization, and
  `displace?_append_singleton` gives its root one-edge form.
-/

@[expose] public section

/-!
# The partial displacement

`displace? β v p` specializes `stateAlong?` to the additive update.
The latter observes the same state recursion and returns `none` when the
path is absent. Survival is constructively decidable by inspecting optional
child slots. The realized-path and prefix-sum identities follow from these
definitions.
-/

namespace Combinatorics

namespace Branching

open _root_.BranchProc.Combinatorics.UlamHarris



/-- The displacement from the address `v` along the remaining path `p`. The
current address is carried along explicitly, so no index arithmetic (`take`,
`getElem!`) is needed. -/
def displace {α : Type*} {X : Type*} [AddMonoid X]
    (β : StepField α X) (v p : TreeNode α) : X :=
  stateAlong (fun s e ↦ s + e) β 0 v p

private lemma stateAlong_add_initial {α X : Type*} [AddMonoid X]
    (β : StepField α X) (s : X) (v p : TreeNode α) :
    stateAlong (fun x e ↦ x + e) β s v p = s + displace β v p := by
  induction p generalizing s v with
  | nil => simp [displace]
  | cons i p ih =>
      simp only [stateAlong_cons, displace]
      rw [ih, ih (s := (β v i).elim 0 (fun e ↦ 0 + e))]
      cases β v i <;> simp [add_assoc]

@[simp] theorem displace_nil {α : Type*} {X : Type*}
    [AddMonoid X] (β : StepField α X) (v : TreeNode α) :
    displace β v [] = 0 := rfl

theorem displace_cons {α : Type*} {X : Type*} [AddMonoid X]
    (β : StepField α X) (v : TreeNode α) (i : α) (p : TreeNode α) :
    displace β v (i :: p) =
      value' (β v) i +
        displace β (v ++ [i]) p := by
  change stateAlong (fun s e ↦ s + e) β 0 v (i :: p) = _
  rw [stateAlong_cons, stateAlong_add_initial]
  cases h : β v i <;> simp [h, value']

/-- The displacement splits an appended path, moving the starting address by
the first part. -/
theorem displace_append {α : Type*} {X : Type*} [AddMonoid X]
    (β : StepField α X) (v p q : TreeNode α) :
    displace β v (p ++ q) =
      displace β v p +
        displace β (v ++ p) q := by
  induction p generalizing v with
  | nil => simp [displace]
  | cons i p ih =>
      have hpath : v ++ (i :: p) = (v ++ [i]) ++ p := by simp
      rw [List.cons_append, displace_cons,
        displace_cons, ih (v := v ++ [i]), hpath, add_assoc]

/-- Re-basing the step field below a prefix `u` is the same as moving the
starting address by `u`. -/
theorem displace_rebase {α : Type*} {X : Type*} [AddMonoid X]
    (β : StepField α X) (u v p : TreeNode α) :
    displace (fun w => β (u ++ w)) v p =
      displace β (u ++ v) p := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
      have hpath : u ++ (v ++ [i]) = (u ++ v) ++ [i] := by simp
      rw [displace_cons, displace_cons,
        ih (v := v ++ [i]), hpath]

/-- The prefix-sum formula, in the form that carries the starting
address. For `j < p.length` the option `p[j]?` is `some p_j`; the `getD 0`
guards the out-of-range indices. -/
theorem displace_eq_sum {α : Type*} {X : Type*} [AddCommMonoid X]
    (β : StepField α X) (v : TreeNode α) (p : TreeNode α) :
    displace β v p =
      ∑ j ∈ Finset.range p.length,
        (Option.map (value' (β (v ++ p.take j))) (p[j]?)).getD 0 := by
  induction p generalizing v with
  | nil => simp [displace]
  | cons i p ih =>
      rw [displace_cons, ih (v := v ++ [i]),
        List.length_cons, Finset.sum_range_succ']
      have hzero : (Option.map (value'
            (β (v ++ (i :: p).take 0))) ((i :: p)[0]?)).getD 0 =
          value' (β v) i := by simp
      have hshift : (∑ k ∈ Finset.range p.length,
            (Option.map (value'
              (β (v ++ (i :: p).take (k + 1)))) ((i :: p)[k + 1]?)).getD 0) =
          ∑ k ∈ Finset.range p.length,
            (Option.map (value' (β ((v ++ [i]) ++ p.take k)))
              (p[k]?)).getD 0 := by
        apply Finset.sum_congr rfl
        intro k _
        have hpath : v ++ (i :: p.take k) = (v ++ [i]) ++ p.take k := by simp
        rw [List.take_succ_cons, List.getElem?_cons_succ, hpath]
      rw [hshift, hzero]
      exact add_comm _ _

/-- The same sum indexed by `Fin p.length`, in the form that carries the
starting address. Every index comes with its own bound, so the summand is the
slot at that index and no `getD` guard is needed. -/
theorem displace_eq_sum_fin {α : Type*} {X : Type*}
    [AddCommMonoid X]
    (β : StepField α X) (v p : TreeNode α) :
    displace β v p =
      ∑ j : Fin p.length, value' (β (v ++ p.take j)) (p[j]) := by
  induction p generalizing v with
  | nil => simp [displace]
  | cons i p ih =>
      rw [displace_cons]
      change value' (β v) i +
          displace β (v ++ [i]) p =
        ∑ j : Fin (p.length + 1),
          value' (β (v ++ (i :: p).take j)) ((i :: p)[j])
      rw [Fin.sum_univ_succ, ih (v := v ++ [i])]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro k _
        congr 2
        simp

/-- Increment of one step from the root: the displacement of `u ++ [i]` is the
displacement of `u` plus the mark of the slot at `i`. -/
theorem displace_append_singleton {α : Type*} {X : Type*}
    [AddMonoid X]
    (β : StepField α X) (u : TreeNode α) (i : α) :
    displace β [] (u ++ [i]) =
      displace β [] u + value' (β u) i := by
  rw [displace_append, List.nil_append, displace_cons, displace_nil, add_zero]

/-- Increment of two steps from the root, in the order in which the two slots
are met. -/
theorem displace_append_two {α : Type*} {X : Type*}
    [AddMonoid X]
    (β : StepField α X) (u : TreeNode α)
    (i j : α) :
    displace β [] (u ++ [i, j]) =
      displace β [] u +
        value' (β u) i +
        value' (β (u ++ [i])) j := by
  rw [show u ++ [i, j] = (u ++ [i]) ++ [j] by simp]
  rw [displace_append_singleton]
  rw [displace_append_singleton]

end Branching

end Combinatorics

namespace Combinatorics

namespace Branching

open _root_.BranchProc.Combinatorics.UlamHarris



/-- The optional state-update observation for addition, started at zero. -/
def displace? {α X : Type*} [AddMonoid X]
    (β : StepField α X) (v p : TreeNode α) : Option X :=
  stateAlong? (fun s e ↦ s + e) β 0 v p

@[simp] theorem displace?_nil {α X : Type*} [AddMonoid X]
    (β : StepField α X) (v : TreeNode α) :
    displace? β v [] = some 0 := by simp [displace?]

theorem displace?_cons {α X : Type*} [AddMonoid X]
    (β : StepField α X) (v : TreeNode α) (i : α) (p : TreeNode α) :
    displace? β v (i :: p) =
      (β v i).bind fun x =>
        (displace? β (v ++ [i]) p).map fun y => x + y := by
  classical
  simp only [displace?, stateAlong?, surviveAlong_cons, stateAlong_cons]
  cases h : β v i with
  | none => simp [h, survive]
  | some x =>
    have hs : survive (β v) i := ⟨x, h⟩
    by_cases hp : surviveAlong β (v ++ [i]) p
    · simp only [Option.bind_some, Option.elim_some, zero_add, hs, true_and,
        hp, ite_true, Option.map_some]
      exact congrArg some (stateAlong_add_initial β x (v ++ [i]) p)
    · simp [hs, hp]

theorem displace?_eq_none_iff {α X : Type*} [AddMonoid X]
    (β : StepField α X) (v p : TreeNode α) :
    displace? β v p = none ↔
      ¬ surviveAlong β v p := by
  classical
  simp [displace?, stateAlong?]

/-- On a realized path the partial recursion returns the total displacement
mark. -/
private lemma displace?_eq_some_of_survive {α X : Type*}
    [AddMonoid X] (β : StepField α X) (v p : TreeNode α)
    (h : surviveAlong β v p) :
    displace? β v p = some (displace β v p) := by
  simp [displace?, stateAlong?, h, displace]

/-- The three readings of the partial mark — it has a value, the path is
realized, and that value is the total displacement — are one statement. -/
theorem displace?_eq_some_iff {α X : Type*} [AddMonoid X]
    (β : StepField α X) (v p : TreeNode α) (x : X) :
    displace? β v p = some x ↔
      surviveAlong β v p ∧
        displace β v p = x := by
  constructor
  · intro h
    by_cases hp : surviveAlong β v p
    · have htot := displace?_eq_some_of_survive β v p hp
      rw [htot] at h
      exact ⟨hp, Option.some.inj h⟩
    · have hnone := (displace?_eq_none_iff β v p).mpr hp
      rw [hnone] at h
      exact absurd h (by simp)
  · rintro ⟨hp, rfl⟩
    exact displace?_eq_some_of_survive β v p hp

theorem displace?_isSome_iff {α X : Type*} [AddMonoid X]
    (β : StepField α X) (v p : TreeNode α) :
    (displace? β v p).isSome ↔
      surviveAlong β v p := by
  cases h : displace? β v p with
  | none => simp [(displace?_eq_none_iff β v p).mp h]
  | some x =>
      have hp : surviveAlong β v p :=
        ((displace?_eq_some_iff β v p x).mp h).1
      simp [hp]

/-- The partial mark in range-indexed sum form: it is `some x`
exactly when the address is realized and the displacement equals `x`.
The `getD 0` guard absorbs the indices outside the range; realizability is
carried separately by the first conjunct. -/
theorem displace?_eq_some_sum_iff {α X : Type*} [AddCommMonoid X]
    (step : StepField α X) (v p : TreeNode α) (x : X) :
    displace? step v p = some x ↔
      surviveAlong step v p ∧
        (∑ j ∈ Finset.range p.length,
          (Option.map (value' (step (v ++ p.take j))) (p[j]?)).getD 0) = x := by
  rw [displace?_eq_some_iff, displace_eq_sum]

/-- The partial mark in the `Fin`-indexed sum form, from the root. -/
theorem displace?_eq_some_sum_fin_iff {α X : Type*} [AddCommMonoid X]
    (step : StepField α X) (u : TreeNode α) (x : X) :
    displace? step [] u = some x ↔
      (∀ j : Fin u.length, survive (step (u.take j)) (u[j])) ∧
        (∑ j : Fin u.length, value' (step (u.take j)) (u[j])) = x := by
  rw [displace?_eq_some_iff, surviveAlong_root_iff_forall_fin,
    displace_eq_sum_fin]
  simp only [List.nil_append]

/-- Appending one step from the root: the partial mark at `u ++ [i]` is `some`
of the incremented total exactly when `u` is realized and the slot at `i` is
survive. This replaces the earlier statement that wrapped the total definition
in an `if`, which forced a `Classical.propDecidable` instance into the
conclusion. -/
theorem displace?_append_singleton
    {α X : Type*} [AddMonoid X]
    (step : StepField α X) (u : TreeNode α) (i : α) :
    displace? step [] (u ++ [i]) =
        some (displace step [] u + value' (step u) i) ↔
      surviveAlong step [] u ∧ survive (step u) i := by
  rw [displace?_eq_some_iff, surviveAlong_root_append_singleton_iff,
    displace_append_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

end Branching

end Combinatorics

end
