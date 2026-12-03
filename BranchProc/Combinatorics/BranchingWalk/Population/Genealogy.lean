/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.Offspring

public import BranchProc.Combinatorics.BranchingWalk.Population.Basic
public import BranchProc.Combinatorics.UlamHarris.Relation
public import BranchProc.Combinatorics.BranchingWalk.Basic.Survival.SurviveAlong

namespace BranchProc

/-!
# Genealogy of populations

## Public declarations

For a set-valued population $P=(P_n)_{n\ge0}$, finite populations inherit
the same statements by forgetting their representation.

If $p=(r,u)\in P_n$, then $(r,[])\in P_0$ and
$\operatorname{surviveAlong}(\operatorname{stepField}(r),[],u)$. If
$q\in P_{n+1}$, then $\operatorname{parent}(q)\in P_n$; more generally,
for each $j\le n$, writing $u_{\le j}:=\operatorname{take}(j,u)$, one has
$(r,u_{\le j})\in P_j$.

The public API is:

- `Population.initial_mem_and_surviveAlong` says each node in generation `n`
  has its root in generation `0` and its address is a surviving path in the
  corresponding step field.
- `Population.initial_mem_of_mem` and `Population.surviveAlong_of_mem` give
  the two conclusions separately.
- `Population.parent_mem_of_mem_succ` says the parent of a generation
  `n + 1` node belongs to generation `n`.
- `Population.prefix_mem_of_mem` says every address prefix of a generation
  `n` node belongs to the generation indexed by that prefix's length.
-/

@[expose] public section

namespace Combinatorics.Branching.Population

open _root_.BranchProc.Combinatorics.UlamHarris

variable {Root α X : Type*} {stepField : Root → StepField α X}

theorem initial_mem_and_surviveAlong (P : Population stepField) :
    ∀ {n : ℕ} {p : RootIndexed.TreeNode Root α},
      p ∈ P n →
        (p.1, []) ∈ P 0 ∧ surviveAlong (stepField p.1) [] p.2 := by
  intro n
  induction n with
  | zero =>
      intro p hp
      have hnil : p.2 = [] := by simpa using P.depth 0 p hp
      have hp_eq : p = (p.1, []) := Prod.ext rfl hnil
      rw [hp_eq] at hp ⊢
      exact ⟨hp, surviveAlong_nil _ _⟩
  | succ n ih =>
      intro q hq
      have hchild := P.successor n hq
      obtain ⟨p, hp, i, hi, rfl⟩ :=
        Population.mem_offspringAddressSet.mp hchild
      have hparent := ih hp
      exact ⟨hparent.1,
        (surviveAlong_root_append_singleton_iff (stepField p.1) p.2 i).2
          ⟨hparent.2, hi⟩⟩

theorem initial_mem_of_mem (P : Population stepField)
    {n : ℕ} {p : RootIndexed.TreeNode Root α} (hp : p ∈ P n) :
    (p.1, []) ∈ P 0 :=
  (P.initial_mem_and_surviveAlong hp).1

theorem surviveAlong_of_mem (P : Population stepField)
    {n : ℕ} {p : RootIndexed.TreeNode Root α} (hp : p ∈ P n) :
    surviveAlong (stepField p.1) [] p.2 :=
  (P.initial_mem_and_surviveAlong hp).2

theorem parent_mem_of_mem_succ (P : Population stepField)
    {n : ℕ} {q : RootIndexed.TreeNode Root α} (hq : q ∈ P (n + 1)) :
    Combinatorics.UlamHarris.RootIndexed.parent q ∈ P n := by
  have hchild := P.successor n hq
  obtain ⟨p, hp, i, hi, rfl⟩ :=
    Population.mem_offspringAddressSet.mp hchild
  simpa [RootIndexed.childAddress] using hp

theorem prefix_mem_of_mem (P : Population stepField) :
    ∀ {n : ℕ} {p : RootIndexed.TreeNode Root α},
      p ∈ P n → ∀ k ≤ n, (p.1, p.2.take k) ∈ P k := by
  intro n
  induction n with
  | zero =>
      intro p hp k hk
      have hk0 : k = 0 := by omega
      subst k
      simpa using P.initial_mem_of_mem hp
  | succ n ih =>
      intro p hp k hk
      by_cases htop : k = n + 1
      · subst k
        have hlength : p.2.length = n + 1 := P.depth (n + 1) p hp
        rw [(List.take_eq_self_iff p.2).mpr hlength.le]
        exact hp
      · have hk' : k ≤ n := by omega
        have hparent := P.parent_mem_of_mem_succ hp
        have hprefix := ih hparent k hk'
        have hlength : p.2.length = n + 1 := P.depth (n + 1) p hp
        have hne : p.2 ≠ [] := by
          intro hempty
          simp [hempty] at hlength
        have hdropLength : p.2.dropLast.length = n := by
          rw [List.length_dropLast, hlength]
          omega
        have htake : p.2.take k = p.2.dropLast.take k := by
          calc
            p.2.take k =
                (p.2.dropLast ++ [p.2.getLast hne]).take k := by
              rw [List.dropLast_append_getLast hne]
            _ = p.2.dropLast.take k :=
              List.take_append_of_le_length (by simpa [hdropLength] using hk')
        simpa [Combinatorics.UlamHarris.RootIndexed.parent, htake] using hprefix

end Combinatorics.Branching.Population
