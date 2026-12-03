/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.Selection.Basic
public import Mathlib.Data.Set.Card

namespace BranchProc

/-!
# Selection mechanisms of capacity `N`

## Public declarations

The principal declarations are:

- `BranchProc.Combinatorics.Selection.NSelection`: a map from candidate sets
  to finite selected sets, with subset, finite-cardinality, and infinite-
  cardinality fields. For finite $s$, the selected cardinality is
  $\min(N,|s|)$; for infinite $s$, it is $N$.
- `BranchProc.Combinatorics.Selection.FiniteNSelection`: the finite-input
  capacity-selection structure, with
  $|M.select(s)|=\min(N,|s|)$.
- `BranchProc.Combinatorics.Selection.NSelection.toMechanism` forgets the
  capacity-cardinality fields, and
  `BranchProc.Combinatorics.Selection.NSelection.toFiniteNSelection` restricts
  an arbitrary-set selection to finite candidate sets.
- `BranchProc.Combinatorics.Selection.NSelection.select_card_le_set` and
  `BranchProc.Combinatorics.Selection.NSelection.select_card_le` give the
  capacity bounds $|M.select(s)|\le N$ for arbitrary-set and finite-input
  selections. `BranchProc.Combinatorics.Selection.NSelection.select_mem_set`
  and `BranchProc.Combinatorics.Selection.NSelection.select_mem` state that
  selected elements belong to the candidate set.
- `BranchProc.Combinatorics.Selection.NSelection.exists_capacity_selection`
  constructs a finite subset $S\subseteq s$ of every candidate set, with
  $|S|=\min(N,|s|)$ when $s$ is finite and $|S|=N$ when $s$ is infinite; and
  `BranchProc.Combinatorics.Selection.NSelection.arbitrary` chooses such a
  selection without imposing an order on the candidates.
- `BranchProc.Combinatorics.Selection.NSelection.rank` counts the candidates
  in a finite set that precede a point, with
  $\operatorname{rank}(s,q)=|\{p\in s:p<q\}|$;
  `BranchProc.Combinatorics.Selection.NSelection.rank_def` gives this
  filter-card formula. `BranchProc.Combinatorics.Selection.NSelection.selectFirstN` and
  `BranchProc.Combinatorics.Selection.NSelection.selectLastN` retain the first
  and last $N$ candidates, respectively.
  `BranchProc.Combinatorics.Selection.NSelection.selectFirstN_def`,
  `BranchProc.Combinatorics.Selection.NSelection.mem_selectFirstN_iff`, and
  `BranchProc.Combinatorics.Selection.NSelection.selectFirstN_subset`, and
  `BranchProc.Combinatorics.Selection.NSelection.selectLastN_def`,
  `BranchProc.Combinatorics.Selection.NSelection.mem_selectLastN_iff`, and
  `BranchProc.Combinatorics.Selection.NSelection.selectLastN_subset` give their
  defining filters, subset properties, and membership criteria
  $q\in\operatorname{selectFirstN}(N,s)\iff q\in s\land
  \operatorname{rank}(s,q)<N$ and
  $q\in\operatorname{selectLastN}(N,s)\iff q\in s\land
  |\{p\in s:q<p\}|<N$.
- `BranchProc.Combinatorics.Selection.NSelection.ext` identifies finite-input
  selections that agree on every finite candidate set, that is,
  $(\forall s,\;M.select(s)=M'.select(s))\Rightarrow M=M'$.
  `BranchProc.Combinatorics.Selection.NSelection.select_card` gives
  $|M.select(s)|=\min(N,|s|)$;
  `BranchProc.Combinatorics.Selection.NSelection.select_card_eq_of_card_le`
  and
  `BranchProc.Combinatorics.Selection.NSelection.select_card_eq_of_le_card`
  give $|M.select(s)|=|s|$ when $|s|\le N$ and
  $|M.select(s)|=N$ when $N\le|s|$.
  `BranchProc.Combinatorics.Selection.NSelection.select_eq_self_of_card_le`
  says the selector retains every candidate when $|s|\le N$.
- `BranchProc.Combinatorics.Selection.NSelection.mapOrderDual` reverses the
  candidate order while preserving capacity;
  `BranchProc.Combinatorics.Selection.NSelection.mapOrderDual_select` states
  that the transported selector chooses
  `(M.select (s.image OrderDual.ofDual)).image OrderDual.toDual`; and
  `BranchProc.Combinatorics.Selection.NSelection.toFiniteMechanism_mapOrderDual`
  identifies the corresponding finite-mechanism transport.

The order-based selectors here act on finite sets. The order specification
for arbitrary candidate sets is defined separately by `IsFirstNBy`.

This module is the deterministic set-combinatorial layer: its selectors take
arbitrary candidate sets and return capacity-bounded finite subsets. It has no
measurable-space or branching-walk parameters. Measurability results belong in
`MeasureTheory/Selection`; selectors whose candidates are child slots of a
branching step belong in `Combinatorics/BranchingWalk/Step/Selection`.
The separate `BranchProc.Combinatorics.Branching.RootIndexed.NSelection` acts on whole
branching walks and requires its output to have at most `N` surviving children
at every node; it is defined with the branching-walk transforms, not here.
-/

open _root_.Classical

@[expose] public section

namespace Combinatorics

namespace Selection

variable {ι : Type*} {N : ℕ}

/-- A capacity-`N` selection on an arbitrary candidate set. Its input may be
finite, countably infinite, or uncountable. The selected set is finite: below
capacity every candidate is retained, and otherwise exactly `N` candidates
are retained. -/
structure NSelection (ι : Type*) (N : ℕ) where
  select : Set ι → Finset ι
  subset : ∀ s q, q ∈ select s → q ∈ s
  card_finite : ∀ s, ∀ h : s.Finite,
    (select s).card = min N h.toFinset.card
  card_infinite : ∀ s, s.Infinite → (select s).card = N

namespace NSelection

instance (ι : Type*) (N : ℕ) :
    CoeFun (NSelection ι N) (fun _ => Set ι → Finset ι) :=
  ⟨NSelection.select⟩

/-- Forget the capacity law. -/
def toMechanism (M : NSelection ι N) : Mechanism ι where
  select s := ↑(M.select s)
  subset s := M.subset s

theorem select_card_le_set (M : NSelection ι N) (s : Set ι) :
    (M.select s).card ≤ N := by
  rcases s.finite_or_infinite with h | h
  · rw [M.card_finite s h]
    exact min_le_left _ _
  · rw [M.card_infinite s h]

@[simp] theorem select_mem_set (M : NSelection ι N) {s : Set ι} {q : ι}
    (hq : q ∈ M.select s) : q ∈ s :=
  M.subset s q hq

/-- Every candidate set admits an abstract capacity-`N` selection. This uses
finite choice only and therefore applies equally to uncountable candidate
sets. The construction does not impose an order on the selected elements. -/
theorem exists_capacity_selection (N : ℕ) (s : Set ι) :
    ∃ selected : Finset ι,
      (∀ q ∈ selected, q ∈ s) ∧
      (∀ h : s.Finite, selected.card = min N h.toFinset.card) ∧
      (s.Infinite → selected.card = N) := by
  classical
  rcases s.finite_or_infinite with hfinite | hinfinite
  · by_cases hN : N ≤ hfinite.toFinset.card
    · obtain ⟨selected, hsubset, hcard⟩ :=
        Finset.exists_subset_card_eq hN
      refine ⟨selected, ?_, ?_, ?_⟩
      · intro q hq
        exact hfinite.mem_toFinset.mp (hsubset hq)
      · intro hfinite'
        have hfinsets : hfinite'.toFinset = hfinite.toFinset := by
          apply Finset.coe_injective
          exact hfinite'.coe_toFinset.trans hfinite.coe_toFinset.symm
        rw [hcard, min_eq_left]
        simpa [hfinsets] using hN
      · exact fun hs => (hs hfinite).elim
    · refine ⟨hfinite.toFinset, ?_, ?_, ?_⟩
      · intro q hq
        exact hfinite.mem_toFinset.mp hq
      · intro hfinite'
        have hfinsets : hfinite'.toFinset = hfinite.toFinset := by
          apply Finset.coe_injective
          exact hfinite'.coe_toFinset.trans hfinite.coe_toFinset.symm
        rw [min_eq_right (Nat.le_of_not_ge hN), hfinsets]
      · exact fun hs => (hs hfinite).elim
  · obtain ⟨selected, hsubset, hcard⟩ :=
      hinfinite.exists_subset_card_eq N
    exact ⟨selected, hsubset, (fun h => (hinfinite h).elim),
      fun _ => hcard⟩

/-- A canonical abstract capacity selection obtained by choice.  Concrete
ordered selections should refine this using `IsFirstNBy`. -/
noncomputable def arbitrary (ι : Type*) (N : ℕ) : NSelection ι N where
  select s := (exists_capacity_selection N s).choose
  subset s := (exists_capacity_selection N s).choose_spec.1
  card_finite s := (exists_capacity_selection N s).choose_spec.2.1
  card_infinite s := (exists_capacity_selection N s).choose_spec.2.2

end NSelection

/-- A selection mechanism of capacity `N`: it retains the whole candidate set
below capacity and exactly `N` candidates at or above capacity. -/
structure FiniteNSelection (ι : Type*) (N : ℕ) extends FiniteMechanism ι where
  /-- Exact cardinality of the selected population. -/
  card_eq : ∀ s, (select s).card = min N s.card

namespace NSelection

/-- Restrict a general capacity selection to finite inputs. -/
noncomputable def toFiniteNSelection (M : NSelection ι N) :
    FiniteNSelection ι N where
  toFiniteMechanism := FiniteMechanism.ofMechanism M.toMechanism
  card_eq s := by
    have hselect :
        (FiniteMechanism.ofMechanism M.toMechanism).select s =
          M.select (↑s : Set ι) := by
      apply Finset.coe_injective
      exact FiniteMechanism.coe_select_ofMechanism M.toMechanism s
    rw [hselect, M.card_finite (↑s : Set ι) s.finite_toSet]
    rw [show s.finite_toSet.toFinset = s from
      Finset.coe_injective s.finite_toSet.coe_toFinset]

/-- The rank of `q` among the candidates `s`: the number of candidates that
strictly precede it. -/
noncomputable def rank [LinearOrder ι] (s : Finset ι) (q : ι) : ℕ :=
  (s.filter fun p => p < q).card

theorem rank_def [LinearOrder ι] (s : Finset ι) (q : ι) :
    rank s q = (s.filter fun p => p < q).card :=
  rfl

/-- Keep the `N` smallest candidates. -/
noncomputable def selectFirstN [LinearOrder ι] (N : ℕ) (s : Finset ι) : Finset ι :=
  s.filter fun q => rank s q < N

theorem selectFirstN_def [LinearOrder ι] (N : ℕ) (s : Finset ι) :
    selectFirstN N s = s.filter fun q => rank s q < N :=
  rfl

@[simp] theorem mem_selectFirstN_iff [LinearOrder ι]
    {N : ℕ} {s : Finset ι} {q : ι} :
    q ∈ selectFirstN N s ↔ q ∈ s ∧ rank s q < N :=
  Finset.mem_filter

theorem selectFirstN_subset [LinearOrder ι] (N : ℕ) (s : Finset ι) :
    selectFirstN N s ⊆ s := by
  intro q hq
  exact (Finset.mem_filter.mp hq).1

/-- Keep the `N` greatest candidates. -/
noncomputable def selectLastN [LinearOrder ι] (N : ℕ) (s : Finset ι) : Finset ι :=
  s.filter fun q => (s.filter fun p => q < p).card < N

theorem selectLastN_def [LinearOrder ι] (N : ℕ) (s : Finset ι) :
    selectLastN N s = s.filter fun q => (s.filter fun p => q < p).card < N :=
  rfl

@[simp] theorem mem_selectLastN_iff [LinearOrder ι]
    {N : ℕ} {s : Finset ι} {q : ι} :
    q ∈ selectLastN N s ↔ q ∈ s ∧ (s.filter fun p => q < p).card < N :=
  Finset.mem_filter

theorem selectLastN_subset [LinearOrder ι] (N : ℕ) (s : Finset ι) :
    selectLastN N s ⊆ s := by
  intro q hq
  exact (Finset.mem_filter.mp hq).1

instance (ι : Type*) (N : ℕ) :
    CoeFun (FiniteNSelection ι N) (fun _ => Finset ι → Finset ι) :=
  ⟨fun M => M.select⟩

variable {M M' : FiniteNSelection ι N}

@[ext] theorem ext (h : ∀ s, M.select s = M'.select s) : M = M' := by
  have hsel : M.select = M'.select := funext h
  obtain ⟨sm, card⟩ := M
  obtain ⟨sm', card'⟩ := M'
  obtain ⟨sel, sub⟩ := sm
  obtain ⟨sel', sub'⟩ := sm'
  simp only at hsel
  cases hsel
  rw [Subsingleton.elim sub sub', Subsingleton.elim card card']

/-- The exact-cardinality law implies the capacity bound. -/
theorem select_card_le (M : FiniteNSelection ι N) (s : Finset ι) :
    (M.select s).card ≤ N :=
  (M.card_eq s).le.trans (min_le_left _ _)

@[simp] theorem select_card (M : FiniteNSelection ι N) (s : Finset ι) :
    (M.select s).card = min N s.card :=
  M.card_eq s

theorem select_card_eq_of_card_le (M : FiniteNSelection ι N) (s : Finset ι)
    (h : s.card ≤ N) : (M.select s).card = s.card := by
  rw [M.card_eq, min_eq_right h]

theorem select_card_eq_of_le_card (M : FiniteNSelection ι N) (s : Finset ι)
    (h : N ≤ s.card) : (M.select s).card = N := by
  rw [M.card_eq, min_eq_left h]

/-- Below capacity an `NSelection` keeps every candidate, not merely the same
number of candidates. -/
theorem select_eq_self_of_card_le (M : FiniteNSelection ι N) (s : Finset ι)
    (h : s.card ≤ N) : M.select s = s := by
  exact Finset.eq_of_subset_of_card_le (M.subset s)
    (by rw [select_card_eq_of_card_le M s h])

@[simp] theorem select_mem (M : FiniteNSelection ι N) {s : Finset ι} {q : ι}
    (h : q ∈ M.select s) : q ∈ s :=
  M.subset s h

/-- The capacity of a selection is preserved by reversing the order on
candidates. -/
noncomputable def mapOrderDual [DecidableEq ι] (M : FiniteNSelection ι N) :
    FiniteNSelection (OrderDual ι) N where
  toFiniteMechanism := M.toFiniteMechanism.mapOrderDual
  card_eq s := by
    rw [FiniteMechanism.mapOrderDual_select,
      Finset.card_image_of_injective _ OrderDual.toDual.injective,
      M.card_eq,
      Finset.card_image_of_injective _ OrderDual.ofDual.injective]

@[simp] theorem mapOrderDual_select [DecidableEq ι] (M : FiniteNSelection ι N)
    (s : Finset (OrderDual ι)) :
    (NSelection.mapOrderDual M).select s =
      (M.select (s.image OrderDual.ofDual)).image OrderDual.toDual :=
  rfl

/-- The underlying abstract mechanism of the transported selection is the
transport of the underlying abstract mechanism. -/
@[simp] theorem toFiniteMechanism_mapOrderDual [DecidableEq ι] (M : FiniteNSelection ι N) :
    (NSelection.mapOrderDual M).toFiniteMechanism =
      M.toFiniteMechanism.mapOrderDual :=
  rfl

end NSelection end Selection

end Combinatorics

end
