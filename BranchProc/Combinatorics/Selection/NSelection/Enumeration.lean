/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Infinite.Totalized
public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Finite.AtRank
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace BranchProc

/-!
# Complete ranked enumeration from finite first-N prefixes

## Public declarations

- `IsFirstNBy.rankBy_eq_ncard`: rank in a finite first-N prefix equals the
  number of strict predecessors in the complete candidate set.
- `enumerateBy`: optional rank-n label of the totalized first-(n+1) prefix.
- `enumerateBy_eq_some_iff`: precisely a candidate with n strict predecessors
  on the lower-finite domain; `enumerateBy_eq_none_of_not_lowerFinite` gives
  the empty fallback elsewhere.
- `mem_prefix_iff_enumerateBy`: label p lies in the first-N prefix exactly
  when it is returned at some rank below N.
- `enumerateBy_covers` and `enumerateBy_index_unique`: every candidate appears
  at exactly one rank, with its original label retained.
- `enumerateBy_key_lt`: increasing present ranks strictly increase the
  value/label key, including ties in observed values.
- `enumerateBy_eq_none_iff_of_finite`: finite candidates give exactly their
  cardinality present ranks; `enumerateBy_ne_none_of_infinite` gives every rank
  on an infinite lower-finite set; `enumerateBy_ne_none_of_le` rules out gaps.
- `enumerateBy_tsum`: for any topological additive commutative monoid,
  $\sum_n \operatorname{enum}(n).\operatorname{elim}(0,f)
  =\sum_{p\in A} f(p)$, counting original labels without a summability premise.
-/

@[expose] public section

namespace Combinatorics.Selection.NSelection

variable {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]

/-- Rank in a first-N prefix counts all strict predecessors in the original set. -/
theorem IsFirstNBy.rankBy_eq_ncard
    {N : ℕ} {value : ι → Value} {A : Set ι} {s : Finset ι}
    (h : IsFirstNBy N value A s) {p : ι} (hp : p ∈ s) :
    rankBy value s p = {q | q ∈ A ∧ valueKey value q < valueKey value p}.ncard := by
  classical
  rw [rankBy_eq_card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun hq => ⟨h.subset hq.1, hq.2⟩,
    fun hq => ⟨h.lower p hp q hq.1 hq.2, hq.2⟩⟩

/-- Read each label at its rank in a finite totalized prefix, with no choice
of an infinite enumeration and with an empty output off the valid domain. -/
noncomputable def enumerateBy (value : ι → Value) (A : Set ι) (n : ℕ) : Option ι :=
  particleAtRankBy value
    (selectFirstNFromSetTotalized (n + 1) id (fun _ => A) value) n

/-- Exact complete-set rank specification; equal observed values are separated
by their original label coordinate in `valueKey`. -/
theorem enumerateBy_eq_some_iff (value : ι → Value) (A : Set ι) (n : ℕ) (p : ι) :
    enumerateBy value A n = some p ↔
      IsLowerFiniteBy value A ∧ p ∈ A ∧
        {q | q ∈ A ∧ valueKey value q < valueKey value p}.ncard = n := by
  classical
  by_cases hgood : IsLowerFiniteBy value A
  · have hs := selectFirstNFromSetTotalized_spec (n + 1) id (fun _ => A) value hgood
    rw [enumerateBy, particleAtRankBy_eq_some_iff]
    constructor
    · rintro ⟨hp, hr⟩
      exact ⟨hgood, hs.subset hp, (hs.rankBy_eq_ncard hp).symm.trans hr⟩
    · rintro ⟨_, hp, hr⟩
      have hf : {q | q ∈ A ∧ valueKey value q < valueKey value p}.Finite :=
        (hgood p hp).subset fun q hq => ⟨hq.1, hq.2.le⟩
      have hmem := (hs.mem_iff_ncard_lt p).2 ⟨hp, hf, by simpa only [id_eq, hr] using Nat.lt_succ_self n⟩
      exact ⟨hmem, (hs.rankBy_eq_ncard hmem).trans hr⟩
  · simp [enumerateBy, selectFirstNFromSetTotalized_empty_of_not_lowerFinite
      (n + 1) id (fun _ => A) value hgood, hgood]

/-- Outside the lower-finite domain the whole enumeration is empty. -/
theorem enumerateBy_eq_none_of_not_lowerFinite
    (value : ι → Value) (A : Set ι) (hbad : ¬ IsLowerFiniteBy value A) (n : ℕ) :
    enumerateBy value A n = none := by
  classical
  simp [enumerateBy, selectFirstNFromSetTotalized_empty_of_not_lowerFinite
    (n + 1) id (fun _ => A) value hbad]

/-- The finite prefixes of the complete enumeration are exactly the original
first-N selections, including finite candidate populations and N=0. -/
theorem mem_prefix_iff_enumerateBy (value : ι → Value) (A : Set ι)
    (hgood : IsLowerFiniteBy value A) (N : ℕ) (p : ι) :
    p ∈ selectFirstNFromSetTotalized N id (fun _ => A) value ↔
      ∃ n < N, enumerateBy value A n = some p := by
  have hs := selectFirstNFromSetTotalized_spec N id (fun _ => A) value hgood
  rw [hs.mem_iff_ncard_lt p]
  constructor
  · rintro ⟨hp, _, hr⟩
    exact ⟨_, hr, (enumerateBy_eq_some_iff _ _ _ _).2 ⟨hgood, hp, rfl⟩⟩
  · rintro ⟨n, hn, he⟩
    obtain ⟨_, hp, hr⟩ := (enumerateBy_eq_some_iff _ _ _ _).1 he
    refine ⟨hp, (hgood p hp).subset (fun q hq => ⟨hq.1, hq.2.le⟩), ?_⟩
    simpa only [id_eq, hr] using hn

/-- Every candidate appears at exactly one natural rank on the valid domain. -/
theorem enumerateBy_covers (value : ι → Value) {A : Set ι}
    (hgood : IsLowerFiniteBy value A) {p : ι} (hp : p ∈ A) :
    ∃! n, enumerateBy value A n = some p := by
  refine ⟨{q | q ∈ A ∧ valueKey value q < valueKey value p}.ncard,
    (enumerateBy_eq_some_iff _ _ _ _).2 ⟨hgood, hp, rfl⟩, ?_⟩
  intro n hn
  exact ((enumerateBy_eq_some_iff _ _ _ _).1 hn).2.2.symm

/-- An existing label cannot be returned at two different ranks. -/
theorem enumerateBy_index_unique (value : ι → Value) (A : Set ι)
    {i j : ℕ} {p : ι} (hi : enumerateBy value A i = some p)
    (hj : enumerateBy value A j = some p) : i = j := by
  exact ((enumerateBy_eq_some_iff _ _ _ _).1 hi).2.2.symm.trans
    ((enumerateBy_eq_some_iff _ _ _ _).1 hj).2.2

private theorem predecessor_ncard_lt (value : ι → Value) {A : Set ι}
    (hgood : IsLowerFiniteBy value A) {p q : ι} (hp : p ∈ A) (hq : q ∈ A)
    (hpq : valueKey value p < valueKey value q) :
    {r | r ∈ A ∧ valueKey value r < valueKey value p}.ncard <
      {r | r ∈ A ∧ valueKey value r < valueKey value q}.ncard := by
  apply Set.ncard_lt_ncard
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨fun r hr => ⟨hr.1, hr.2.trans hpq⟩, ?_⟩
    intro heq
    have hmem : p ∈ {r | r ∈ A ∧ valueKey value r < valueKey value q} := ⟨hp, hpq⟩
    rw [← heq] at hmem
    exact lt_irrefl _ hmem.2
  · exact (hgood q hq).subset fun r hr => ⟨hr.1, hr.2.le⟩

/-- Increasing present ranks strictly increase the full key, preserving ties by label. -/
theorem enumerateBy_key_lt (value : ι → Value) (A : Set ι)
    {i j : ℕ} {p q : ι} (hij : i < j)
    (hi : enumerateBy value A i = some p) (hj : enumerateBy value A j = some q) :
    valueKey value p < valueKey value q := by
  obtain ⟨hg, hp, hrp⟩ := (enumerateBy_eq_some_iff _ _ _ _).1 hi
  obtain ⟨_, hq, hrq⟩ := (enumerateBy_eq_some_iff _ _ _ _).1 hj
  rcases lt_trichotomy (valueKey value p) (valueKey value q) with h | h | h
  · exact h
  · have hpq := valueKey_injective value h
    subst q
    omega
  · have hh := predecessor_ncard_lt value hg hq hp h
    omega

/-- For a finite candidate set, exactly its first cardinality ranks are present. -/
theorem enumerateBy_eq_none_iff_of_finite (value : ι → Value) {A : Set ι}
    (hA : A.Finite) (n : ℕ) :
    enumerateBy value A n = none ↔ A.ncard ≤ n := by
  classical
  have hg : IsLowerFiniteBy value A := fun p _ => hA.subset fun q hq => hq.1
  have hs := selectFirstNFromSetTotalized_spec (n + 1) id (fun _ => A) value hg
  rw [enumerateBy, particleAtRankBy_eq_none_iff, hs.card_finite hA]
  rw [← Set.ncard_eq_toFinset_card A hA]
  omega

/-- Every rank is present when the valid candidate set is infinite. -/
theorem enumerateBy_ne_none_of_infinite (value : ι → Value) {A : Set ι}
    (hgood : IsLowerFiniteBy value A) (hA : A.Infinite) (n : ℕ) :
    enumerateBy value A n ≠ none := by
  have hs := selectFirstNFromSetTotalized_spec (n + 1) id (fun _ => A) value hgood
  intro h
  have hc := particleAtRankBy_eq_none_iff.mp h
  rw [hs.card_infinite hA] at hc
  omega

/-- Present ranks have no gaps, including for infinite candidate sets. -/
theorem enumerateBy_ne_none_of_le (value : ι → Value) (A : Set ι)
    {i j : ℕ} (hij : i ≤ j) (hj : enumerateBy value A j ≠ none) :
    enumerateBy value A i ≠ none := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hj
  have hg := ((enumerateBy_eq_some_iff _ _ _ _).1 hp).1
  rcases A.finite_or_infinite with hA | hA
  · intro hi
    exact hj ((enumerateBy_eq_none_iff_of_finite value hA j).2
      (((enumerateBy_eq_none_iff_of_finite value hA i).1 hi).trans hij))
  · exact enumerateBy_ne_none_of_infinite value hg hA i

/-- Complete ranked enumeration preserves every sum, counting labels rather
than distinct observed values. No summability hypothesis is needed for a reindexing. -/
theorem enumerateBy_tsum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (value : ι → Value) {A : Set ι} (hgood : IsLowerFiniteBy value A) (f : ι → M) :
    (∑' n, (enumerateBy value A n).elim 0 f) = ∑' p : A, f p.1 := by
  classical
  let r : ι → ℕ := fun p =>
    {q | q ∈ A ∧ valueKey value q < valueKey value p}.ncard
  have he (p : ι) (hp : p ∈ A) : enumerateBy value A (r p) = some p :=
    (enumerateBy_eq_some_iff _ _ _ _).2 ⟨hgood, hp, rfl⟩
  apply tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support (fun p : A => f p.1) => r p.1.1)
  · intro p q hpq
    have h := (he p.1.1 p.1.2).symm.trans ((congrArg (enumerateBy value A) hpq).trans
      (he q.1.1 q.1.2))
    exact Subtype.ext (Subtype.ext (Option.some.inj h))
  · intro n hn
    cases h : enumerateBy value A n with
    | none => simp [h] at hn
    | some p =>
      have hp := (enumerateBy_eq_some_iff _ _ _ _).1 h
      have hne : f p ≠ 0 := by simpa [h] using hn
      exact ⟨⟨⟨p, hp.2.1⟩, hne⟩, hp.2.2⟩
  · intro p
    simp [he p.1.1 p.1.2]

end Combinatorics.Selection.NSelection

end
