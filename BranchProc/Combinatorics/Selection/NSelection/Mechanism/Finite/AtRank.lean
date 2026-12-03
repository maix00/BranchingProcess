/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Finite.ByValue

namespace BranchProc

/-!
# Recovering a finite candidate from its rank

Assume a linear order on candidate labels, and also on observed values for
the dynamic-value declarations below.

## Public declarations

- `BranchProc.Combinatorics.Selection.NSelection.existsUnique_rank_eq`: for
  $k<|s|$, there is a unique $p\in s$ with $\operatorname{rank}(s,p)=k$.
- `BranchProc.Combinatorics.Selection.NSelection.particleAtRank` returns the
  candidate of rank $k$ as an `Option`; its specification is given by
  `BranchProc.Combinatorics.Selection.NSelection.particleAtRank_eq_some_iff`,
  $\operatorname{particleAtRank}(s,k)=\operatorname{some}(p)\iff
  p\in s\land\operatorname{rank}(s,p)=k$, and
  `BranchProc.Combinatorics.Selection.NSelection.particleAtRank_eq_none_iff`,
  $\operatorname{particleAtRank}(s,k)=\operatorname{none}\iff |s|\le k$.
- `BranchProc.Combinatorics.Selection.NSelection.rankBy` ranks candidates by
  the observed-value key `(value, label)`.
  `BranchProc.Combinatorics.Selection.NSelection.rankBy_eq_card_filter` states
  $\operatorname{rankBy}(v,s,p)=
  |\{q\in s:K_v(q)<K_v(p)\}|$;
  `BranchProc.Combinatorics.Selection.NSelection.rankBy_lt_card_of_mem`
  bounds this rank by $|s|$ for $p\in s$;
  `BranchProc.Combinatorics.Selection.NSelection.rankBy_injOn` states that
  this rank is injective on $s$.
- `BranchProc.Combinatorics.Selection.NSelection.particleAtRankBy` returns the
  label at dynamic rank $k$. Its specifications are
  `BranchProc.Combinatorics.Selection.NSelection.particleAtRankBy_eq_some_iff`,
  $\operatorname{particleAtRankBy}(v,s,k)=\operatorname{some}(p)\iff
  p\in s\land\operatorname{rankBy}(v,s,p)=k$, and
  `BranchProc.Combinatorics.Selection.NSelection.particleAtRankBy_eq_none_iff`,
  which states that it is `none` exactly when $|s|\le k$.

- `BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_getD_zero` identifies
  rank zero with the finite minimum and the stated empty-population fallback.
- `BranchProc.Combinatorics.Selection.NSelection.rankByEmbedding` embeds a finite population
  into capacity indices. `mem_range_rankByEmbedding_iff` characterizes the
  active range, and `valueAtRankBy?_rankByEmbedding` identifies its values.
- `BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?` observes a rank as
  an optional value; `valueAtRankBy?_eq_none_iff` records absent ranks, and
  `valueAtRankBy?_eq_of_thresholdCounts` identifies entire ranked observations
  from equal sizes and threshold counts.
- `BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy` is the observed
  value at a selected rank, totalized by an explicit default value.
  `valueAtRankBy_eq_of_thresholdCounts` proves that two finite selections of
  equal size have the same observed value at each rank when all their lower-tail
  counts agree.

Here $K_v(p)$ denotes `valueKey v p`, so labels provide a deterministic
tie-break when two observed values agree.
-/

@[expose] public section

namespace Combinatorics.Selection.NSelection

variable {ι Value : Type*}

/-- Every valid rank is attained by exactly one member of the finite set. -/
theorem existsUnique_rank_eq [LinearOrder ι]
    (s : Finset ι) {k : ℕ} (hk : k < s.card) :
    ∃! p, p ∈ s ∧ rank s p = k := by
  have hkRange : k ∈ Finset.range s.card := Finset.mem_range.mpr hk
  rw [← image_rank_eq_range s] at hkRange
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hkRange
  refine ⟨p, ⟨hp, hpk⟩, ?_⟩
  intro q hq
  exact rank_injOn s hq.1 hp (hq.2.trans hpk.symm)

/-- The unique member of `s` having rank `k`, or `none` when `k` is outside
the rank range. -/
noncomputable def particleAtRank [LinearOrder ι]
    (s : Finset ι) (k : ℕ) : Option ι :=
  if hk : k < s.card then some (existsUnique_rank_eq s hk).choose else none

@[simp] theorem particleAtRank_eq_some_iff [LinearOrder ι]
    {s : Finset ι} {k : ℕ} {p : ι} :
    particleAtRank s k = some p ↔ p ∈ s ∧ rank s p = k := by
  classical
  by_cases hk : k < s.card
  · have hspec := (existsUnique_rank_eq s hk).choose_spec
    simp only [particleAtRank, dite_eq_left hk, Option.some.injEq]
    constructor
    · intro h
      simpa [← h] using hspec.1
    · intro hp
      exact (hspec.2 p hp).symm
  · simp only [particleAtRank, dite_eq_right hk]
    constructor
    · intro h
      cases h
    · intro hp
      exact (hk (hp.2 ▸ rank_lt_card_of_mem hp.1)).elim

@[simp] theorem particleAtRank_eq_none_iff [LinearOrder ι]
    {s : Finset ι} {k : ℕ} :
    particleAtRank s k = none ↔ s.card ≤ k := by
  classical
  by_cases hk : k < s.card
  · simp [particleAtRank, hk, Nat.not_le.mpr hk]
  · simp [particleAtRank, hk, Nat.le_of_not_gt hk]

/-- Rank after sorting candidates by observed value and using their labels
only to break ties. -/
noncomputable def rankBy [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (s : Finset ι) (p : ι) : ℕ :=
  rank (s.image (valueKey value)) (valueKey value p)

theorem rankBy_eq_card_filter [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (s : Finset ι) (p : ι) :
    rankBy value s p =
      (s.filter fun q => valueKey value q < valueKey value p).card := by
  unfold rankBy rank
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ (valueKey_injective value)

theorem rankBy_lt_card_of_mem [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) {s : Finset ι} {p : ι} (hp : p ∈ s) :
    rankBy value s p < s.card := by
  unfold rankBy
  rw [← Finset.card_image_of_injective s (valueKey_injective value)]
  exact rank_lt_card_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

theorem rankBy_injOn [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (s : Finset ι) :
    Set.InjOn (rankBy value s) ↑s := by
  intro p hp q hq heq
  apply valueKey_injective value
  apply rank_injOn (s.image (valueKey value))
  · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  · exact heq

/-- The candidate of dynamic rank `k`, retaining the original label. -/
noncomputable def particleAtRankBy [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (s : Finset ι) (k : ℕ) : Option ι :=
  (particleAtRank (s.image (valueKey value)) k).map
    (fun key => (ofLex key).2)

@[simp] theorem particleAtRankBy_eq_some_iff
    [LinearOrder ι] [LinearOrder Value]
    {value : ι → Value} {s : Finset ι} {k : ℕ} {p : ι} :
    particleAtRankBy value s k = some p ↔
      p ∈ s ∧ rankBy value s p = k := by
  classical
  constructor
  · intro h
    obtain ⟨key, hkey, hlabel⟩ := Option.map_eq_some_iff.mp h
    have hkeySpec := particleAtRank_eq_some_iff.mp hkey
    obtain ⟨q, hq, hqkey⟩ := Finset.mem_image.mp hkeySpec.1
    subst key
    have hqp : q = p := by simpa using hlabel
    subst q
    exact ⟨hq, hkeySpec.2⟩
  · rintro ⟨hp, hrank⟩
    apply Option.map_eq_some_iff.mpr
    refine ⟨valueKey value p, ?_, rfl⟩
    exact particleAtRank_eq_some_iff.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hrank⟩

@[simp] theorem particleAtRankBy_eq_none_iff
    [LinearOrder ι] [LinearOrder Value]
    {value : ι → Value} {s : Finset ι} {k : ℕ} :
    particleAtRankBy value s k = none ↔ s.card ≤ k := by
  classical
  rw [particleAtRankBy, Option.map_eq_none_iff,
    particleAtRank_eq_none_iff,
    Finset.card_image_of_injective _ (valueKey_injective value)]

/-- The optional observed value at a finite population rank. Absence records
that the rank exceeds the population size, rather than a fictitious particle. -/
noncomputable def valueAtRankBy?
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (selected : Finset ι) (k : ℕ) : Option Value :=
  (particleAtRankBy value selected k).map value

@[simp] theorem valueAtRankBy?_eq_none_iff
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (selected : Finset ι) (k : ℕ) :
    valueAtRankBy? value selected k = none ↔ selected.card ≤ k := by
  unfold valueAtRankBy?
  rw [Option.map_eq_none_iff, particleAtRankBy_eq_none_iff]

/-- The value at a prescribed rank in a finite selected set. The fallback is
irrelevant when the set has at least `k + 1` elements. -/
noncomputable def valueAtRankBy
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (selected : Finset ι) (fallback : Value) (k : ℕ) : Value :=
  ((Combinatorics.Selection.NSelection.particleAtRankBy
    value selected k).map value).getD fallback

private lemma valueAtRankBy_threshold_bounds
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    (value : ι → Value) (selected : Finset ι) (fallback : Value)
    {N k : ℕ} (hcard : selected.card = N) (hk : k < N) :
    (selected.filter fun q => value q < valueAtRankBy value selected fallback k).card ≤ k ∧
      k + 1 ≤ (selected.filter fun q =>
        value q ≤ valueAtRankBy value selected fallback k).card := by
  let opt := Combinatorics.Selection.NSelection.particleAtRankBy
    value selected k
  have hnotNone : opt ≠ none := by
    intro hnone
    have hle :=
      Combinatorics.Selection.NSelection.particleAtRankBy_eq_none_iff.mp hnone
    omega
  obtain ⟨p, hpOpt⟩ := Option.ne_none_iff_exists.mp hnotNone
  have hpOpt' : opt = some p := hpOpt.symm
  have hp : p ∈ selected ∧
      Combinatorics.Selection.NSelection.rankBy value selected p = k :=
    Combinatorics.Selection.NSelection.particleAtRankBy_eq_some_iff.mp
      (by simpa [opt] using hpOpt')
  have hvalue : valueAtRankBy value selected fallback k = value p := by
    simp [valueAtRankBy, opt, hpOpt']
  have hkeyCard := hp.2
  unfold Combinatorics.Selection.NSelection.rankBy
    Combinatorics.Selection.NSelection.rank at hkeyCard
  rw [Finset.filter_image] at hkeyCard
  rw [Finset.card_image_of_injective _
    (Combinatorics.Selection.NSelection.valueKey_injective value)] at hkeyCard
  have hstrictSubset : (selected.filter fun q => value q < value p) ⊆
      selected.filter fun q =>
        Combinatorics.Selection.NSelection.valueKey value q <
          Combinatorics.Selection.NSelection.valueKey value p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqin, hlt⟩
    exact Finset.mem_filter.mpr ⟨hqin, Prod.Lex.left q p hlt⟩
  have hstrictCard : (selected.filter fun q => value q < value p).card ≤ k := by
    calc
      (selected.filter fun q => value q < value p).card ≤
          (selected.filter fun q =>
            Combinatorics.Selection.NSelection.valueKey value q <
              Combinatorics.Selection.NSelection.valueKey value p).card :=
        Finset.card_le_card hstrictSubset
      _ = k := hkeyCard
  have hpNotKey : p ∉ selected.filter fun q =>
      Combinatorics.Selection.NSelection.valueKey value q <
        Combinatorics.Selection.NSelection.valueKey value p := by
    simp
  have hinsert : insert p (selected.filter fun q =>
      Combinatorics.Selection.NSelection.valueKey value q <
        Combinatorics.Selection.NSelection.valueKey value p) ⊆
      selected.filter fun q => value q ≤ value p := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_filter.mpr ⟨hp.1, le_rfl⟩
    · rcases Finset.mem_filter.mp hq with ⟨hqin, hkey⟩
      have hle : value q ≤ value p := by
        change Prod.Lex (· < ·) (· < ·) (value q, q) (value p, p) at hkey
        rcases Prod.Lex.lt_iff.mp hkey with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact heq.le
      exact Finset.mem_filter.mpr ⟨hqin, hle⟩
  have hleCard : k + 1 ≤ (selected.filter fun q => value q ≤ value p).card := by
    calc
      k + 1 = (insert p (selected.filter fun q =>
          Combinatorics.Selection.NSelection.valueKey value q <
            Combinatorics.Selection.NSelection.valueKey value p)).card := by
        rw [Finset.card_insert_of_notMem hpNotKey, hkeyCard]
      _ ≤ (selected.filter fun q => value q ≤ value p).card :=
        Finset.card_le_card hinsert
  constructor
  · rw [hvalue]
    exact hstrictCard
  · rw [hvalue]
    exact hleCard

/-- Rank zero gives the minimum value, with the same fallback on an empty
population. The value statement is independent of label tie order. -/
theorem valueAtRankBy?_getD_zero
    [LinearOrder ι] [LinearOrder Value] (value : ι → Value) (s : Finset ι) (fallback : Value) :
    (valueAtRankBy? value s 0).getD fallback =
      if hs : s.Nonempty then s.inf' hs value else fallback := by
  classical
  by_cases hs : s.Nonempty
  · rw [dite_eq_left hs]
    let r := valueAtRankBy value s fallback 0
    have hb := valueAtRankBy_threshold_bounds value s fallback rfl (Finset.card_pos.mpr hs)
    change r = s.inf' hs value
    apply le_antisymm
    · have hz : (s.filter fun p => value p < r) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb.1)
      apply Finset.le_inf'
      intro p hp
      apply le_of_not_gt
      intro hlt
      have hm : p ∈ s.filter (fun p => value p < r) := Finset.mem_filter.mpr ⟨hp, hlt⟩
      simp [hz] at hm
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1) hb.2)
      have hp' := Finset.mem_filter.mp hp
      exact (Finset.inf'_le value hp'.1).trans hp'.2
  · rw [dite_eq_right hs]
    have hn : valueAtRankBy? value s 0 = none :=
      (valueAtRankBy?_eq_none_iff _ _ _).mpr (by simp [Finset.not_nonempty_iff_eq_empty.mp hs])
    rw [hn]
    rfl

/-- Finite selections with the same counts below every value threshold have
the same value at each rank, even when their tie-breaking label orders differ. -/
theorem valueAtRankBy_eq_of_thresholdCounts
    {ι κ Value : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder Value]
    {N : ℕ} (valueLeft : ι → Value) (valueRight : κ → Value)
    (selectedLeft : Finset ι) (selectedRight : Finset κ)
    (fallbackLeft : Value) (fallbackRight : Value)
    (hcardLeft : selectedLeft.card = N) (hcardRight : selectedRight.card = N)
    (hcounts : ∀ a : Value,
      (selectedLeft.filter fun q => valueLeft q ≤ a).card =
        (selectedRight.filter fun q => valueRight q ≤ a).card)
    (i : Fin N) :
    valueAtRankBy valueLeft selectedLeft fallbackLeft i.val =
      valueAtRankBy valueRight selectedRight fallbackRight i.val := by
  have hleft := valueAtRankBy_threshold_bounds valueLeft selectedLeft fallbackLeft
    hcardLeft i.isLt
  have hright := valueAtRankBy_threshold_bounds valueRight selectedRight fallbackRight
    hcardRight i.isLt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcountLeft := hcounts
      (valueAtRankBy valueLeft selectedLeft fallbackLeft i.val)
    have hcountRightLe :
        (selectedRight.filter fun q => valueRight q ≤
          valueAtRankBy valueLeft selectedLeft fallbackLeft i.val).card ≤ i.val := by
      calc
        (selectedRight.filter fun q => valueRight q ≤
            valueAtRankBy valueLeft selectedLeft fallbackLeft i.val).card ≤
            (selectedRight.filter fun q => valueRight q <
              valueAtRankBy valueRight selectedRight fallbackRight i.val).card := by
          apply Finset.card_le_card
          intro q hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            lt_of_le_of_lt (Finset.mem_filter.mp hq).2 hlt⟩
        _ ≤ i.val := hright.1
    have hcountLeftGe : i.val + 1 ≤
        (selectedLeft.filter fun q => valueLeft q ≤
          valueAtRankBy valueLeft selectedLeft fallbackLeft i.val).card := hleft.2
    have hcontradiction : i.val + 1 ≤ i.val := by
      calc
        i.val + 1 ≤ (selectedLeft.filter fun q => valueLeft q ≤
            valueAtRankBy valueLeft selectedLeft fallbackLeft i.val).card :=
          hcountLeftGe
        _ = (selectedRight.filter fun q => valueRight q ≤
            valueAtRankBy valueLeft selectedLeft fallbackLeft i.val).card := hcountLeft
        _ ≤ i.val := hcountRightLe
    omega
  · have hcountRight := hcounts
      (valueAtRankBy valueRight selectedRight fallbackRight i.val)
    have hcountLeftLe :
        (selectedLeft.filter fun q => valueLeft q ≤
          valueAtRankBy valueRight selectedRight fallbackRight i.val).card ≤ i.val := by
      calc
        (selectedLeft.filter fun q => valueLeft q ≤
            valueAtRankBy valueRight selectedRight fallbackRight i.val).card ≤
            (selectedLeft.filter fun q => valueLeft q <
              valueAtRankBy valueLeft selectedLeft fallbackLeft i.val).card := by
          apply Finset.card_le_card
          intro q hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            lt_of_le_of_lt (Finset.mem_filter.mp hq).2 hgt⟩
        _ ≤ i.val := hleft.1
    have hcountRightGe : i.val + 1 ≤
        (selectedRight.filter fun q => valueRight q ≤
          valueAtRankBy valueRight selectedRight fallbackRight i.val).card := hright.2
    have hcontradiction : i.val + 1 ≤ i.val := by
      calc
        i.val + 1 ≤ (selectedRight.filter fun q => valueRight q ≤
            valueAtRankBy valueRight selectedRight fallbackRight i.val).card :=
          hcountRightGe
        _ = (selectedLeft.filter fun q => valueLeft q ≤
            valueAtRankBy valueRight selectedRight fallbackRight i.val).card := hcountRight.symm
        _ ≤ i.val := hcountLeftLe
    omega
/-- Embed a finite population into a capacity index by its value/label rank. -/
noncomputable def rankByEmbedding
    [LinearOrder ι] [LinearOrder Value] (value : ι → Value) (s : Finset ι)
    {N : ℕ} (hcard : s.card ≤ N) : s ↪ Fin N where
  toFun p := ⟨rankBy value s p, (rankBy_lt_card_of_mem value p.2).trans_le hcard⟩
  inj' := fun p q h => Subtype.ext (rankBy_injOn value s p.2 q.2 (congrArg Fin.val h))

/-- Precisely the ranks below the population size are active after embedding. -/
theorem mem_range_rankByEmbedding_iff
    [LinearOrder ι] [LinearOrder Value] (value : ι → Value) (s : Finset ι)
    {N : ℕ} (hcard : s.card ≤ N) (i : Fin N) :
    i ∈ Set.range (rankByEmbedding value s hcard) ↔ i.val < s.card := by
  constructor
  · rintro ⟨p, rfl⟩
    exact rankBy_lt_card_of_mem value p.2
  · intro hi
    have hn : particleAtRankBy value s i.val ≠ none := by
      intro h
      have := particleAtRankBy_eq_none_iff.mp h
      omega
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨hps, hrank⟩ := particleAtRankBy_eq_some_iff.mp hp
    exact ⟨⟨p, hps⟩, Fin.ext hrank⟩

/-- The optional population vector records each active parent's value at
its embedded rank. All other ranks are absent by the range characterization. -/
theorem valueAtRankBy?_rankByEmbedding
    [LinearOrder ι] [LinearOrder Value] (value : ι → Value) (s : Finset ι)
    {N : ℕ} (hcard : s.card ≤ N) (p : s) :
    valueAtRankBy? value s (rankByEmbedding value s hcard p).val = some (value p) := by
  have h : particleAtRankBy value s (rankBy value s p) = some p.1 :=
    particleAtRankBy_eq_some_iff.mpr ⟨p.2, rfl⟩
  change Option.map value (particleAtRankBy value s (rankBy value s p)) = some (value p)
  rw [h]
  rfl

/-- Equal finite sizes and threshold counts identify optional ranked values,
including absent ranks and repeated values with different label tie orders. -/
theorem valueAtRankBy?_eq_of_thresholdCounts
    {ι κ Value : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder Value]
    (value : ι → Value) (other : κ → Value) (s : Finset ι) (t : Finset κ)
    (hcard : s.card = t.card)
    (hcounts : ∀ a, (s.filter fun p => value p ≤ a).card =
      (t.filter fun p => other p ≤ a).card) (k : ℕ) :
    valueAtRankBy? value s k = valueAtRankBy? other t k := by
  by_cases hk : k < s.card
  · have hp : particleAtRankBy value s k ≠ none := by
      intro hn
      have h := particleAtRankBy_eq_none_iff.mp hn
      omega
    have hq : particleAtRankBy other t k ≠ none := by
      intro hn
      have h := particleAtRankBy_eq_none_iff.mp hn
      omega
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
    have h := valueAtRankBy_eq_of_thresholdCounts value other s t (value p) (value p)
      rfl hcard.symm hcounts ⟨k, hk⟩
    simpa only [valueAtRankBy, valueAtRankBy?, hp, hq, Option.map_some, Option.getD_some,
      Option.some.injEq] using congrArg some h
  · have hs : valueAtRankBy? value s k = none := (valueAtRankBy?_eq_none_iff _ _ _).2 (by omega)
    have ht : valueAtRankBy? other t k = none := (valueAtRankBy?_eq_none_iff _ _ _).2 (by omega)
    exact hs.trans ht.symm


end Combinatorics.Selection.NSelection

end
