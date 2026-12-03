/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Selection.NSelection.ByValue
public import BranchProc.MeasureTheory.Selection.NSelection.CountingMeasure
public import BranchProc.MeasureTheory.MeasurableSpace.Option
public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Finite.AtRank

namespace BranchProc

/-!
# Measurability of finite dynamic ranks

## Public declarations

For a measurable finite candidate set \(A(\omega)\) and lexicographic key
\(K_\omega\), the rank of \(p\) is the number of candidates with smaller key.
The rank map and each fibre of the particle-at-rank selector are measurable:

\[
\operatorname{rankBy}(K_\omega,A(\omega),p)
=\bigl|\{q\in A(\omega):K_\omega(q)<K_\omega(p)\}\bigr|,
\qquad
\{\omega:\operatorname{particleAtRankBy}(\omega,k)=\operatorname{some}(p)\}
\in\mathcal F.
\]

- `BranchProc.Combinatorics.Selection.NSelection.measurableSet_mem_candidates`:
  if the candidate-set fibres are measurable and its actual range is
  countable, then `{ω | p ∈ candidates ω}` is measurable.
- `BranchProc.Combinatorics.Selection.NSelection.measurable_rankBy_fixed`:
  for fixed finite `s`, measurable key comparisons imply measurability of
  `ω ↦ rankBy (value ω) s p`.
- `BranchProc.Combinatorics.Selection.NSelection.measurable_rankBy`:
  the same rank map remains measurable for random finite candidates with
  measurable fibres and countable actual range.
- `BranchProc.Combinatorics.Selection.NSelection.measurableSet_particleAtRankBy_eq_some`:
  `{ω | particleAtRankBy (value ω) (candidates ω) k = some p}` is measurable
  under those candidate and comparison hypotheses.
- `BranchProc.Combinatorics.Selection.NSelection.measurableSet_particleAtRankBy_eq_none`:
  the `none` fibre of the same selector is measurable from the candidate
  fibres and countable actual range.
- `BranchProc.Combinatorics.Selection.NSelection.measurableSet_particleAtRankBy_randomRank_eq_some`:
  the `some p` fibre is measurable when the requested rank is a measurable
  natural-valued function.
- `BranchProc.Combinatorics.Selection.NSelection.measurableSet_particleAtRankBy_randomRank_eq_none`:
  the corresponding `none` fibre is measurable under the same hypotheses.

- `BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_eq_of_countingMeasure`:
  a finite real counting measure determines the optional ranked observation.
- `BranchProc.Combinatorics.Selection.NSelection.selectedValueAtRank?`: optional ordered
  values of the existing first-N selector.
- `BranchProc.Combinatorics.Selection.NSelection.selectedValueAtRank?_eq_of_countingMeasure`:
  equal selected measures give equal optional values at every rank.
- `BranchProc.Combinatorics.Selection.NSelection.measurable_selectedValueAtRank?`: these
  observations are measurable for countable candidate labels.
- `BranchProc.Combinatorics.Selection.NSelection.measurable_valueAtRankBy?`: optional
  observed values are measurable under the same actual-range conditions and
  measurable value coordinates.

The ambient candidate type need not be countable; the hypotheses concern
only the actual range of the random finite candidate set.
-/

@[expose] public section

namespace Combinatorics.Selection.NSelection

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

open _root_.BranchProc.Combinatorics.Selection.NSelection

variable {Ω ι Value : Type*} [MeasurableSpace Ω]

/-- Membership in a random finite candidate set is measurable when its
actual range is countable and its fibres are measurable.  No countability of
the ambient candidate type is needed. -/
theorem measurableSet_mem_candidates
    (candidates : Ω → Finset ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable) (p : ι) :
    MeasurableSet {ω | p ∈ candidates ω} := by
  let S : Set (Finset ι) := Set.range candidates
  let _ : Countable S := Set.countable_coe_iff.mpr hcandidateRange
  have hset : {ω | p ∈ candidates ω} =
      ⋃ s : {s : S // p ∈ s.1}, {ω | candidates ω = s.1.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      exact ⟨⟨⟨candidates ω, Set.mem_range_self ω⟩, hp⟩, rfl⟩
    · rintro ⟨s, hs⟩
      simpa [hs] using s.2
  rw [hset]
  exact MeasurableSet.iUnion fun s => hcandidateFiber s.1.1

/-- Dynamic rank in one fixed finite candidate set is measurable. -/
theorem measurable_rankBy_fixed
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (s : Finset ι) (p : ι)
    (hkey : ∀ q : ι, Measurable fun ω =>
      valueKey (value ω) q < valueKey (value ω) p) :
    Measurable fun ω => rankBy (value ω) s p := by
  have hsum : Measurable fun ω =>
      ∑ q ∈ s, if valueKey (value ω) q < valueKey (value ω) p
        then 1 else 0 := by
    apply Finset.measurable_sum
    intro q _
    apply measurable_const.ite _ measurable_const
    simpa using (hkey q) (measurableSet_singleton True)
  convert hsum using 1
  funext ω
  unfold rankBy rank
  rw [Finset.filter_image]
  exact (Finset.card_image_of_injective _
    (valueKey_injective (value ω))).trans (Finset.card_filter _ _)

/-- Dynamic rank remains measurable for a random finite candidate set.  Only
the actual range of the candidate-set random variable is required to be
countable; the ambient particle type may be uncountable. -/
theorem measurable_rankBy
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (candidates : Ω → Finset ι) (p : ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable)
    (hkey : ∀ q : ι, Measurable fun ω =>
      valueKey (value ω) q < valueKey (value ω) p) :
    Measurable fun ω => rankBy (value ω) (candidates ω) p := by
  apply measurable_to_countable'
  intro k
  let S : Set (Finset ι) := Set.range candidates
  let _ : Countable S := Set.countable_coe_iff.mpr hcandidateRange
  have hset :
      {ω | rankBy (value ω) (candidates ω) p = k} =
        ⋃ s : S, {ω | candidates ω = s.1} ∩
          {ω | rankBy (value ω) s.1 p = k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨candidates ω, Set.mem_range_self ω⟩, rfl, h⟩
    · rintro ⟨s, hs, h⟩
      simpa [hs] using h
  rw [show (fun ω => rankBy (value ω) (candidates ω) p) ⁻¹' {k} =
      {ω | rankBy (value ω) (candidates ω) p = k} by ext; simp,
    hset]
  apply MeasurableSet.iUnion
  intro s
  apply (hcandidateFiber s.1).inter
  apply measurableSet_setOfPred.mpr
  exact (measurable_of_countable (fun r : ℕ => r = k)).comp
    (measurable_rankBy_fixed value s.1 p hkey)

/-- The fibre of a prescribed dynamically ranked particle is measurable for
a random finite candidate set with countable actual range. -/
theorem measurableSet_particleAtRankBy_eq_some
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (candidates : Ω → Finset ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable)
    (hkey : ∀ p q : ι, Measurable fun ω =>
      valueKey (value ω) q < valueKey (value ω) p)
    (k : ℕ) (p : ι) :
    MeasurableSet {ω | particleAtRankBy (value ω) (candidates ω) k = some p} := by
  let S : Set (Finset ι) := Set.range candidates
  let _ : Countable S := Set.countable_coe_iff.mpr hcandidateRange
  have hset : {ω | particleAtRankBy (value ω) (candidates ω) k = some p} =
      ⋃ s : S, {ω | candidates ω = s.1} ∩
        {ω | particleAtRankBy (value ω) s.1 k = some p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨candidates ω, Set.mem_range_self ω⟩, rfl, h⟩
    · rintro ⟨s, hs, h⟩
      simpa [hs] using h
  rw [hset]
  apply MeasurableSet.iUnion
  intro s
  apply (hcandidateFiber s.1).inter
  simp_rw [particleAtRankBy_eq_some_iff]
  by_cases hp : p ∈ s.1
  · simp only [hp, true_and]
    apply measurableSet_setOfPred.mpr
    exact (measurable_of_countable (fun r : ℕ => r = k)).comp
      (measurable_rankBy_fixed value s.1 p (hkey p))
  · simp [hp]

/-- The `none` fibre is measurable without enumerating the ambient particle
type: it is determined solely by the random candidate cardinality. -/
theorem measurableSet_particleAtRankBy_eq_none
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (candidates : Ω → Finset ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable)
    (k : ℕ) :
    MeasurableSet {ω | particleAtRankBy (value ω) (candidates ω) k = none} := by
  let S : Set (Finset ι) := Set.range candidates
  let _ : Countable S := Set.countable_coe_iff.mpr hcandidateRange
  have hset : {ω | particleAtRankBy (value ω) (candidates ω) k = none} =
      ⋃ s : {s : S // s.1.card ≤ k}, {ω | candidates ω = s.1.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [particleAtRankBy_eq_none_iff]
    constructor
    · intro h
      exact ⟨⟨⟨candidates ω, Set.mem_range_self ω⟩, h⟩, rfl⟩
    · rintro ⟨s, hs⟩
      simpa [hs] using s.2
  rw [hset]
  exact MeasurableSet.iUnion fun s => hcandidateFiber s.1.1

/-- A dynamically ranked particle remains fibre-measurable when the rank is
itself a measurable natural-valued random variable. -/
theorem measurableSet_particleAtRankBy_randomRank_eq_some
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (candidates : Ω → Finset ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable)
    (hkey : ∀ p q : ι, Measurable fun ω =>
      valueKey (value ω) q < valueKey (value ω) p)
    (rank : Ω → ℕ) (hrank : Measurable rank) (p : ι) :
    MeasurableSet
      {ω | particleAtRankBy (value ω) (candidates ω) (rank ω) = some p} := by
  have hset :
      {ω | particleAtRankBy (value ω) (candidates ω) (rank ω) = some p} =
        ⋃ k : ℕ, {ω | rank ω = k} ∩
          {ω | particleAtRankBy (value ω) (candidates ω) k = some p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨rank ω, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      simpa [hk] using h
  rw [hset]
  apply MeasurableSet.iUnion
  intro k
  have hrankSet : MeasurableSet {ω | rank ω = k} := by
    apply measurableSet_setOfPred.mpr
    exact (measurable_of_countable (fun r : ℕ => r = k)).comp hrank
  exact hrankSet.inter
    (measurableSet_particleAtRankBy_eq_some value candidates
      hcandidateFiber hcandidateRange hkey k p)

/-- The `none` fibre remains measurable for a measurable random rank. -/
theorem measurableSet_particleAtRankBy_randomRank_eq_none
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (candidates : Ω → Finset ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable)
    (rank : Ω → ℕ) (hrank : Measurable rank) :
    MeasurableSet
      {ω | particleAtRankBy (value ω) (candidates ω) (rank ω) = none} := by
  have hset :
      {ω | particleAtRankBy (value ω) (candidates ω) (rank ω) = none} =
        ⋃ k : ℕ, {ω | rank ω = k} ∩
          {ω | particleAtRankBy (value ω) (candidates ω) k = none} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨rank ω, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      simpa [hk] using h
  rw [hset]
  apply MeasurableSet.iUnion
  intro k
  have hrankSet : MeasurableSet {ω | rank ω = k} := by
    apply measurableSet_setOfPred.mpr
    exact (measurable_of_countable (fun r : ℕ => r = k)).comp hrank
  exact hrankSet.inter
    (measurableSet_particleAtRankBy_eq_none value candidates
      hcandidateFiber hcandidateRange k)

/-- A finite real point measure determines every optional ordered value,
including its number of present ranks and all repeated values. -/
theorem valueAtRankBy?_eq_of_countingMeasure
    {κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (value : ι → ℝ) (other : κ → ℝ) (s : Finset ι) (t : Finset κ)
    (hmeasure : (∑ p ∈ s, MeasureTheory.Measure.dirac (value p)) =
      ∑ p ∈ t, MeasureTheory.Measure.dirac (other p)) (k : ℕ) :
    valueAtRankBy? value s k = valueAtRankBy? other t k := by
  classical
  have hcard : s.card = t.card := by
    have h := congrArg (fun μ : MeasureTheory.Measure ℝ => μ Set.univ) hmeasure
    simpa using h
  have hcounts a : (s.filter fun p => value p ≤ a).card =
      (t.filter fun p => other p ≤ a).card := by
    have h := congrArg (fun μ : MeasureTheory.Measure ℝ => μ (Set.Iic a)) hmeasure
    simpa [MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_apply, Finset.sum_boole] using h
  exact valueAtRankBy?_eq_of_thresholdCounts value other s t hcard hcounts k

/-- Optional values at ranks are measurable. Only the countable actual range
of the finite candidate set is required, not a countable ambient label space. -/
theorem measurable_valueAtRankBy?
    [LinearOrder ι] [LinearOrder Value] [MeasurableSpace Value]
    (value : Ω → ι → Value) (candidates : Ω → Finset ι)
    (hcandidateFiber : ∀ s, MeasurableSet {ω | candidates ω = s})
    (hcandidateRange : (Set.range candidates).Countable)
    (hkey : ∀ p q, Measurable fun ω => valueKey (value ω) q < valueKey (value ω) p)
    (hvalue : ∀ p, Measurable fun ω => value ω p) (k : ℕ) :
    Measurable (fun ω => valueAtRankBy? (value ω) (candidates ω) k) := by
  classical
  let A : Set ι := ⋃ s ∈ Set.range candidates, (↑s : Set ι)
  have hA : A.Countable := hcandidateRange.biUnion (fun s _ => s.finite_toSet.countable)
  let _ : Countable A := Set.countable_coe_iff.mpr hA
  intro B hB
  have heq : (fun ω => valueAtRankBy? (value ω) (candidates ω) k) ⁻¹' B =
      (if none ∈ B then {ω | particleAtRankBy (value ω) (candidates ω) k = none} else ∅) ∪
        ⋃ p : A, {ω | particleAtRankBy (value ω) (candidates ω) k = some p.1} ∩
          {ω | some (value ω p.1) ∈ B} := by
    ext ω
    constructor
    · intro h
      cases hp : particleAtRankBy (value ω) (candidates ω) k with
      | none =>
          have hn : none ∈ B := by simpa [valueAtRankBy?, hp] using h
          exact Or.inl (by simp only [hn, ite_true, Set.mem_ofPred_eq]; exact hp)
      | some p =>
          have hmem := (particleAtRankBy_eq_some_iff.mp hp).1
          have hpA : p ∈ A := Set.mem_iUnion_of_mem (candidates ω)
            (Set.mem_iUnion_of_mem (Set.mem_range_self ω) hmem)
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hpA⟩, hp,
            by simpa [valueAtRankBy?, hp] using h⟩)
    · intro h
      rcases h with h | h
      · by_cases hn : none ∈ B
        · have hp : particleAtRankBy (value ω) (candidates ω) k = none := by
            simpa only [hn, ite_true, Set.mem_ofPred_eq] using h
          simpa [valueAtRankBy?, hp] using hn
        · simp only [hn, ite_false, Set.mem_empty_iff_false] at h
      · obtain ⟨p, hp, hv⟩ := Set.mem_iUnion.mp h
        change particleAtRankBy (value ω) (candidates ω) k = some p.1 at hp
        simpa [valueAtRankBy?, hp] using hv
  rw [heq]
  apply MeasurableSet.union
  · split_ifs
    · exact measurableSet_particleAtRankBy_eq_none value candidates
        hcandidateFiber hcandidateRange k
    · exact MeasurableSet.empty
  · apply MeasurableSet.iUnion
    intro p
    exact (measurableSet_particleAtRankBy_eq_some value candidates
      hcandidateFiber hcandidateRange hkey k p.1).inter
        (hB.preimage (measurable_option_some.comp (hvalue p.1)))


/-- Observe one ordered value of the existing totalized first-N selector.
Missing ranks remain absent, including when the candidate domain is invalid. -/
noncomputable def selectedValueAtRank?
    {Ω ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι) (ω : Ω) (k : ℕ) : Option Value :=
  valueAtRankBy? (value ω) (selectFirstNFromSetTotalized N value candidates ω) k

/-- The complete optional rank observation depends only on the selected
counting measure, with all multiplicities retained. Capacities may differ. -/
theorem selectedValueAtRank?_eq_of_countingMeasure
    {Ω Ω' ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (N M : ℕ) (value : Ω → ι → ℝ) (other : Ω' → κ → ℝ)
    (candidates : Ω → Set ι) (partners : Ω' → Set κ) (ω : Ω) (ω' : Ω')
    (hmeasure : selectedCountingMeasure N value candidates ω =
      selectedCountingMeasure M other partners ω') (k : ℕ) :
    selectedValueAtRank? N value candidates ω k =
      selectedValueAtRank? M other partners ω' k :=
  valueAtRankBy?_eq_of_countingMeasure _ _ _ _ hmeasure k

/-- Optional ordered values of the totalized first-N selector are measurable
for countable labels, measurable candidates, values and key comparisons. -/
theorem measurable_selectedValueAtRank?
    {Ω ι Value : Type*} [MeasurableSpace Ω] [Countable ι]
    [LinearOrder ι] [LinearOrder Value] [MeasurableSpace Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (hcandidates : Measurable candidates)
    (hkey : ∀ p q, Measurable fun ω => valueKey (value ω) q < valueKey (value ω) p)
    (hvalue : ∀ p, Measurable fun ω => value ω p) (k : ℕ) :
    Measurable (fun ω => selectedValueAtRank? N value candidates ω k) := by
  have hs := measurable_selectFirstNFromSetTotalized N value candidates hcandidates hkey
  exact measurable_valueAtRankBy? value _ (fun s => hs (measurableSet_singleton s))
    (Set.to_countable _) hkey hvalue k

end Combinatorics.Selection.NSelection
