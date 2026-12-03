/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Infinite.Basic

namespace BranchProc

/-!
# Totalized first-N selection

## Public declarations

For candidate set \(A(\omega)\), observed key
\(K_\omega(q)=(v(\omega,q),q)\), and lower-finiteness of \(K_\omega\) on
\(A(\omega)\), totalization returns a first-\(N\) segment; outside that
domain it returns the empty set. Membership is characterized by:

\[
q\in\operatorname{selectFirstNFromSetTotalized}(N,v,A,\omega)
\iff
\operatorname{LowerFinite}(K_\omega,A(\omega))
\ \land\ q\in A(\omega)
\ \land\ \bigl|\{r\in A(\omega):K_\omega(r)<K_\omega(q)\}\bigr|<N.
\]

- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized`:
  the canonical first-`N` finite set on the lower-finite domain, and `∅`
  outside that domain.
- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_spec`:
  on the lower-finite domain, the totalized selector satisfies
  `IsFirstNBy N`.
- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_card_le`:
  the selector has cardinality at most N on every input.
- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_empty_of_not_lowerFinite`:
  outside the lower-finite domain, the selector equals `∅`.
- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr_key`:
  preserving candidate key order preserves the selector and its fallback.
- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr_value`:
  values agreeing on the candidate set produce the same selected set.
- `BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr`:
  equal candidate sets and equal values on those candidates produce equal
  totalized selections, even at distinct sample points.
- `BranchProc.Combinatorics.Selection.NSelection.mem_selectFirstNFromSetTotalized_iff`:
  `p ∈ selectFirstNFromSetTotalized N value candidates ω` iff lower-finiteness
  holds, `p ∈ candidates ω`, and fewer than `N` candidates have smaller
  lexicographic key.
-/

@[expose] public section

namespace Combinatorics.Selection.NSelection

open _root_.BranchProc.Combinatorics.Selection.NSelection

variable {Ω ι Value : Type*}

/-- A total first-N selector.  When lower-finiteness fails, the result is
empty; the exact first-N property is only promised where lower-finiteness
holds. -/
noncomputable def selectFirstNFromSetTotalized
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (ω : Ω) : Finset ι := by
  classical
  exact if h : IsLowerFiniteBy (value ω) (candidates ω) then
    selectFirstNFromSet N (value ω) (candidates ω)
      (admitsFirstNBy_of_lowerFinite N (value ω) h)
  else ∅

theorem selectFirstNFromSetTotalized_spec
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (ω : Ω) (hgood : IsLowerFiniteBy (value ω) (candidates ω)) :
    IsFirstNBy N (value ω) (candidates ω)
      (selectFirstNFromSetTotalized N value candidates ω) := by
  classical
  simp [selectFirstNFromSetTotalized, hgood,
    selectFirstNFromSet_spec]

/-- The totalized selector never exceeds capacity, including off its lawful domain. -/
theorem selectFirstNFromSetTotalized_card_le
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι) (ω : Ω) :
    (selectFirstNFromSetTotalized N value candidates ω).card ≤ N := by
  classical
  by_cases hgood : IsLowerFiniteBy (value ω) (candidates ω)
  · exact (selectFirstNFromSetTotalized_spec N value candidates ω hgood).card_le
  · simp [selectFirstNFromSetTotalized, hgood]

theorem selectFirstNFromSetTotalized_empty_of_not_lowerFinite
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (ω : Ω) (hbad : ¬ IsLowerFiniteBy (value ω) (candidates ω)) :
    selectFirstNFromSetTotalized N value candidates ω = ∅ := by
  simp [selectFirstNFromSetTotalized, hbad]

/-- Totalized selection depends only on the order of candidate keys, including
the lower-finite test. Observations outside the candidate set are irrelevant. -/
theorem selectFirstNFromSetTotalized_congr_key
    {OtherValue : Type*} [LinearOrder ι] [LinearOrder Value] [LinearOrder OtherValue]
    (N : ℕ) (value : Ω → ι → Value) (other : Ω → ι → OtherValue)
    (candidates : Ω → Set ι) (ω : Ω)
    (hkey : ∀ p ∈ candidates ω, ∀ q ∈ candidates ω,
      valueKey (value ω) p ≤ valueKey (value ω) q ↔
        valueKey (other ω) p ≤ valueKey (other ω) q) :
    selectFirstNFromSetTotalized N value candidates ω =
      selectFirstNFromSetTotalized N other candidates ω := by
  classical
  have hlower : IsLowerFiniteBy (value ω) (candidates ω) ↔
      IsLowerFiniteBy (other ω) (candidates ω) := by
    have hset (p) (hp : p ∈ candidates ω) :
        {q | q ∈ candidates ω ∧ valueKey (value ω) q ≤ valueKey (value ω) p} =
          {q | q ∈ candidates ω ∧ valueKey (other ω) q ≤ valueKey (other ω) p} := by
      ext q
      by_cases hq : q ∈ candidates ω
      · simp only [Set.mem_ofPred_eq, hq, true_and, hkey q hq p hp]
      · simp [hq]
    constructor <;> intro h p hp
    · rw [← hset p hp]; exact h p hp
    · rw [hset p hp]; exact h p hp
  by_cases h : IsLowerFiniteBy (value ω) (candidates ω)
  · have h' := hlower.mp h
    have hs := selectFirstNFromSetTotalized_spec N value candidates ω h
    have ht := selectFirstNFromSetTotalized_spec N other candidates ω h'
    apply hs.unique
    refine ⟨ht.subset, ht.card_finite, ht.card_infinite, ?_⟩
    intro p hp q hq hqp
    apply ht.lower p hp q hq
    exact lt_iff_le_not_ge.mpr ⟨(hkey q hq p (ht.subset hp)).mp hqp.le,
      fun hpq => hqp.not_ge ((hkey p (ht.subset hp) q hq).mpr hpq)⟩
  · have h' : ¬IsLowerFiniteBy (other ω) (candidates ω) := fun h' => h (hlower.mpr h')
    simp [selectFirstNFromSetTotalized, h, h']

/-- Equal candidate observations are a special case of key-order invariance. -/
theorem selectFirstNFromSetTotalized_congr_value
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value other : Ω → ι → Value) (candidates : Ω → Set ι)
    (ω : Ω) (hvalue : Set.EqOn (value ω) (other ω) (candidates ω)) :
    selectFirstNFromSetTotalized N value candidates ω =
      selectFirstNFromSetTotalized N other candidates ω := by
  apply selectFirstNFromSetTotalized_congr_key
  intro p hp q hq
  simp only [valueKey, hvalue hp, hvalue hq]

/-- Totalized selection is invariant when both the candidate set and all
candidate observations agree, even if the two inputs use different sample
points. -/
theorem selectFirstNFromSetTotalized_congr
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value other : Ω → ι → Value)
    (candidates otherCandidates : Ω → Set ι) (ω ω' : Ω)
    (hcandidates : candidates ω = otherCandidates ω')
    (hvalue : Set.EqOn (value ω) (other ω') (candidates ω)) :
    selectFirstNFromSetTotalized N value candidates ω =
      selectFirstNFromSetTotalized N other otherCandidates ω' := by
  change selectFirstNFromSetTotalized N (fun _ p => value ω p)
      (fun _ => candidates ω) () =
    selectFirstNFromSetTotalized N (fun _ p => other ω' p)
      (fun _ => otherCandidates ω') ()
  have h := selectFirstNFromSetTotalized_congr_value N
    (fun _ p => value ω p) (fun _ p => other ω' p)
    (fun _ => candidates ω) () hvalue
  rw [← hcandidates]
  exact h

theorem mem_selectFirstNFromSetTotalized_iff
    [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (ω : Ω) (p : ι) :
    p ∈ selectFirstNFromSetTotalized N value candidates ω ↔
      IsLowerFiniteBy (value ω) (candidates ω) ∧
      p ∈ candidates ω ∧
      {q | q ∈ candidates ω ∧
        valueKey (value ω) q < valueKey (value ω) p}.Finite ∧
      {q | q ∈ candidates ω ∧
        valueKey (value ω) q < valueKey (value ω) p}.ncard < N := by
  classical
  by_cases hgood : IsLowerFiniteBy (value ω) (candidates ω)
  · rw [show selectFirstNFromSetTotalized N value candidates ω =
        selectFirstNFromSet N (value ω) (candidates ω)
          (admitsFirstNBy_of_lowerFinite N (value ω) hgood) by
      simp [selectFirstNFromSetTotalized, hgood]]
    rw [(selectFirstNFromSet_spec N (value ω) (candidates ω)
      (admitsFirstNBy_of_lowerFinite N (value ω) hgood)).mem_iff_ncard_lt p]
    simp [hgood]
  · simp [selectFirstNFromSetTotalized, hgood]

end Combinatorics.Selection.NSelection
