/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Combinatorics.Selection.NSelection.Enumeration
import MeasureTheory.Selection.NSelection.Totalized
public import MeasureTheory.MeasurableSpace.Option
import MeasureTheory.Selection.NSelection.AtRank

/-!
# Measurable complete ranked enumeration

## Public declarations

- `Combinatorics.Selection.NSelection.measurable_enumerateBy`: each optional
  rank label is measurable for countable labels, measurable candidate fibres
  and measurable pairwise key comparisons. The complete enumeration has the
  existing totalized empty fallback outside the lower-finite domain.
-/

@[expose] public section

open MeasureTheory

namespace Combinatorics.Selection.NSelection

/-- Measurability follows from measurable finite prefixes and their optional
rank lookup, rather than a choice of one infinite enumeration for each sample. -/
theorem measurable_enumerateBy
    {Ω ι Value : Type*} [MeasurableSpace Ω]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [LinearOrder ι] [LinearOrder Value]
    (value : Ω → ι → Value) (A : Ω → Set ι)
    (hA : Measurable A)
    (hkey : ∀ p q, Measurable fun ω => valueKey (value ω) q < valueKey (value ω) p)
    (n : ℕ) : Measurable fun ω => enumerateBy (value ω) (A ω) n := by
  let segment := selectFirstNFromSetTotalized (n + 1) value A
  have hprefix : Measurable segment := measurable_selectFirstNFromSetTotalized _ _ _ hA hkey
  have hfiber (s : Finset ι) : MeasurableSet {ω | segment ω = s} :=
    hprefix (measurableSet_singleton s)
  have hrange : (Set.range segment).Countable := Set.to_countable _
  apply measurable_to_countable'
  intro k
  cases k with
  | none =>
    exact measurableSet_particleAtRankBy_eq_none value segment hfiber hrange n
  | some p =>
    exact measurableSet_particleAtRankBy_eq_some value segment hfiber hrange hkey n p

end Combinatorics.Selection.NSelection

end
