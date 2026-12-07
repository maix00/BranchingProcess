/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Selection.NSelection.Admissible
public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Infinite.Totalized
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

namespace BranchProc

/-!
# Measurability of totalized first-N selection

## Public declarations

For countable labels, measurable candidate fibres, and measurable pairwise
key comparisons, the totalized first-\(N\) selector is a measurable map into
finite sets:

\[
\operatorname{Measurable}\!\left(
\omega\mapsto
\operatorname{selectFirstNFromSetTotalized}(N,v,A,\omega)\right).
\]

- `BranchProc.Combinatorics.Selection.NSelection.measurable_selectFirstNFromSetTotalized`:
  when labels are countable, the candidate set is measurable, and all
  pairwise key comparisons are measurable, the totalized first-`N` selector
  is a measurable finite-set-valued map.
- `BranchProc.Combinatorics.Selection.NSelection.measurable_selectFirstNFromSetTotalized_of_measurable_capacity`:
  the same conclusion for a measurable natural-number capacity $N(\omega)$,
  by partitioning the sample space into its capacity fibres.
-/

open _root_.MeasureTheory

@[expose] public section

namespace Combinatorics.Selection.NSelection

variable {Ω ι Value : Type*}

theorem measurable_selectFirstNFromSetTotalized
    [MeasurableSpace Ω]
    [Countable ι] [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (hcandidates : Measurable candidates)
    (hkey : ∀ p q : ι, Measurable fun ω =>
      valueKey (value ω) q < valueKey (value ω) p) :
    Measurable fun ω => selectFirstNFromSetTotalized N value candidates ω := by
  classical
  rw [measurable_finset_iff]
  intro p
  simp_rw [mem_selectFirstNFromSetTotalized_iff]
  have hgood : Measurable fun ω => IsLowerFiniteBy (value ω) (candidates ω) :=
    measurableSet_setOfPred.mp
      (measurableSet_lowerFiniteDomain value candidates hcandidates hkey)
  have hmem : Measurable fun ω => p ∈ candidates ω :=
    (measurable_set_mem p).comp hcandidates
  let lower : Ω → Set ι := fun ω =>
    {q | q ∈ candidates ω ∧ valueKey (value ω) q < valueKey (value ω) p}
  have hlower : Measurable lower := by
    rw [measurable_set_iff]
    intro q
    exact ((measurable_set_mem q).comp hcandidates).and (hkey p q)
  have hfinite : Measurable fun ω => (lower ω).Finite := by
    apply measurableSet_setOfPred.mp
    exact MeasurableSet.setOfPred_finite.preimage hlower
  have hncard : Measurable fun ω => (lower ω).ncard := measurable_ncard.comp hlower
  exact hgood.and (hmem.and
    (hfinite.and ((measurable_of_countable (fun k : ℕ => k < N)).comp hncard)))


/-- Totalized selection remains measurable for a measurable, sample-dependent capacity. -/
theorem measurable_selectFirstNFromSetTotalized_of_measurable_capacity
    [MeasurableSpace Ω]
    [Countable ι] [LinearOrder ι] [LinearOrder Value]
    (capacity : Ω → ℕ) (hcapacity : Measurable capacity)
    (value : Ω → ι → Value) (candidates : Ω → Set ι)
    (hcandidates : Measurable candidates)
    (hkey : ∀ p q : ι, Measurable fun ω =>
      valueKey (value ω) q < valueKey (value ω) p) :
    Measurable fun ω => selectFirstNFromSetTotalized (capacity ω) value candidates ω := by
  classical
  rw [measurable_finset_iff]
  intro p
  apply measurableSet_setOfPred.mp
  rw [show {ω | p ∈ selectFirstNFromSetTotalized (capacity ω) value candidates ω} =
    ⋃ n : ℕ, {ω | capacity ω = n} ∩
      {ω | p ∈ selectFirstNFromSetTotalized n value candidates ω} by
       ext ω
       simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
       exact ⟨fun h => ⟨capacity ω, rfl, h⟩,
         fun ⟨n, hn, hp⟩ => hn.symm ▸ hp⟩]
  exact MeasurableSet.iUnion fun n =>
    (hcapacity (measurableSet_singleton n)).inter
      ((measurable_finset_iff.mp
        (measurable_selectFirstNFromSetTotalized n value candidates hcandidates hkey) p).setOf)

end Combinatorics.Selection.NSelection
