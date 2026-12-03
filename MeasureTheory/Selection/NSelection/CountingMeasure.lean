/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Combinatorics.Selection.NSelection.Mechanism.Infinite.ThresholdCount
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import MeasureTheory.Selection.NSelection.Totalized
import MeasureTheory.Selection.NSelection.ByValue

/-!
# First-N selection depends on position multiplicities

## Public declarations

- `IsFirstNBy.countingMeasure_eq_of_cappedThresholdCounts`: equal capacity-capped candidate threshold
  counts give equal selected position counting measures. Labels may differ,
  ties retain multiplicity, and no nonempty or finite-family assumption is used.
  The selections themselves are finite, as required by first-N selection.
- `selectedCountingMeasure` and `measurable_selectedCountingMeasure`: the
  existing totalized selector observed as a finite position measure.
- `selectedCountingMeasure_eq_of_cappedThresholdCounts`: its equality on lawful domains.
- `selectedCountingMeasure_map_eq`: the resulting common transition-law criterion
  under a measurable change of the fresh batch, with explicit a.e. hypotheses.
-/

@[expose] public section

namespace Combinatorics.Selection.NSelection

open MeasureTheory

private theorem sum_dirac_Iic {ι : Type*} (value : ι → ℝ) (s : Finset ι) (a : ℝ) :
    (∑ q ∈ s, Measure.dirac (value q)) (Set.Iic a) =
      ((s.filter fun q => value q ≤ a).card : ENNReal) := by
  classical
  simp [measurableSet_Iic, Measure.dirac_apply', Set.indicator_apply, Finset.sum_boole]

/-- The selected position measure depends on candidate counts, including all
multiplicities, and not on the particular labels used to break ties. -/
theorem IsFirstNBy.countingMeasure_eq_of_cappedThresholdCounts
    {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {N : ℕ} {value : ι → ℝ} {other : κ → ℝ}
    {candidates : Set ι} {partners : Set κ} {selected : Finset ι} {chosen : Finset κ}
    (hselected : IsFirstNBy N value candidates selected)
    (hchosen : IsFirstNBy N other partners chosen)
    (hcounts : ∀ a, min (N : ℕ∞) {q | q ∈ candidates ∧ value q ≤ a}.encard =
      min (N : ℕ∞) {q | q ∈ partners ∧ other q ≤ a}.encard) :
    (∑ q ∈ selected, Measure.dirac (value q)) =
      ∑ q ∈ chosen, Measure.dirac (other q) := by
  apply Measure.ext_of_Iic
  intro a
  rw [sum_dirac_Iic, sum_dirac_Iic, hselected.filter_card_eq_of_cappedThresholdCounts hchosen hcounts a]

/-- The finite position measure returned by the existing totalized selector.
This is an observation of that selector, not another selection algorithm. -/
noncomputable def selectedCountingMeasure {Ω ι : Type*} [LinearOrder ι]
    (N : ℕ) (value : Ω → ι → ℝ) (candidates : Ω → Set ι) (ω : Ω) : Measure ℝ :=
  ∑ q ∈ selectFirstNFromSetTotalized N value candidates ω, Measure.dirac (value ω q)

private theorem measurable_finsetCountingMeasure {ι : Type*} [Countable ι] :
    Measurable (fun p : Finset ι × (ι → ℝ) => ∑ q ∈ p.1, Measure.dirac (p.2 q)) := by
  apply measurable_from_prod_countable_right
  intro s
  change Measurable (fun v : ι → ℝ => ∑ q ∈ s, Measure.dirac (v q))
  exact Finset.measurable_sum s fun q _ => Measure.measurable_dirac.comp (measurable_pi_apply q)

/-- Measurability of the position-multiplicity transition observation. -/
theorem measurable_selectedCountingMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [LinearOrder ι]
    (N : ℕ) (value : Ω → ι → ℝ) (candidates : Ω → Set ι)
    (hcandidates : Measurable candidates) (hvalue : ∀ q, Measurable fun ω => value ω q) :
    Measurable (selectedCountingMeasure N value candidates) := by
  have hs := measurable_selectFirstNFromSetTotalized N value candidates hcandidates
    (measurable_valueKey_lt value hvalue)
  have h := measurable_finsetCountingMeasure.comp (hs.prodMk (Measurable.of_eval hvalue))
  convert h using 1
  rfl

/-- Equal capacity-capped candidate threshold multiplicities identify the finite selected
position measure, on the lawful domains of the two totalized selectors. -/
theorem selectedCountingMeasure_eq_of_cappedThresholdCounts {Ω ι κ : Type*}
    [LinearOrder ι] [LinearOrder κ]
    (N : ℕ) (value : Ω → ι → ℝ) (other : Ω → κ → ℝ)
    (candidates : Ω → Set ι) (partners : Ω → Set κ) (ω : Ω)
    (hgood : IsLowerFiniteBy (value ω) (candidates ω))
    (hgood' : IsLowerFiniteBy (other ω) (partners ω))
    (hcounts : ∀ a, min (N : ℕ∞) {q | q ∈ candidates ω ∧ value ω q ≤ a}.encard =
      min (N : ℕ∞) {q | q ∈ partners ω ∧ other ω q ≤ a}.encard) :
    selectedCountingMeasure N value candidates ω = selectedCountingMeasure N other partners ω :=
  (selectFirstNFromSetTotalized_spec N value candidates ω hgood).countingMeasure_eq_of_cappedThresholdCounts
    (selectFirstNFromSetTotalized_spec N other partners ω hgood') hcounts

/-- A measurable change of a fresh batch preserves its selected-position
transition law when the lawful candidate multiplicities agree almost surely.
No probability, nonempty-family or finite-total-offspring hypothesis is needed. -/
theorem selectedCountingMeasure_map_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [LinearOrder ι]
    (μ : Measure Ω) (T : Ω → Ω) (hT : Measurable T)
    (N : ℕ) (value : Ω → ι → ℝ) (candidates : Ω → Set ι)
    (hcandidates : Measurable candidates) (hvalue : ∀ q, Measurable fun ω => value ω q)
    (hgood : ∀ᵐ ω ∂μ, IsLowerFiniteBy (value ω) (candidates ω) ∧
      IsLowerFiniteBy (value (T ω)) (candidates (T ω)))
    (hcounts : ∀ᵐ ω ∂μ, ∀ a,
      min (N : ℕ∞) {q | q ∈ candidates ω ∧ value ω q ≤ a}.encard =
        min (N : ℕ∞) {q | q ∈ candidates (T ω) ∧ value (T ω) q ≤ a}.encard) :
    (μ.map T).map (selectedCountingMeasure N value candidates) =
      μ.map (selectedCountingMeasure N value candidates) := by
  rw [Measure.map_map (measurable_selectedCountingMeasure N value candidates hcandidates hvalue) hT]
  apply Measure.map_congr
  filter_upwards [hgood, hcounts] with ω hg hc
  exact (selectedCountingMeasure_eq_of_cappedThresholdCounts N value
    (fun ω => value (T ω)) candidates (fun ω => candidates (T ω)) ω hg.1 hg.2 hc).symm

end Combinatorics.Selection.NSelection
