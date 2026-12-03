/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Realization
public import BranchProc.Probability.BranchingRandomWalk.Step.PointMeasure.Basic
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Structural
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.CrossWeight
public import BranchProc.Combinatorics.BranchingWalk.Step.Map

import BranchProc.Probability.RandomMeasure.ExponentialTilt

namespace BranchProc

/-!
# Branching laws presented through a measurable scalar ordering

A raw child law is never assumed to use ordered slots. A `StepLaw` stores an
abstract mark law, a measurable real potential, and deterministic measurable
code whose legal domain has full raw-law measure and which lists every child
there increasingly by that potential. Indexed
variables are read only after applying this code.

## Public declarations

* `StepLaw` packages the raw child law, its real-valued potential, and the
  deterministic measurable ordering rule and its a.e. legal-domain proof.
  `StepLaw.ranked` instantiates this single interface from any raw law supported
  a.e. on lower-finite keys. `StepLaw.sorted` pushes the raw
  law to ordered child slots; `StepLaw.sortedPotentialImage` then maps every
  child mark through the potential. The two corresponding
  `isProbabilityMeasure` instances preserve probability laws.
* `StepLaw.displacement?` reads the optional child at a slot, and
  `StepLaw.displacement` reads its potential value, using zero for an absent
  child. `displacement?_measurable` and `displacement_measurable` prove the
  coordinate maps measurable.
* `StepLaw.sorted_orderedBy` states that the ordered law assigns its full mass
  to steps ordered by the potential, and `StepLaw.sorted_pointMeasure` gives
  equality of child point measures on the legal domain. `StepLaw.nonempty_ordering_iff`
  preserves nonemptiness on that domain; `sorted_nonemptySupport` transfers its
  probability through the ordered law. The real-valued image satisfies
  `sortedPotentialImage_nonemptySupport` and
  `sortedPotentialImage_orderedBy`.
* `StepLaw.lintegral_childCount_sortedPotentialImage`: the mean offspring
  count $\mathbb E[\#\Xi]$ is unchanged by ordering and projection.
* `Step.totalPotentialWeight_map` commutes the total exponential potential
  weight with mapping the child marks through the potential.
  `StepLaw.pointMeasureFunctional_ordering`,
  `totalChildWeight_ordering`, and `totalPotentialWeight_ordering` state the
  resulting invariance of point-measure functionals and exponential weights.
* `StepLaw.sorted_hasBoundaryNormalization` transfers the boundary identity
  $\int \operatorname{totalPotentialWeight}(\varphi,-1)(\xi)\,dL(\xi)=1$
  to the ordered law, and
  `sortedPotentialImage_hasBoundaryNormalization` transfers it to the
  real-valued potential image.
* `StepLaw.sortedPotentialImage_hasFiniteCrossWeight` transfers
  $\mathbb E[\sum_{i\ne j}e^{-\varphi(X_i)-\varphi(X_j)}]<\infty$
  from the raw law to the sorted real displacements under boundary normalization.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching

structure StepLaw (ι κ X : Type*) [MeasurableSpace X] [LT κ] where
  potential : Potential X
  raw : Measure (Combinatorics.Branching.Step ι X)
  ordering : MeasurableStepOrdering ι κ X potential
  ae_domain : ∀ᵐ ξ ∂raw, ξ ∈ ordering.domain

/-- A raw law supported almost surely on lower-finite potential/old-slot keys
has its canonical complete rank ordering. Finite exponential expectation is one
sufficient source of this premise, not an additional requirement. -/
noncomputable def StepLaw.ranked {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X))
    (h : ∀ᵐ ξ ∂μ, Combinatorics.Selection.NSelection.IsLowerFiniteBy
      (ξ.potentialValue' φ) (support ξ)) : StepLaw ℕ ℕ X where
  potential := φ
  raw := μ
  ordering := MeasurableStepOrdering.ranked φ
  ae_domain := h

noncomputable def StepLaw.sorted {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) : Measure (Combinatorics.Branching.Step κ X) :=
  L.raw.map L.ordering

/-- The law of ordered children after projecting their marks through the
law's scalar potential. This keeps child slots and multiplicities unchanged
while putting the spatial increments in `ℝ`. -/
noncomputable def StepLaw.sortedPotentialImage {ι κ X : Type*}
    [MeasurableSpace X] [LT κ] (L : StepLaw ι κ X) :
    Measure (Combinatorics.Branching.Step κ ℝ) :=
  L.sorted.map (fun ξ => ξ.map L.potential)

instance StepLaw.sorted.isProbabilityMeasure
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) [IsProbabilityMeasure L.raw] :
    IsProbabilityMeasure L.sorted := by
  unfold StepLaw.sorted
  infer_instance

instance StepLaw.sortedPotentialImage.isProbabilityMeasure
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) [IsProbabilityMeasure L.raw] :
    IsProbabilityMeasure L.sortedPotentialImage := by
  unfold StepLaw.sortedPotentialImage
  exact (Measure.isProbabilityMeasure_map_iff
    (Step.map_measurable L.potential.measurable_toFun).aemeasurable).2 inferInstance

def StepLaw.displacement? {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (i : κ) :
    Combinatorics.Branching.Step ι X → Option X :=
  fun ξ => L.ordering ξ i

theorem StepLaw.displacement?_measurable
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (i : κ) : Measurable (L.displacement? i) :=
  (measurable_pi_apply i).comp L.ordering.measurable_ordered

/-- The real indexed displacement `φ(Ξᵢ)`, assigning zero to absence. -/
def StepLaw.displacement {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (i : κ) :
    Combinatorics.Branching.Step ι X → ℝ :=
  fun ξ => (L.ordering ξ).potentialValue' L.potential i

theorem StepLaw.displacement_measurable
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (i : κ) : Measurable (L.displacement i) :=
  (Step.potentialValue'_measurable L.potential i).comp
    L.ordering.measurable_ordered

theorem StepLaw.sorted_orderedBy
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X)
    (hmeas : MeasurableSet
      {ξ : Combinatorics.Branching.Step κ X | ξ.IsOrderedBy L.potential}) :
    L.sorted {ξ | ξ.IsOrderedBy L.potential} = L.raw Set.univ := by
  rw [StepLaw.sorted, Measure.map_apply L.ordering.measurable_ordered hmeas]
  apply measure_congr
  filter_upwards [L.ae_domain] with ξ hξ
  exact iff_of_true (L.ordering.isOrderedBy ξ hξ) (Set.mem_univ ξ)

theorem StepLaw.sorted_pointMeasure
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (ξ : Combinatorics.Branching.Step ι X) (hξ : ξ ∈ L.ordering.domain) :
    stepPointMeasure (L.ordering ξ) = stepPointMeasure ξ :=
  L.ordering.pointMeasure_ordered ξ hξ

private theorem measurable_ennreal_childCount
    {α Y : Type*} [Countable α] [MeasurableSpace Y] :
    Measurable (fun ξ : Step α Y => (ξ.childCount : ℝ≥0∞)) :=
  (measurable_of_countable fun n : ℕ∞ => (n : ℝ≥0∞)).comp Step.childCount_measurable

/-- The expected number of children is a property of the point measure and
is invariant under ordering and projection of the marks. -/
theorem StepLaw.lintegral_childCount_sortedPotentialImage
    {ι κ X : Type*} [MeasurableSpace X] [Countable ι] [Countable κ] [LT κ]
    (L : StepLaw ι κ X) :
    (∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂L.sortedPotentialImage) =
      ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂L.raw := by
  unfold StepLaw.sortedPotentialImage
  rw [lintegral_map (f := fun ξ : Step κ ℝ => (ξ.childCount : ℝ≥0∞))
    (g := fun ξ : Step κ X => ξ.map L.potential) measurable_ennreal_childCount
    (Step.map_measurable L.potential.measurable_toFun)]
  simp only [Step.childCount_map]
  rw [StepLaw.sorted, lintegral_map
    (f := fun ξ : Step κ X => (ξ.childCount : ℝ≥0∞)) measurable_ennreal_childCount
    L.ordering.measurable_ordered]
  apply lintegral_congr_ae
  filter_upwards [L.ae_domain] with ξ hξ
  rw [← stepPointMeasure_univ, L.sorted_pointMeasure ξ hξ, stepPointMeasure_univ]

theorem StepLaw.nonempty_ordering_iff
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (ξ : Combinatorics.Branching.Step ι X) (hξ : ξ ∈ L.ordering.domain) :
    L.ordering ξ ∈ nonemptySupport ↔ ξ ∈ nonemptySupport := by
  constructor
  · intro hord
    by_contra hraw
    have hzero : stepPointMeasure ξ = 0 :=
      (stepPointMeasure_eq_zero_iff ξ).2 hraw
    have hordzero : stepPointMeasure (L.ordering ξ) = 0 := by
      rw [L.sorted_pointMeasure ξ hξ, hzero]
    exact (stepPointMeasure_eq_zero_iff (L.ordering ξ)).1 hordzero hord
  · rintro ⟨j, y, hj⟩
    obtain ⟨i, hi⟩ := L.ordering.covers ξ hξ j y hj
    exact ⟨i, y, hi⟩

theorem StepLaw.sorted_nonemptySupport
    {ι κ X : Type*} [MeasurableSpace X] [Countable κ]
    [LT κ] (L : StepLaw ι κ X) :
    L.sorted nonemptySupport = L.raw nonemptySupport := by
  rw [StepLaw.sorted, Measure.map_apply L.ordering.measurable_ordered
    nonemptySupport_measurable]
  apply measure_congr
  filter_upwards [L.ae_domain] with ξ hξ
  exact L.nonempty_ordering_iff ξ hξ

theorem StepLaw.sortedPotentialImage_nonemptySupport
    {ι κ X : Type*} [MeasurableSpace X] [Countable κ] [LT κ]
    (L : StepLaw ι κ X) :
    L.sortedPotentialImage nonemptySupport = L.sorted nonemptySupport := by
  rw [StepLaw.sortedPotentialImage,
    Measure.map_apply (Step.map_measurable L.potential.measurable_toFun)
      nonemptySupport_measurable]
  congr 1
  ext ξ
  simp [nonemptySupport]

theorem StepLaw.sortedPotentialImage_orderedBy
    {ι κ X : Type*} [MeasurableSpace X] [Countable κ] [LT κ]
    (L : StepLaw ι κ X) :
    L.sortedPotentialImage (orderedBySteps realPotential) = L.sorted Set.univ := by
  rw [StepLaw.sortedPotentialImage,
    Measure.map_apply (Step.map_measurable L.potential.measurable_toFun)
      (orderedBySteps_measurable realPotential)]
  have hpre :
      (fun ξ : Combinatorics.Branching.Step κ X => ξ.map L.potential) ⁻¹'
        orderedBySteps realPotential = orderedBySteps L.potential := by
    ext ξ
    simp [Step.IsOrderedBy, Step.map_map, realPotential]
  rw [hpre]
  calc
    L.sorted (orderedBySteps L.potential) = L.raw Set.univ :=
      L.sorted_orderedBy (orderedBySteps_measurable L.potential)
    _ = L.sorted Set.univ := by
      rw [StepLaw.sorted, Measure.map_apply L.ordering.measurable_ordered
        MeasurableSet.univ]
      simp

theorem Step.totalPotentialWeight_map
    {κ X : Type*} [MeasurableSpace X] (φ : Potential X)
    (ξ : Combinatorics.Branching.Step κ X) :
    totalPotentialWeight realPotential (-1) (ξ.map φ) =
      totalPotentialWeight φ (-1) ξ := by
  unfold totalPotentialWeight
  apply tsum_congr
  intro i
  cases h : ξ i <;>
    simp [realizedPotentialWeight, Step.map, Step.potentialValue',
      Step.potentialAt?, realPotential, survive, h]

theorem StepLaw.pointMeasureFunctional_ordering
    {ι κ X Y : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (F : Measure X → Y)
    (ξ : Combinatorics.Branching.Step ι X) (hξ : ξ ∈ L.ordering.domain) :
    F (stepPointMeasure (L.ordering ξ)) = F (stepPointMeasure ξ) := by
  rw [L.sorted_pointMeasure ξ hξ]

theorem StepLaw.totalChildWeight_ordering
    {ι κ : Type*} [LT κ] (L : StepLaw ι κ ℝ)
    (ξ : Combinatorics.Branching.Step ι ℝ) (hξ : ξ ∈ L.ordering.domain) :
    totalChildWeight (L.ordering ξ) = totalChildWeight ξ := by
  rw [← lintegral_stepPointMeasure_exp (L.ordering ξ),
    ← lintegral_stepPointMeasure_exp ξ, L.sorted_pointMeasure ξ hξ]

/-- The complete exponential potential weight is invariant under the
ordering rule because the rule preserves the child's point measure. -/
theorem StepLaw.totalPotentialWeight_ordering
    {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (ξ : Combinatorics.Branching.Step ι X) (hξ : ξ ∈ L.ordering.domain) :
    totalPotentialWeight L.potential (-1) (L.ordering ξ) =
      totalPotentialWeight L.potential (-1) ξ := by
  calc
    totalPotentialWeight L.potential (-1) (L.ordering ξ) =
        ∫⁻ x, ProbabilityTheory.RandomMeasure.exponentialWeight
          L.potential (-1) x ∂stepPointMeasure (L.ordering ξ) := by
      simpa [totalPotentialWeight] using
        (lintegral_stepPointMeasure_potential L.potential (-1)
          (L.ordering ξ) (f := fun _ => (1 : ENNReal)) measurable_const).symm
    _ = ∫⁻ x, ProbabilityTheory.RandomMeasure.exponentialWeight
          L.potential (-1) x ∂stepPointMeasure ξ := by
      rw [L.sorted_pointMeasure ξ hξ]
    _ = totalPotentialWeight L.potential (-1) ξ := by
      simpa [totalPotentialWeight] using
        (lintegral_stepPointMeasure_potential L.potential (-1) ξ
          (f := fun _ => (1 : ENNReal)) measurable_const)

/-- Boundary normalization is preserved when passing from raw children to
their measurable ordered realization. -/
theorem StepLaw.sorted_hasBoundaryNormalization
    {ι κ X : Type*} [Countable ι] [Countable κ] [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X)
    (h : HasBoundaryNormalization L.potential L.raw) :
    HasBoundaryNormalization L.potential L.sorted := by
  change (∫⁻ η, totalPotentialWeight L.potential (-1) η
      ∂Measure.map L.ordering L.raw) = 1
  rw [lintegral_map (totalPotentialWeight_measurable L.potential (-1))
    L.ordering.measurable_ordered]
  calc
    (∫⁻ ξ, totalPotentialWeight L.potential (-1)
        (L.ordering ξ) ∂L.raw) =
      ∫⁻ ξ, totalPotentialWeight L.potential (-1) ξ ∂L.raw := by
        apply lintegral_congr_ae
        filter_upwards [L.ae_domain] with ξ hξ
        exact L.totalPotentialWeight_ordering ξ hξ
    _ = 1 := h

/-- Projecting the ordered offspring law through its potential preserves the
boundary normalization as an ordinary real-displacement law. -/
theorem StepLaw.sortedPotentialImage_hasBoundaryNormalization
    {ι κ X : Type*} [MeasurableSpace X] [Countable ι] [Countable κ] [LT κ]
    (L : StepLaw ι κ X)
    (hboundary : HasBoundaryNormalization L.potential L.raw) :
    HasBoundaryNormalization realPotential L.sortedPotentialImage := by
  change (∫⁻ ξ, totalPotentialWeight realPotential (-1) ξ
      ∂L.sortedPotentialImage) = 1
  rw [StepLaw.sortedPotentialImage,
    lintegral_map (totalPotentialWeight_measurable realPotential (-1))
      (Step.map_measurable L.potential.measurable_toFun)]
  calc
    (∫⁻ ξ, totalPotentialWeight realPotential (-1)
        (ξ.map L.potential) ∂L.sorted) =
      ∫⁻ ξ, totalPotentialWeight L.potential (-1) ξ ∂L.sorted := by
        apply lintegral_congr
        intro ξ
        exact Step.totalPotentialWeight_map L.potential ξ
    _ = 1 := L.sorted_hasBoundaryNormalization hboundary

private lemma totalPotentialWeight_sq_eq_diagonal_add_cross
    {ι X : Type*} [MeasurableSpace X] (φ : Potential X) (ξ : Step ι X) :
    totalPotentialWeight φ (-1) ξ ^ 2 =
      totalPotentialWeight φ (-2) ξ + crossPotentialWeight φ (-1) ξ := by
  classical
  let w := realizedPotentialWeight φ (-1) ξ
  have hdiag (i : ι) : w i * w i = realizedPotentialWeight φ (-2) ξ i := by
    by_cases h : survive ξ i
    · simp only [w, realizedPotentialWeight, ite_eq_left h]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    · simp [w, realizedPotentialWeight, h]
  unfold totalPotentialWeight crossPotentialWeight
  change (∑' i, w i) ^ 2 = (∑' i, realizedPotentialWeight φ (-2) ξ i) +
    ∑' i, ∑' j, if i ≠ j then w i * w j else 0
  rw [pow_two, ← ENNReal.tsum_mul_right, ← tsum_add]
  apply tsum_congr
  intro i
  rw [← ENNReal.tsum_mul_left, tsum_eq_add_tsum_ite i, hdiag i]
  congr 1
  apply tsum_congr
  intro j
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma StepLaw.diagonalWeight_ordering
    {ι κ X : Type*} [MeasurableSpace X] [LT κ] (L : StepLaw ι κ X)
    (ξ : Step ι X) (hξ : ξ ∈ L.ordering.domain) :
    totalPotentialWeight L.potential (-2) (L.ordering ξ) =
      totalPotentialWeight L.potential (-2) ξ := by
  calc
    _ = ∫⁻ x, ProbabilityTheory.RandomMeasure.exponentialWeight L.potential (-2) x
        ∂stepPointMeasure (L.ordering ξ) := by
          simpa [totalPotentialWeight] using
            (lintegral_stepPointMeasure_potential L.potential (-2) (L.ordering ξ)
              (f := fun _ => (1 : ENNReal)) measurable_const).symm
    _ = ∫⁻ x, ProbabilityTheory.RandomMeasure.exponentialWeight L.potential (-2) x
        ∂stepPointMeasure ξ := by rw [L.sorted_pointMeasure ξ hξ]
    _ = _ := by
      simpa [totalPotentialWeight] using
        (lintegral_stepPointMeasure_potential L.potential (-2) ξ
          (f := fun _ => (1 : ENNReal)) measurable_const)

private lemma crossPotentialWeight_potentialImage
    {ι X : Type*} [MeasurableSpace X] (φ : Potential X) (ξ : Step ι X) :
    crossPotentialWeight realPotential (-1) (ξ.map φ) = crossPotentialWeight φ (-1) ξ := by
  classical
  have hslot (i : ι) : realizedPotentialWeight realPotential (-1) (ξ.map φ) i =
      realizedPotentialWeight φ (-1) ξ i := by
    cases h : ξ i <;>
      simp [realizedPotentialWeight, Step.map, Step.potentialValue',
        Step.potentialAt?, realPotential, survive, h]
  simp only [crossPotentialWeight, hslot]

/-- The off-diagonal pair weight is preserved almost surely by ordering and
projection under boundary normalization. This transports the cross-weight
assumption in Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk
with Infinite Offspring* (Fudan University, 2026), Theorem 1.1. -/
theorem StepLaw.sortedPotentialImage_hasFiniteCrossWeight
    {ι κ X : Type*} [MeasurableSpace X] [Countable ι] [Countable κ] [LT κ]
    (L : StepLaw ι κ X) (hboundary : HasBoundaryNormalization L.potential L.raw)
    (hcross : HasFiniteCrossWeight L.potential L.raw) :
    HasFiniteCrossWeight realPotential L.sortedPotentialImage := by
  change (∫⁻ ξ, crossPotentialWeight realPotential (-1) ξ ∂L.sortedPotentialImage) ≠ ∞
  rw [StepLaw.sortedPotentialImage,
    lintegral_map (crossPotentialWeight_measurable realPotential (-1))
      (Step.map_measurable L.potential.measurable_toFun)]
  simp only [crossPotentialWeight_potentialImage]
  rw [StepLaw.sorted, lintegral_map (crossPotentialWeight_measurable L.potential (-1))
    L.ordering.measurable_ordered]
  refine (lintegral_congr_ae ?_).trans_ne hcross
  filter_upwards [hboundary.ae_totalPotentialWeight_ne_top L.potential L.raw,
    L.ae_domain] with ξ hfinite hξ
  have hraw := totalPotentialWeight_sq_eq_diagonal_add_cross L.potential ξ
  have hordered := totalPotentialWeight_sq_eq_diagonal_add_cross L.potential (L.ordering ξ)
  rw [L.totalPotentialWeight_ordering ξ hξ, L.diagonalWeight_ordering ξ hξ] at hordered
  have hdiag : totalPotentialWeight L.potential (-2) ξ ≠ ∞ := by
    intro htop
    apply ENNReal.pow_ne_top hfinite
    rw [hraw, htop, top_add]
  exact (ENNReal.add_right_inj hdiag).mp (hordered.symm.trans hraw)

end ProbabilityTheory.BranchingRandomWalk
