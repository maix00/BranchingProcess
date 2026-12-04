/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.FixedFamily
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# A union bound over a past-measurable finite population

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.measure_exists_mem_subtree_le_lintegral_card`:
  if S is a finite population observable at generation n and all its roots
  have depth at least n almost surely, the chance that any selected subtree
  belongs to a measurable event A is at most P(A) E[#S]. No antichain,
  independence between trials, deterministic population size, moment or
  offspring-ordering condition is imposed.

This derives the candidate union step in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 4.7, pp.16–17, from the existing fixed-family branching
factorization and native countable nonnegative integration. The roots may
be nested; the statement is a union bound, not a joint product-law claim.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory
open Combinatorics.Branching Combinatorics.UlamHarris
open BranchingProcess (offspringFieldLaw)
open scoped _root_.ENNReal

private theorem fixedRoot_event_factorization
    {Root α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    {n : ℕ} (p : RootIndexed.TreeNode Root α) (hp : n ≤ p.2.length)
    (B : Set (RootIndexed.StepField Root α X))
    (hB : MeasurableSet[RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n] B)
    (A : Set (TreeNode α → Step α X)) (hA : MeasurableSet A) :
    RootIndexed.stepFieldLaw μ (B ∩ {ω | (fun v => ω p.1 (p.2++v)) ∈ A}) =
      RootIndexed.stepFieldLaw μ B * offspringFieldLaw μ A := by
  let roots := fun _ : Unit => p
  have hpast : MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) p.2.length] B :=
    (RootIndexed.stepFiltration.mono hp) _ hB
  have he := RootIndexed.subtreeStepFieldVector_event_factorization μ roots
    (fun _ => rfl) (Function.injective_of_subsingleton _) B
    ((fun z : Unit → TreeNode α → Step α X => z ()) ⁻¹' A)
    hpast (hA.preimage (measurable_pi_apply ()))
  have hprob : RootIndexed.stepFieldLaw (Root := Unit) μ
      ((fun z : Unit → TreeNode α → Step α X => z ()) ⁻¹' A) = offspringFieldLaw μ A := by
    rw [← Measure.map_apply (measurable_pi_apply ()) hA]
    simp only [RootIndexed.stepFieldLaw,Measure.infinitePi_map_eval]
  rw [hprob] at he
  exact he

/-- Finite adaptive trial families need no mutual independence for their
union bound. Depth at least the observation generation is sufficient. -/
theorem RootIndexed.measure_exists_mem_subtree_le_lintegral_card
    {Root α X : Type*} [MeasurableSpace X]
    [Countable (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (n : ℕ) (population : RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (hpopulation : Measurable[RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n] population)
    (hdepth : ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root := Root) μ,
      ∀ p ∈ population ω, n ≤ p.2.length)
    (A : Set (TreeNode α → Step α X)) (hA : MeasurableSet A) :
    RootIndexed.stepFieldLaw (Root := Root) μ
      {ω | ∃ p ∈ population ω, (fun v => ω p.1 (p.2++v)) ∈ A} ≤
      offspringFieldLaw μ A *
        ∫⁻ ω, ((population ω).card : ℝ≥0∞) ∂RootIndexed.stepFieldLaw (Root := Root) μ := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let D := fun p : RootIndexed.TreeNode Root α => {ω | p ∈ population ω}
  have hD p : MeasurableSet[RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n] (D p) :=
    hpopulation (Set.to_countable {s : Finset (RootIndexed.TreeNode Root α) | p ∈ s}).measurableSet
  have hDfull p : MeasurableSet (D p) :=
    (RootIndexed.stepFiltration (Root := Root) (α := α) (X := X)).le n _ (hD p)
  have hfactor p : P (D p ∩ {ω | (fun v => ω p.1 (p.2++v)) ∈ A}) = P (D p)*offspringFieldLaw μ A := by
    by_cases hp : n ≤ p.2.length
    · exact fixedRoot_event_factorization μ p hp (D p) (hD p) A hA
    · have hz : P (D p)=0 := measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [hdepth] with ω hω
        intro hmem
        exact hp (hω p hmem))
      rw [measure_mono_null Set.inter_subset_left hz,hz,zero_mul]
  have hcount : (∫⁻ ω, ((population ω).card : ℝ≥0∞) ∂P) = ∑' p, P (D p) := by
    calc
      _ = ∫⁻ ω, ∑' p : RootIndexed.TreeNode Root α, (D p).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        apply lintegral_congr
        intro ω
        have hI (p : RootIndexed.TreeNode Root α) :
            (D p).indicator (fun _ => (1 : ℝ≥0∞)) ω = if p ∈ population ω then 1 else 0 := by
          rw [Set.indicator_apply]
          rfl
        simp_rw [hI]
        rw [tsum_eq_sum (s := population ω) (by
          intro p hp
          exact ite_eq_right hp)]
        simp
      _ = ∑' p, ∫⁻ ω, (D p).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
        lintegral_tsum (fun p => (measurable_const.indicator (hDfull p)).aemeasurable)
      _ = _ := tsum_congr fun p => lintegral_indicator_one (hDfull p)
  have hUnion : {ω | ∃ p ∈ population ω, (fun v => ω p.1 (p.2++v)) ∈ A} =
      ⋃ p, D p ∩ {ω | (fun v => ω p.1 (p.2++v)) ∈ A} := by
    ext ω
    simp [D]
  rw [hUnion]
  calc
    _ ≤ ∑' p, P (D p ∩ {ω | (fun v => ω p.1 (p.2++v)) ∈ A}) := measure_iUnion_le _
    _ = ∑' p, P (D p)*offspringFieldLaw μ A := tsum_congr hfactor
    _ = (∑' p, P (D p))*offspringFieldLaw μ A := ENNReal.tsum_mul_right
    _ = _ := by rw [← hcount,mul_comm]
