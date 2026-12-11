/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.Moments.RateConcentration
public import BranchProc.Probability.Independence.FiniteEventCount
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.AddressFiltration.PastFuture

/-!
# Concentration for independent and past-adapted offspring coordinates

## Public declarations

* `measure_sum_coordinate_observable_le_rate`: Independent offspring coordinates satisfy the second-moment lower-tail bound b/(m(a-r)^2).
* `measure_adapted_eventCount_le_quarter_mean`: Past-adapted event counts have an exponential lower-tail bound.
* `measure_adapted_sum_coordinate_observable_le_rate`: For past-adapted finite coordinate sets of size at least L, growth failure is bounded by b/(L(a-r)^2).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

/-- Lower-tail concentration for observables of any finite set of labelled
offspring coordinates; in particular applies to an arbitrary generation. -/
theorem measure_sum_coordinate_observable_le_rate
    {Root α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (A : Finset (RootIndexed.TreeNode Root α)) (hA : 0 < A.card)
    (g : Step α X → ℝ) (hg : Measurable g) (hLp : MemLp g 2 μ)
    (mean second rate : ℝ) (hrate : rate < mean)
    (hfirst : (∫ ξ, g ξ ∂μ) = mean)
    (hsecond : (∫ ξ, (g ξ)^2 ∂μ) ≤ second) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {field | (∑ p ∈ A, g (field p.1 p.2)) ≤ (A.card : ℝ)*rate} ≤
        ENNReal.ofReal ((A.card : ℝ)*second / ((A.card : ℝ)*(mean-rate))^2) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let coord : RootIndexed.TreeNode Root α → RootIndexed.StepField Root α X → Step α X :=
    fun p ω => ω p.1 p.2
  have hm (p : RootIndexed.TreeNode Root α) : Measurable (coord p) :=
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hp (p : RootIndexed.TreeNode Root α) : MeasurePreserving (coord p) P μ :=
    ⟨hm p,RootIndexed.stepFieldLaw_coordinate_marginal μ p.1 p.2⟩
  have hind : iIndepFun coord P := by
    apply (iIndepFun_iff_iIndep (fun _ : RootIndexed.TreeNode Root α =>
      (inferInstance : MeasurableSpace (Step α X))) coord P).2
    change iIndep (RootIndexed.stepCoordinateSpace (Root := Root) (α := α) (X := X)) P
    exact RootIndexed.stepFieldLaw_coordinates_independent (Root := Root) μ
  refine BranchProc.ProbabilityTheory.measure_sum_le_rate_of_pairwise_indep (μ := P) A hA
    (fun p ω => g (coord p ω)) (fun p _ => hLp.comp_measurePreserving (hp p)) ?_
    mean second rate hrate ?_ ?_
  · intro i hi j hj hij
    exact (hind.indepFun hij).comp hg hg
  · intro p hp'
    calc
      _ = ∫ ξ, g ξ ∂P.map (coord p) :=
        (integral_map (hm p).aemeasurable hg.aestronglyMeasurable).symm
      _ = mean := by rw [(hp p).map_eq]; exact hfirst
  · intro p hp'
    calc
      _ = ∫ ξ, (g ξ)^2 ∂P.map (coord p) :=
        (integral_map (hm p).aemeasurable (hg.pow_const 2).aestronglyMeasurable).symm
      _ ≤ second := by rw [(hp p).map_eq]; exact hsecond

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open scoped Classical

theorem measure_adapted_sum_coordinate_observable_le_rate
    {Root α X : Type*} [Countable Root] [Countable α] [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (n L : ℕ) (hL : 0 < L)
    (f : RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (hf : ∀ A, @MeasurableSet _ (RootIndexed.stepGenerationSpace (Root:=Root) (α:=α) (X:=X) n)
      {ω | f ω = A})
    (g : Step α X → ℝ) (hg : Measurable g) (hLp : MemLp g 2 μ)
    (mean second rate : ℝ) (hrate : rate < mean) (hs : 0 ≤ second)
    (hfirst : (∫ ξ, g ξ ∂μ) = mean)
    (hsecond : (∫ ξ, (g ξ)^2 ∂μ) ≤ second) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | L ≤ (f ω).card ∧ (∀ p ∈ f ω, n ≤ p.2.length) ∧
        (∑ p ∈ f ω, g (ω p.1 p.2)) ≤ ((f ω).card : ℝ)*rate} ≤
      ENNReal.ofReal (second / ((L : ℝ)*(mean-rate)^2)) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let bad (A : Finset (RootIndexed.TreeNode Root α)) : Set (RootIndexed.StepField Root α X) :=
    {ω | L ≤ A.card ∧ (∀ p ∈ A, n ≤ p.2.length) ∧
        (∑ p ∈ A, g (ω p.1 p.2)) ≤ (A.card : ℝ)*rate}
  refine BranchProc.ProbabilityTheory.measure_adapted_badEvent_le_of_uniform P f bad _ ?_ ?_ ?_
  · intro A
    exact (RootIndexed.stepFiltration.le n) _ (hf A)
  · intro A
    have hb : @MeasurableSet _ (RootIndexed.stepFutureSpace (Root:=Root) (α:=α) (X:=X) n) (bad A) := by
      by_cases h : L ≤ A.card ∧ ∀ p ∈ A, n ≤ p.2.length
      · have heq : bad A = {ω | (∑ p ∈ A, g (ω p.1 p.2)) ≤ (A.card : ℝ)*rate} := by
          ext ω
          change (L ≤ A.card ∧ (∀ p ∈ A, n ≤ p.2.length) ∧ _) ↔ _
          exact ⟨fun h => h.2.2, fun hr => ⟨h.1,h.2,hr⟩⟩
        rw [heq]
        letI : MeasurableSpace (RootIndexed.StepField Root α X) := RootIndexed.stepFutureSpace n
        apply measurableSet_le
        · apply Finset.measurable_sum
          intro p hp
          apply hg.comp
          apply Measurable.of_comap_le
          change RootIndexed.stepCoordinateSpace (X:=X) p ≤ ⨆ q ∈ {q : Root × TreeNode α | n ≤ q.2.length}, RootIndexed.stepCoordinateSpace (X:=X) q
          exact le_iSup_of_le p (le_iSup_of_le (h.2 p hp) le_rfl)
        · exact measurable_const
      · have heq : bad A = ∅ := by
          ext ω; simp [bad]; tauto
        rw [heq]
        exact @MeasurableSet.empty _ (RootIndexed.stepFutureSpace (Root:=Root) (α:=α) (X:=X) n)
    exact ((RootIndexed.step_past_future_independent (Root:=Root) μ n).indepSet_of_measurableSet (hf A) hb).measure_inter_eq_mul
  · intro A
    by_cases h : L ≤ A.card ∧ ∀ p ∈ A, n ≤ p.2.length
    · have ha : 0 < A.card := hL.trans_le h.1
      have hac : 0 < (A.card : ℝ) := by exact_mod_cast ha
      have hlc : 0 < (L : ℝ) := by exact_mod_cast hL
      have hc : (L : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h.1
      refine (measure_mono (μ:=P) (s:=bad A) (t:={ω | (∑ p ∈ A, g (ω p.1 p.2)) ≤ (A.card : ℝ)*rate}) (fun ω hw => hw.2.2)).trans
        ((measure_sum_coordinate_observable_le_rate μ A ha g hg hLp mean second rate hrate hfirst hsecond).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have heq : (A.card : ℝ)*second / ((A.card : ℝ)*(mean-rate))^2 =
          second / ((A.card : ℝ)*(mean-rate)^2) := by
        field_simp [ne_of_gt hac,ne_of_gt (sub_pos.mpr hrate)]
      rw [heq]
      exact div_le_div_of_nonneg_left hs (mul_pos hlc (sq_pos_of_pos (sub_pos.mpr hrate)))
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    · have heq : bad A = ∅ := by
        ext ω; simp [bad]; tauto
      rw [heq,measure_empty]
      exact zero_le

/-- Conditional exponential lower-tail bound for a measurable event in a fresh
collection of reproduction coordinates chosen using only the past. -/
theorem measure_adapted_eventCount_le_quarter_mean
    {Root α X : Type*} [Countable Root] [Countable α] [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (n L : ℕ) (hL : 0 < L)
    (f : RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (hf : ∀ A, @MeasurableSet _ (RootIndexed.stepGenerationSpace (Root:=Root) (α:=α) (X:=X) n)
      {ω | f ω = A})
    (E : Set (Step α X)) (hE : MeasurableSet E) :
    let q : ℝ := (μ E).toReal
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | L ≤ (f ω).card ∧ (∀ p ∈ f ω, n ≤ p.2.length) ∧
        (∑ p ∈ f ω, E.indicator (fun _ => (1 : ℝ)) (ω p.1 p.2)) ≤
          ((f ω).card : ℝ)*q/4} ≤
      ENNReal.ofReal (Real.exp (-((L : ℝ)*q/4))) := by
  classical
  dsimp only
  let q : ℝ := (μ E).toReal
  let g := E.indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hE
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let bad (A : Finset (RootIndexed.TreeNode Root α)) : Set (RootIndexed.StepField Root α X) :=
    {ω | L ≤ A.card ∧ (∀ p ∈ A, n ≤ p.2.length) ∧
        (∑ p ∈ A, g (ω p.1 p.2)) ≤ (A.card : ℝ)*q/4}
  refine BranchProc.ProbabilityTheory.measure_adapted_badEvent_le_of_uniform P f bad _ ?_ ?_ ?_
  · intro A
    exact (RootIndexed.stepFiltration.le n) _ (hf A)
  · intro A
    have hb : @MeasurableSet _ (RootIndexed.stepFutureSpace (Root:=Root) (α:=α) (X:=X) n) (bad A) := by
      by_cases h : L ≤ A.card ∧ ∀ p ∈ A, n ≤ p.2.length
      · have heq : bad A = {ω | (∑ p ∈ A, g (ω p.1 p.2)) ≤ (A.card : ℝ)*q/4} := by
          ext ω
          change (L ≤ A.card ∧ (∀ p ∈ A, n ≤ p.2.length) ∧ _) ↔ _
          exact ⟨fun h => h.2.2, fun hr => ⟨h.1,h.2,hr⟩⟩
        rw [heq]
        let : MeasurableSpace (RootIndexed.StepField Root α X) := RootIndexed.stepFutureSpace n
        apply measurableSet_le
        · apply Finset.measurable_sum
          intro p hp
          apply hg.comp
          apply Measurable.of_comap_le
          change RootIndexed.stepCoordinateSpace (X:=X) p ≤ ⨆ q ∈ {q : Root × TreeNode α | n ≤ q.2.length}, RootIndexed.stepCoordinateSpace (X:=X) q
          exact le_iSup_of_le p (le_iSup_of_le (h.2 p hp) le_rfl)
        · exact measurable_const
      · have heq : bad A = ∅ := by
          ext ω; simp [bad]; tauto
        rw [heq]
        exact @MeasurableSet.empty _ (RootIndexed.stepFutureSpace (Root:=Root) (α:=α) (X:=X) n)
    exact ((RootIndexed.step_past_future_independent (Root:=Root) μ n).indepSet_of_measurableSet (hf A) hb).measure_inter_eq_mul
  · intro A
    by_cases h : L ≤ A.card ∧ ∀ p ∈ A, n ≤ p.2.length
    · have ha : 0 < A.card := hL.trans_le h.1
      obtain ⟨j,hj⟩ := Finset.card_pos.mp ha
      let coord : RootIndexed.TreeNode Root α → RootIndexed.StepField Root α X → Step α X :=
        fun p ω => ω p.1 p.2
      have hm (p : RootIndexed.TreeNode Root α) : Measurable (coord p) :=
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      have hp (p : RootIndexed.TreeNode Root α) : MeasurePreserving (coord p) P μ :=
        ⟨hm p,RootIndexed.stepFieldLaw_coordinate_marginal μ p.1 p.2⟩
      have hind : iIndepFun coord P := by
        apply (iIndepFun_iff_iIndep (fun _ : RootIndexed.TreeNode Root α =>
          (inferInstance : MeasurableSpace (Step α X))) coord P).2
        change iIndep (RootIndexed.stepCoordinateSpace (Root := Root) (α := α) (X := X)) P
        exact RootIndexed.stepFieldLaw_coordinates_independent (Root := Root) μ
      have hi (p) (_ : p ∈ A) : IdentDistrib (coord p) (coord j) P P :=
        ⟨(hm p).aemeasurable,(hm j).aemeasurable,(hp p).map_eq.trans (hp j).map_eq.symm⟩
      have hb := BranchProc.ProbabilityTheory.measure_iidEventCount_le_quarter_mean P coord A j hj E hE hm hind hi
      dsimp only at hb
      rw [(hp j).measure_preimage hE.nullMeasurableSet] at hb
      refine (measure_mono (μ:=P) (s:= bad A) (t := {ω | (∑ p ∈ A, g (ω p.1 p.2)) ≤ (A.card : ℝ)*q/4}) (fun ω hw => hw.2.2)).trans (hb.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hc : (L : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h.1
      have hq : 0 ≤ q := ENNReal.toReal_nonneg
      linarith [mul_le_mul_of_nonneg_right hc hq]
    · have heq : bad A = ∅ := by
        ext ω; simp [bad]; tauto
      rw [heq,measure_empty]
      exact zero_le


end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
