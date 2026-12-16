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
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Concentration for independent and past-adapted offspring coordinates

## Public declarations

* `measure_sum_coordinate_observable_le_rate`: Independent offspring coordinates satisfy the second-moment lower-tail bound b/(m(a-r)^2).
* `measure_adapted_eventCount_le_quarter_mean`: Past-adapted event counts have an exponential lower-tail bound.
* `measure_adapted_no_success`: with at least L fresh past-adapted trials and
  event probability p, the no-success event has probability at most exp(-Lp/4).
* `ae_eventually_adapted_success`: if n ≤ L_n p_n/4 eventually and a.s.
  enough fresh trials are available, a successful event occurs eventually a.s.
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


/-- Fresh independent reproduction among a past-adapted finite set: the event
that no coordinate realizes a given measurable event has exponentially small probability. -/
theorem measure_adapted_no_success
    {Root α X : Type*} [Countable Root] [Countable α] [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (n L : ℕ) (hL : 0 < L)
    (f : RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (hf : ∀ A, @MeasurableSet _ (RootIndexed.stepGenerationSpace (Root:=Root) (α:=α) (X:=X) n)
      {ω | f ω = A})
    (E : Set (Step α X)) (hE : MeasurableSet E) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | L ≤ (f ω).card ∧ (∀ p ∈ f ω, n ≤ p.2.length) ∧
        (∀ p ∈ f ω, ω p.1 p.2 ∉ E)} ≤
      ENNReal.ofReal (Real.exp (-((L : ℝ)*(μ E).toReal/4))) := by
  refine (measure_mono (μ := RootIndexed.stepFieldLaw (Root := Root) μ)
    (t := {ω | L ≤ (f ω).card ∧ (∀ p ∈ f ω, n ≤ p.2.length) ∧
      (∑ p ∈ f ω, E.indicator (fun _ => (1 : ℝ)) (ω p.1 p.2)) ≤
        ((f ω).card : ℝ)*(μ E).toReal/4}) ?_).trans
    (measure_adapted_eventCount_le_quarter_mean μ n L hL f hf E hE)
  intro ω h
  refine ⟨h.1, h.2.1, ?_⟩
  rw [Finset.sum_eq_zero (fun p hp => Set.indicator_of_notMem (h.2.2 p hp) _)]
  positivity
/-- If there are enough past-adapted fresh trials, and the product of the
number of trials and their success probability grows at least linearly, a
success eventually occurs at every horizon almost surely. -/
theorem ae_eventually_adapted_success
    {Root α X : Type*} [Countable Root] [Countable α] [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (k L : ℕ → ℕ)
    (f : ℕ → RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (hf : ∀ n A, @MeasurableSet _ (RootIndexed.stepGenerationSpace (Root:=Root) (α:=α) (X:=X) (k n))
      {ω | f n ω = A})
    (E : ℕ → Set (Step α X)) (hE : ∀ n, MeasurableSet (E n))
    (hgrowth : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ (L n:ℝ)*(μ (E n)).toReal/4)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hcard : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=Root) μ), ∀ᶠ n in atTop,
      L n ≤ (f n ω).card ∧ (∀ p ∈ f n ω, k n ≤ p.2.length)) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=Root) μ), ∀ᶠ n in atTop,
      ∃ p ∈ f n ω, ω p.1 p.2 ∈ E n := by
  let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
  let B := fun n : ℕ => {ω : RootIndexed.StepField Root α X |
    L n ≤ (f n ω).card ∧ (∀ p ∈ f n ω, k n ≤ p.2.length) ∧
      (∀ p ∈ f n ω, ω p.1 p.2 ∉ E n)}
  have hs : Summable (fun n => (Q (B n)).toReal) := by
    apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
    filter_upwards [hgrowth, hL] with n hn hpos
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (-((L n:ℝ)*(μ (E n)).toReal/4)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (measure_adapted_no_success μ (k n) (L n) hpos (f n) (hf n) (E n) (hE n))
      _ = Real.exp (-((L n:ℝ)*(μ (E n)).toReal/4)) := ENNReal.toReal_ofReal (by positivity)
      _ ≤ Real.exp (-(n:ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hn)
  have hfinite : (∑' n, Q (B n)) ≠ ∞ := by
    convert hs.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := B n)).symm
  filter_upwards [ae_eventually_notMem hfinite, hcard] with ω hω hc
  filter_upwards [hω, hc] with n hn hnc
  by_contra h
  exact hn ⟨hnc.1, hnc.2, fun p hp hpe => h ⟨p,hp,hpe⟩⟩

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
