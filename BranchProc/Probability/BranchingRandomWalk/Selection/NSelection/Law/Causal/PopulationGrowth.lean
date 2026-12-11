/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.GrowthConcentration
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.PredictableAddress
public import BranchProc.Probability.BranchingProcess.Offspring.Count
public import BranchProc.Combinatorics.BranchingWalk.Step.Selection.Slot
public import BranchProc.Combinatorics.UlamHarris.Order
public import Mathlib.Probability.StrongLaw
public import BranchProc.Analysis.Asymptotics.Power.CriticalRateCapacity
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.TerminalEnvelope
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Almost-sure population growth with variable capacity

Nonempty reproduction prevents extinction. A predictable representative of
each generation supplies an IID splitting sequence: hence, when capacity
eventually dominates the generation index, the selected population grows at
least linearly almost surely. Conditional exponential concentration for
all selected parents then strengthens this to eventual multiplicative growth
clipped by the capacity, without moment conditions on the total child count.

* `roots_card_le_selectedPopulationTotalizedWithCapacity_of_nonempty_offspring`:
  initial particle count is a lower bound at every generation if all capacities
  dominate it and each parent has a surviving child.
* `ae_eventually_selectedPopulation_success_of_rootCount`: if n ≤ L_n p_n/4
  eventually for the initial root count L_n and a measurable offspring event
  with probability p_n, some selected parent realizes that event eventually a.s.
* `ae_eventually_selectedPopulation_success_of_polynomial_tail`: the preceding
  conclusion holds for cubic-scale exponential root counts and polynomial
  lower bounds on the event probability.
* `ae_eventually_terminal_extreme_of_polynomial_tail`: a sufficiently large
  fresh displacement survives a terminal step whose capacity retains every
  child, yielding a selected position greater than `b * n^(1/3)` eventually a.s.
* `ae_terminal_extreme_unbounded_of_polynomial_tail`: under those hypotheses
  for every integer threshold, the terminal maximum exceeds every real
  multiple of the cubic scale eventually a.s.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open BranchProc.Asymptotics
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open scoped Classical ENNReal Topology

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed

noncomputable local instance : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ

/-- A chosen parent that splits yields one additional surviving slot, unless
selection clips the count at the next capacity. -/
theorem selectedPopulation_card_succ_ge_min_card_add_split
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ) (field : StepField ℕ ℕ ℝ)
    (n : ℕ) (p : RootIndexed.TreeNode ℕ ℕ)
    (hp : p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n field)
    (hlf : ∀ q : RootIndexed.TreeNode ℕ ℕ, (field q.1 q.2).IsLeftLocallyFinite)
    (hne : ∀ q : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (field q.1 q.2).childCount) :
    let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n field
    min (capacity (n+1)) (S.card + if 2 ≤ (field p.1 p.2).childCount then 1 else 0) ≤
      (selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) field).card := by
  classical
  dsimp only
  let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n field
  let δ := fun q : RootIndexed.TreeNode ℕ ℕ => if q=p ∧ 2 ≤ (field p.1 p.2).childCount then (1:ℕ) else 0
  let R := fun q => Step.FiniteSelection.firstNBySlotOrder (α:=ℕ) (X:=ℝ) (1+δ q)
  let slots := fun q : RootIndexed.TreeNode ℕ ℕ => R q (field q.1 q.2)
  have hslotCard (q : RootIndexed.TreeNode ℕ ℕ) : (slots q).card = 1+δ q := by
    apply Step.FiniteSelection.card_firstNBySlotOrder_eq_of_le_childCount
    by_cases hq : q=p ∧ 2 ≤ (field p.1 p.2).childCount
    · obtain ⟨rfl,h⟩ := hq
      simp only [δ,true_and,eq_self,h]
      exact h
    · simpa only [δ,ite_eq_right hq,add_zero,Nat.cast_one] using hne q
  have hsum : ∑ q ∈ S, (slots q).card = S.card + if 2 ≤ (field p.1 p.2).childCount then 1 else 0 := by
    simp_rw [hslotCard]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
    congr 1
    by_cases h : 2 ≤ (field p.1 p.2).childCount
    · simp only [δ,h,and_true,ite_true]
      rw [Finset.sum_ite_eq' S p]
      have hpS : p ∈ S := hp
      simp [hpS]
    · simp [δ,h]
  have hg := selectedPopulationTotalizedWithCapacity_card_succ_ge_min_slotCount capacity roots initial field n slots
    (selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n field)
    (fun q _ => hlf q) (fun q _ i hi => (R q).subset_support _ i hi)
  change min _ (∑ q ∈ S, (slots q).card) ≤ _ at hg
  rwa [hsum] at hg



/-- If capacity eventually dominates the generation index, additive binary
growth cannot clip the cumulative increase after that time. -/
theorem sum_split_range_sub_le_of_truncated_growth
    (C cap I : ℕ → ℕ) (N : ℕ)
    (hI : ∀ n, I n ≤ 1)
    (hcap : ∀ n ≥ N, n ≤ cap n)
    (hstep : ∀ n, min (cap (n+1)) (C n + I n) ≤ C (n+1)) :
    ∀ n ≥ N, (∑ k ∈ Finset.range n, I k) ≤ C n + ∑ k ∈ Finset.range N, I k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have hsum : (∑ k ∈ Finset.range (n+1), I k) ≤ n+1 := by
      calc
        _ ≤ ∑ k ∈ Finset.range (n+1), 1 := Finset.sum_le_sum fun k hk => hI k
        _ = _ := by simp
    have hboth : (∑ k ∈ Finset.range (n+1), I k) ≤
        min (cap (n+1)) (C n + I n) + ∑ k ∈ Finset.range N, I k := by
      have hc := hcap (n+1) (by omega)
      rw [Finset.sum_range_succ] at hsum ⊢
      omega
    exact hboth.trans (Nat.add_le_add_right (hstep n) _)



/-- A predictable representative from each generation, with a same-depth
fallback on the empty population. -/
noncomputable def chosenSelectedAddress (capacity : ℕ → ℕ) (roots : Finset ℕ)
    (initial : ℕ → ℝ) (n : ℕ) (ω : StepField ℕ ℕ ℝ) : RootIndexed.TreeNode ℕ ℕ :=
  let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω
  if h : S.Nonempty then S.min' h else (0, List.replicate n 0)

theorem chosenSelectedAddress_mem (capacity : ℕ → ℕ) (roots : Finset ℕ)
    (initial : ℕ → ℝ) (n : ℕ) (ω : StepField ℕ ℕ ℝ)
    (h : (selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).Nonempty) :
    chosenSelectedAddress capacity roots initial n ω ∈
      selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω := by
  unfold chosenSelectedAddress
  dsimp only
  rw [dite_eq_left h]
  exact Finset.min'_mem _ _

theorem chosenSelectedAddress_depth (capacity : ℕ → ℕ) (roots : Finset ℕ)
    (initial : ℕ → ℝ) (n : ℕ) (ω : StepField ℕ ℕ ℝ) :
    (chosenSelectedAddress capacity roots initial n ω).2.length = n := by
  by_cases h : (selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).Nonempty
  · exact selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n ω _
      (chosenSelectedAddress_mem capacity roots initial n ω h)
  · simp [chosenSelectedAddress, h]

theorem chosenSelectedAddress_adapted (capacity : ℕ → ℕ) (roots : Finset ℕ)
    (initial : ℕ → ℝ) (n : ℕ) :
    Measurable[RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := ℝ) n]
      (chosenSelectedAddress capacity roots initial n) := by
  let g (S : Finset (RootIndexed.TreeNode ℕ ℕ)) : RootIndexed.TreeNode ℕ ℕ :=
    if h : S.Nonempty then S.min' h else (0, List.replicate n 0)
  have hg : Measurable g := measurable_of_countable _
  exact hg.comp (selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n)

theorem iIndepFun_chosenSelectedSteps (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ) :
    let Y := fun n ω => ω (chosenSelectedAddress capacity roots initial n ω).1
      (chosenSelectedAddress capacity roots initial n ω).2
    iIndepFun Y (RootIndexed.stepFieldLaw (Root := ℕ) μ) ∧
      ∀ n, (RootIndexed.stepFieldLaw (Root := ℕ) μ).map (Y n) = μ := by
  exact RootIndexed.iIndepFun_predictable_generation_steps μ
    (chosenSelectedAddress capacity roots initial)
    (fun n p => chosenSelectedAddress_adapted capacity roots initial n (measurableSet_singleton p))
    (chosenSelectedAddress_depth capacity roots initial)



theorem ae_eventually_selectedPopulation_card_ge_linear
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ)
    (hroots : roots.Nonempty) (hcap : ∀ n, 0 < capacity n)
    (hlarge : ∀ᶠ n in atTop, n ≤ capacity n)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount)
    (hsplit : 0 < μ {ξ | 2 ≤ ξ.childCount}) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ᶠ n : ℕ in atTop, ((n : ℝ) * (μ {ξ | 2 ≤ ξ.childCount}).toReal / 4) ≤
        ((selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).card : ℝ) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let E : Set (Step ℕ ℝ) := {ξ | 2 ≤ ξ.childCount}
  let q : ℝ := (μ E).toReal
  let Y := fun n (ω : StepField ℕ ℕ ℝ) => ω (chosenSelectedAddress capacity roots initial n ω).1
    (chosenSelectedAddress capacity roots initial n ω).2
  let I := fun n ω => E.indicator (fun _ => (1 : ℝ)) (Y n ω)
  have hE : MeasurableSet E := BranchProc.ProbabilityTheory.BranchingProcess.Offspring.measurableSet_offspringSplitSet
  have hq : 0 < q := ENNReal.toReal_pos hsplit.ne' (measure_ne_top μ E)
  have hIID := iIndepFun_chosenSelectedSteps μ capacity roots initial
  change iIndepFun Y P ∧ (∀ n, P.map (Y n) = μ) at hIID
  have hY (n : ℕ) : Measurable (Y n) := by
    apply (RootIndexed.selectedStep_measurable
      (chosenSelectedAddress capacity roots initial n)
      (fun p => (RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := ℝ)).mono (Nat.le_succ n) _
        (chosenSelectedAddress_adapted capacity roots initial n (measurableSet_singleton p)))
      (fun ω => by rw [chosenSelectedAddress_depth]; exact Nat.lt_succ_self n)
      (Set.to_countable _)).mono
    · exact RootIndexed.stepFiltration.le (n+1)
    · exact le_rfl
  have hIm (n : ℕ) : Measurable (I n) :=
    (measurable_const.indicator hE).comp (hY n)
  have hIi : iIndepFun I P := hIID.1.comp (fun _ => E.indicator (fun _ => (1 : ℝ))) (fun _ => measurable_const.indicator hE)
  have hIdent (n : ℕ) : IdentDistrib (Y n) (Y 0) P P :=
    ⟨(hY n).aemeasurable,(hY 0).aemeasurable,(hIID.2 n).trans (hIID.2 0).symm⟩
  have hIdentI (n : ℕ) : IdentDistrib (I n) (I 0) P P :=
    (hIdent n).comp (measurable_const.indicator hE)
  have hint : Integrable (I 0) P := by
    apply Integrable.of_bound (hIm 0).aestronglyMeasurable 1
    exact ae_of_all _ fun ω => by by_cases h : Y 0 ω ∈ E <;> simp [I,h]
  have hmean : (∫ ω, I 0 ω ∂P) = q := by
    change (∫ ω, E.indicator (fun _ => (1 : ℝ)) (Y 0 ω) ∂P) = q
    rw [← integral_map (hY 0).aemeasurable (measurable_const.indicator hE).aestronglyMeasurable, hIID.2 0]
    simp [integral_indicator_const _ hE, q, Measure.real]
  have hs := strong_law_ae_real I hint (fun i j hij => hIi.indepFun hij) hIdentI
  rw [hmean] at hs
  filter_upwards [hlf,hne,hs] with ω hf hc hw
  let C := fun n => (selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).card
  let J := fun n => if Y n ω ∈ E then (1:ℕ) else 0
  have hJ (n : ℕ) : J n ≤ 1 := by simp [J]; split <;> omega
  have hpop (n : ℕ) : (selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨r,hr⟩ := hroots
      exact ⟨(r,[]), mem_initialPopulation_iff.mpr ⟨r,hr,rfl⟩⟩
    | succ n ih =>
      apply Finset.card_pos.mp
      have h := selectedPopulation_card_succ_ge_min_card_add_split capacity roots initial ω n _
        (chosenSelectedAddress_mem capacity roots initial n ω ih) hf hc
      have hp := Finset.card_pos.mpr ih
      have hmin : 0 < min (capacity (n+1)) (C n + J n) :=
        lt_min (hcap _) (by change 0 < C n + J n; dsimp [C]; omega)
      exact hmin.trans_le h
  have hstep (n : ℕ) : min (capacity (n+1)) (C n + J n) ≤ C (n+1) :=
    selectedPopulation_card_succ_ge_min_card_add_split capacity roots initial ω n _
      (chosenSelectedAddress_mem capacity roots initial n ω (hpop n)) hf hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlarge
  have hsum := sum_split_range_sub_le_of_truncated_growth C capacity J N hJ hN hstep
  have hw' : Tendsto (fun n => (∑ k ∈ Finset.range n, I k ω)/(n:ℝ)) atTop (𝓝 q) := by
    simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using hw
  have hw'' : ∀ᶠ n in atTop, q/2 < (∑ k ∈ Finset.range n, I k ω)/(n:ℝ) :=
    (tendsto_order.1 hw').1 _ (by linarith)
  have hnat : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Finset.range N, J k : ℝ) ≤ (n:ℝ)*q/4 := by
    have h := tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < q/4 by positivity)
    simpa [mul_div_assoc] using h.eventually_ge_atTop (∑ k ∈ Finset.range N, J k : ℝ)
  filter_upwards [hw'',hnat,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hgood hcut hn hp
  have hcast (k : ℕ) : I k ω = J k := by by_cases he : Y k ω ∈ E <;> simp [I,J,he]
  simp_rw [hcast] at hgood
  have hsumR : (∑ k ∈ Finset.range n, (J k : ℝ)) ≤ (C n : ℝ) + ∑ k ∈ Finset.range N, (J k : ℝ) := by exact_mod_cast hsum n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hp
  have hl := (lt_div_iff₀ hnR).mp hgood
  change (n:ℝ)*q/4 ≤ (C n:ℝ)
  nlinarith


/-- The actual selected population grows by at least its number of splitting
parents, up to the next capacity; subsets of two slots suffice. -/
theorem selectedPopulation_card_succ_ge_min_card_add_splitCount
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ)
    (ω : StepField ℕ ℕ ℝ) (n : ℕ)
    (hlf : ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount) :
    let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω
    min (capacity (n+1)) (S.card + ∑ p ∈ S, if 2 ≤ (ω p.1 p.2).childCount then 1 else 0) ≤
      (selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) ω).card := by
  classical
  dsimp only
  let S := selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω
  let I := fun p : RootIndexed.TreeNode ℕ ℕ => if 2 ≤ (ω p.1 p.2).childCount then (1:ℕ) else 0
  let R := fun p => Step.FiniteSelection.firstNBySlotOrder (α:=ℕ) (X:=ℝ) (1+I p)
  let slots := fun p : RootIndexed.TreeNode ℕ ℕ => R p (ω p.1 p.2)
  have hslot (p : RootIndexed.TreeNode ℕ ℕ) : (slots p).card = 1+I p := by
    apply Step.FiniteSelection.card_firstNBySlotOrder_eq_of_le_childCount
    by_cases h : 2 ≤ (ω p.1 p.2).childCount
    · simp [I,h]
    · simpa [I,h] using hne p
  have hsum : ∑ p ∈ S, (slots p).card = S.card + ∑ p ∈ S, I p := by
    simp_rw [hslot,Finset.sum_add_distrib]
    simp
  have hg := selectedPopulationTotalizedWithCapacity_card_succ_ge_min_slotCount capacity roots initial ω n slots
    (selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n ω)
    (fun p _ => hlf p) (fun p _ i hi => (R p).subset_support _ i hi)
  change min _ (∑ p ∈ S, (slots p).card) ≤ _ at hg
  rw [hsum] at hg
  exact hg

theorem measure_selectedPopulation_succ_growthFailure_exponential
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ)
    (n L : ℕ) (hL : 0 < L)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount) :
    let q : ℝ := (μ {ξ | 2 ≤ ξ.childCount}).toReal
    let P := RootIndexed.stepFieldLaw (Root := ℕ) μ
    let f (k : ℕ) := selectedPopulationTotalizedWithCapacity (α := ℕ) capacity roots initial id id k
    P {ω | L ≤ (f n ω).card ∧
      ((f (n+1) ω).card : ℝ) < min (capacity (n+1) : ℝ) ((1+q/4) * (f n ω).card)} ≤
      ENNReal.ofReal (Real.exp (-((L : ℝ)*q/4))) := by
  classical
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let f (k : ℕ) := selectedPopulationTotalizedWithCapacity (α := ℕ) capacity roots initial id id k
  let E : Set (Step ℕ ℝ) := {ξ | 2 ≤ ξ.childCount}
  let q := (μ E).toReal
  have hE : MeasurableSet E :=
    BranchProc.ProbabilityTheory.BranchingProcess.Offspring.measurableSet_offspringSplitSet
  have hf (A : Finset (RootIndexed.TreeNode ℕ ℕ)) :
      MeasurableSet[RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := ℝ) n]
        {ω | f n ω = A} :=
    selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n
      (measurableSet_singleton A)
  refine (measure_mono_ae (μ:=P) ?_).trans
    (measure_adapted_eventCount_le_quarter_mean μ n L hL (f n) hf E hE)
  filter_upwards [hlf,hne] with ω hlfω hneω hω
  have hd (p) (hp : p ∈ f n ω) : p.2.length = n :=
    selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n ω p hp
  refine ⟨hω.1,fun p hp => (hd p hp).symm.le,?_⟩
  have hg := selectedPopulation_card_succ_ge_min_card_add_splitCount capacity roots initial ω n hlfω hneω
  have hcast (p : RootIndexed.TreeNode ℕ ℕ) : (if 2 ≤ (ω p.1 p.2).childCount then (1:ℝ) else 0) =
      E.indicator (fun _ => (1:ℝ)) (ω p.1 p.2) := by
    by_cases he : 2 ≤ (ω p.1 p.2).childCount <;> simp [E,he]
  have hgR : min (capacity (n+1) : ℝ) (((f n ω).card : ℝ) +
      ∑ p ∈ f n ω, E.indicator (fun _ => (1:ℝ)) (ω p.1 p.2)) ≤ ((f (n+1) ω).card : ℝ) := by
    dsimp only at hg
    have hg' := Nat.cast_le (α := ℝ).mpr hg
    push_cast at hg'
    simpa only [hcast,f] using hg'
  have hb : ((f (n+1) ω).card : ℝ) < min (capacity (n+1) : ℝ) ((1+q/4) * (f n ω).card) := hω.2
  by_contra! hc
  have hle : (1+q/4) * (f n ω).card ≤ ((f n ω).card : ℝ) +
      ∑ p ∈ f n ω, E.indicator (fun _ => (1:ℝ)) (ω p.1 p.2) := by nlinarith
  exact (not_lt_of_ge ((min_le_min le_rfl hle).trans hgR)) hb


theorem ae_eventually_selectedPopulation_succ_growth
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ)
    (hroots : roots.Nonempty) (hcap : ∀ n, 0 < capacity n)
    (hlarge : ∀ᶠ n in atTop, n ≤ capacity n)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount)
    (hsplit : 0 < μ {ξ | 2 ≤ ξ.childCount}) :
    let q : ℝ := (μ {ξ | 2 ≤ ξ.childCount}).toReal
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ᶠ n : ℕ in atTop,
      min (capacity (n+1) : ℝ) ((1+q/4) *
        ((selectedPopulationTotalizedWithCapacity capacity roots initial id id n ω).card : ℝ)) ≤
      ((selectedPopulationTotalizedWithCapacity capacity roots initial id id (n+1) ω).card : ℝ) := by
  classical
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let q : ℝ := (μ {ξ | 2 ≤ ξ.childCount}).toReal
  have hq : 0 < q := ENNReal.toReal_pos hsplit.ne' (measure_ne_top _ _)
  let f (n : ℕ) := selectedPopulationTotalizedWithCapacity (α:=ℕ) capacity roots initial id id n
  let L (n : ℕ) := ⌊(n:ℝ)*q/4⌋₊
  let E (n : ℕ) := {ω | L n ≤ (f n ω).card ∧
      ((f (n+1) ω).card : ℝ) < min (capacity (n+1) : ℝ) ((1+q/4) * (f n ω).card)}
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*q/4) atTop atTop := by
    simpa [mul_div_assoc] using tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < q/4 by positivity)
  have hlargeL : ∀ᶠ n : ℕ in atTop, 2 ≤ (n:ℝ)*q/4 := ht.eventually_ge_atTop 2
  have hL (n : ℕ) (hn : 2 ≤ (n:ℝ)*q/4) : 0 < L n := by
    dsimp [L]
    exact Nat.floor_pos.mpr (by linarith)
  have hb (n : ℕ) (hn : 2 ≤ (n:ℝ)*q/4) : ((n:ℝ)*q/8) ≤ (L n : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((n:ℝ)*q/4)
    dsimp [L]
    linarith
  have hs : Summable (fun n => P.real (E n)) := by
    apply (Real.summable_exp_nat_mul_iff.mpr (show -(q*q/32) < 0 by nlinarith)).of_norm_bounded_eventually_nat
    filter_upwards [hlargeL] with n hn
    have hmeasure := measure_selectedPopulation_succ_growthFailure_exponential μ capacity roots initial n (L n) (hL n hn) hlf hne
    dsimp only at hmeasure
    rw [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg)]
    calc
      P.real (E n) ≤ Real.exp (-((L n:ℝ)*q/4)) := by
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
        simpa [E, f, q, Measure.real, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hh
      _ ≤ Real.exp ((n:ℝ)* -(q*q/32)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right (hb n hn) hq.le]
  have hs' : (∑' n, P (E n)) ≠ ∞ := by
    convert hs.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := P) (s := E n)).symm
  have hlin := ae_eventually_selectedPopulation_card_ge_linear μ capacity roots initial hroots hcap hlarge hlf hne hsplit
  filter_upwards [hlin,ae_eventually_notMem hs'] with ω hw hbad
  filter_upwards [hw,hbad] with n hlargeω hbadω
  have hLω : L n ≤ (f n ω).card := by
    dsimp [L]
    exact Nat.floor_le_of_le (by simpa [q,f] using hlargeω)
  exact le_of_not_gt fun hfail => hbadω ⟨hLω,hfail⟩


/-- The actual one-root critical-rate population fills its rounded capacity
eventually almost surely under nonextinction and supercriticality. -/
theorem ae_eventually_selectedPopulation_criticalRate_capacity
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 < a)
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hnonempty : μ nonemptySupport = 1)
    (hsuper : 1 < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ),
      ∀ᶠ n : ℕ in atTop,
      (selectedPopulationTotalizedWithCapacity (criticalRateCapacity a) {0}
        (fun _ => (0 : ℝ)) id id n ω).card = criticalRateCapacity a n := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let C := criticalRateCapacity a
  let q : ℝ := (μ {ξ | 2 ≤ ξ.childCount}).toReal
  have hsplit : 0 < μ {ξ | 2 ≤ ξ.childCount} :=
    BranchProc.ProbabilityTheory.BranchingProcess.Offspring.measure_pos_childCount_ge_two_of_expectedChildCount_gt_one μ hsuper
  have hq : 0 < q := ENNReal.toReal_pos hsplit.ne' (measure_ne_top _ _)
  have hC (n : ℕ) : 0 < C n := criticalRateCapacity_pos a ha.le n
  have hlarg := eventually_nat_le_criticalRateCapacity a ha
  have hfiniteμ : μ {ξ | ξ.IsLeftLocallyFinite} = 1 :=
    by simpa using (ae_mem_iff_measure_eq (Step.measurableSet_isLeftLocallyFinite (ι := ℕ)).nullMeasurableSet).mp hfinite
  have hf := RootIndexed.stepFieldLaw_ae_all_of_measure_one (Root := ℕ)
    (Step.measurableSet_isLeftLocallyFinite (ι := ℕ)) μ hfiniteμ
  have he := RootIndexed.stepFieldLaw_ae_all_of_measure_one (Root := ℕ)
    nonemptySupport_measurable μ hnonempty
  have hlf : ∀ᵐ ω ∂P, ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite := by
    filter_upwards [hf] with ω h p
    exact h p.1 p.2
  have hne : ∀ᵐ ω ∂P, ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount := by
    filter_upwards [he] with ω h p
    exact Set.one_le_encard_iff_nonempty.mpr (h p.1 p.2)
  have hg := ae_eventually_selectedPopulation_succ_growth μ C {0} (fun _ => 0)
    (Finset.singleton_nonempty _) hC hlarg hlf hne hsplit
  have hlin := ae_eventually_selectedPopulation_card_ge_linear μ C {0} (fun _ => 0)
    (Finset.singleton_nonempty _) hC hlarg hlf hne hsplit
  filter_upwards [hg,hlin] with ω hω hlinω
  let L n := (selectedPopulationTotalizedWithCapacity C ({0}:Finset ℕ)
        (fun _ => (0:ℝ)) id id n ω).card
  have hLpos : ∀ᶠ n : ℕ in atTop, 0 < (L n:ℝ) := by
    filter_upwards [hlinω,eventually_gt_atTop (0:ℕ)] with n hn hnpos
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hnpos
    exact (show 0 < (n:ℝ)*q/4 by positivity).trans_le hn
  have hfill := eventually_capacity_le_of_truncatedGrowth (1+q/4) (1+q/8)
    (by positivity) (by linarith) (fun n => (C n:ℝ)) (fun n => (L n:ℝ))
    (fun _ => by positivity) hLpos hω
    (eventually_criticalRateCapacity_succ_le a (1+q/8) ha (by linarith))
  filter_upwards [hfill] with n hn
  have hupper : L n ≤ C n := selectedPopulationTotalizedWithCapacity_card_le C {0} (fun _ => 0)
      id id (by simp [C,criticalRateCapacity]) n ω
  exact Nat.le_antisymm hupper (by exact_mod_cast hn)


/-- A uniformly positive number of children and capacities above the initial
population keep at least the initial number of selected particles at all times. -/
theorem roots_card_le_selectedPopulationTotalizedWithCapacity_of_nonempty_offspring
    (capacity : ℕ → ℕ) (roots : Finset ℕ) (initial : ℕ → ℝ) (field : StepField ℕ ℕ ℝ)
    (hcap : ∀ k, roots.card ≤ capacity k)
    (hlf : ∀ q : RootIndexed.TreeNode ℕ ℕ, (field q.1 q.2).IsLeftLocallyFinite)
    (hne : ∀ q : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (field q.1 q.2).childCount) :
    ∀ k, roots.card ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id k field).card := by
  intro k
  induction k with
  | zero => simp [selectedPopulationTotalizedWithCapacity, initialPopulation_card]
  | succ k ih =>
    by_cases hzero : roots.card = 0
    · simp [hzero]
    · have hpositive : 0 < (selectedPopulationTotalizedWithCapacity capacity roots initial id id k field).card := by omega
      obtain ⟨p,hp⟩ := Finset.card_pos.mp hpositive
      have h := selectedPopulation_card_succ_ge_min_card_add_split capacity roots initial field k p hp hlf hne
      dsimp only at h
      exact (le_min (hcap (k+1)) (by omega)).trans h

/-- A rare measurable offspring event appears among the actual selected parent
populations at every sufficiently large horizon, if the initial root count
and all capacities ensure many independent fresh trials. -/
theorem ae_eventually_selectedPopulation_success_of_rootCount
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ → ℕ) (roots : ℕ → Finset ℕ)
    (initial : ℕ → ℝ) (k : ℕ → ℕ)
    (E : ℕ → Set (Step ℕ ℝ)) (hE : ∀ n, MeasurableSet (E n))
    (hcap : ∀ n j, (roots n).card ≤ capacity n j)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount)
    (hgrowth : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ ((roots n).card:ℝ)*(μ (E n)).toReal/4)
    (hroots : ∀ᶠ n in atTop, 0 < (roots n).card) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ), ∀ᶠ n in atTop,
      ∃ p ∈ selectedPopulationTotalizedWithCapacity (capacity n) (roots n) initial id id (k n) ω,
        ω p.1 p.2 ∈ E n := by
  let f : ℕ → StepField ℕ ℕ ℝ → Finset (RootIndexed.TreeNode ℕ ℕ) := fun n ω => selectedPopulationTotalizedWithCapacity (capacity n) (roots n) initial id id (k n) ω
  apply ae_eventually_adapted_success μ k (fun n => (roots n).card) f ?_ E hE hgrowth hroots
  · filter_upwards [hlf, hne] with ω hl hn
    exact Filter.Eventually.of_forall fun n => ⟨
      roots_card_le_selectedPopulationTotalizedWithCapacity_of_nonempty_offspring
        (capacity n) (roots n) initial ω (hcap n) hl hn (k n),
      fun p hp => (selectedPopulationTotalizedWithCapacity_depth (capacity n) (roots n) initial id id (k n) ω p hp).ge⟩
  · intro n A
    exact (selectedPopulationTotalizedWithCapacity_adapted (capacity n) (roots n) initial id measurable_id id measurable_id (k n)) (measurableSet_singleton A)

/-- Exponentially many initial particles on the cubic scale suffice for
polynomially rare fresh offspring events to occur eventually at the chosen horizon. -/
theorem ae_eventually_selectedPopulation_success_of_polynomial_tail
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (a d r : ℝ) (ha : 0 < a) (hd : 0 < d)
    (capacity : ℕ → ℕ → ℕ) (initial : ℕ → ℝ) (k : ℕ → ℕ)
    (E : ℕ → Set (Step ℕ ℝ)) (hE : ∀ n, MeasurableSet (E n))
    (hcap : ∀ n j, criticalRateCapacity a n ≤ capacity n j)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount)
    (htail : ∀ᶠ n : ℕ in atTop, d / (n:ℝ)^r ≤ (μ (E n)).toReal) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ), ∀ᶠ n in atTop,
      ∃ p ∈ selectedPopulationTotalizedWithCapacity (capacity n) (Finset.range (criticalRateCapacity a n)) initial id id (k n) ω,
        ω p.1 p.2 ∈ E n := by
  have hp : ∀ᶠ n : ℕ in atTop, (d/4) / (n:ℝ)^r ≤ (μ (E n)).toReal/4 := by
    filter_upwards [htail] with n hn
    linarith [show (d/4)/(n:ℝ)^r = (d/(n:ℝ)^r)/4 by ring]
  have hg := eventually_le_count_mul_probability_of_cubic_exponential
    (criticalRateCapacity a) (fun n => (μ (E n)).toReal/4) a (1/2) (d/4) r ha
    (by norm_num) (by positivity) (eventually_half_exp_le_criticalRateCapacity a ha) hp
  apply ae_eventually_selectedPopulation_success_of_rootCount μ capacity (fun n => Finset.range (criticalRateCapacity a n)) initial k E hE
    (fun n j => by simpa using hcap n j) hlf hne
  · simpa [mul_div_assoc] using hg
  · filter_upwards [eventually_half_exp_le_criticalRateCapacity a ha] with n hn
    rw [Finset.card_range]
    have hpos : (0:ℝ) < (criticalRateCapacity a n:ℝ) := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast hpos


/-- If the terminal selection has enough slots for every child, a polynomially
rare sufficiently positive displacement produces a terminal selected particle
above any prescribed cubic-scale threshold eventually almost surely.

AI-assisted derivation and formalization (OpenAI Dot), using the existing
selected-population fresh-trial and exponential lower-tail bounds. -/
theorem ae_eventually_terminal_extreme_of_polynomial_tail
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (a A b d r : ℝ) (ha : 0 < a) (hA : a < A) (hd : 0 < d)
    (capacity : ℕ → ℕ → ℕ) (k : ℕ → ℕ) (K : ℕ)
    (E : ℕ → Set (Step ℕ ℝ)) (hE : ∀ n, MeasurableSet (E n))
    (hcap : ∀ n j, criticalRateCapacity a n ≤ capacity n j)
    (hterminal : ∀ᶠ n in atTop, capacity n (k n) * K ≤ capacity n (k n+1))
    (hslots : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, ∀ i, survive (ω p.1 p.2) i → i < K)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount)
    (htail : ∀ᶠ n : ℕ in atTop, d / (n:ℝ)^r ≤ (μ (E n)).toReal)
    (hdisplacement : ∀ n ξ, ξ ∈ E n → ∃ i x, ξ i = some x ∧ (A+b)*(n:ℝ)^(1/3:ℝ) ≤ x) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ), ∀ᶠ n in atTop,
      ∃ q ∈ selectedPopulationTotalizedWithCapacity (capacity n)
        (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ)) id id (k n+1) ω,
        b*(n:ℝ)^(1/3:ℝ) <
          observedPositionAtGeneration (fun _ : ℕ => (0:ℝ)) id id (k n+1) ω q := by
  have hcount : ∀ᶠ n : ℕ in atTop,
      (((Finset.range (criticalRateCapacity a n)).card) : ℝ) ≤ Real.exp (a*(n:ℝ)^(1/3:ℝ)) :=
    Filter.Eventually.of_forall fun n => by
      rw [Finset.card_range]
      exact Nat.floor_le (by positivity)
  have hparent := RootIndexed.ae_eventually_selectedPopulation_position_gt_neg_cubic
    (fun n => Finset.range (criticalRateCapacity a n)) capacity k μ hboundary a A hA hcount
  have hrare := ae_eventually_selectedPopulation_success_of_polynomial_tail
    μ a d r ha hd capacity (fun _ => (0:ℝ)) k E hE hcap hlf hne htail
  filter_upwards [hparent,hrare,hslots] with ω hpω hrω hsω
  filter_upwards [hpω,hrω,hterminal] with n hp hr ht
  obtain ⟨p,hpMem,hpRare⟩ := hr
  obtain ⟨i,x,hx,hxlarge⟩ := hdisplacement n _ hpRare
  have hi : survive (ω p.1 p.2) i := by simp [survive,hx]
  have hall := selectedPopulationTotalizedWithCapacity_succ_eq_children_of_boundedGrowth
    (capacity n) (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ))
    ω (k n) K (fun _ => Finset.range K)
    (by simpa using hcap n 0)
    (fun p _ i hi => Finset.mem_range.mpr (hsω p i hi))
    (fun _ _ => by simp)
    (by simpa [Nat.mul_comm] using ht)
  have hchild : RootIndexed.childAddress p i ∈ selectedPopulationTotalizedWithCapacity (capacity n)
      (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ)) id id (k n+1) ω := by
    change RootIndexed.childAddress p i ∈ (↑(selectedPopulationTotalizedWithCapacity (capacity n)
      (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ)) id id (k n+1) ω) : Set _)
    rw [hall]
    exact Combinatorics.Branching.Population.childAddress_mem_childrenAtGeneration (k n) _ ω p hpMem
      (selectedPopulationTotalizedWithCapacity_depth (capacity n) _ _ id id (k n) ω p hpMem) i hi
  have hdepth := selectedPopulationTotalizedWithCapacity_depth
    (capacity n) (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ)) id id (k n) ω p hpMem
  refine ⟨RootIndexed.childAddress p i,hchild,?_⟩
  have hpos : observedPositionAtGeneration (fun _ : ℕ => (0:ℝ)) id id (k n+1) ω
      (RootIndexed.childAddress p i) =
      observedPositionAtGeneration (fun _ : ℕ => (0:ℝ)) id id (k n) ω p + x := by
    have hdchild : (RootIndexed.childAddress p i).2.length = k n+1 := by
      simp [RootIndexed.childAddress,hdepth]
    simp only [observedPositionAtGeneration, positionAtGeneration, hdchild, hdepth, ↓reduceIte, id_eq]
    rw [show (RootIndexed.childAddress p i).1 = p.1 from rfl,
      show (RootIndexed.childAddress p i).2 = p.2 ++ [i] from rfl, position_append_singleton]
    simp [hx,value',Step.map]
  rw [hpos]
  have hpBound := hp p hpMem
  nlinarith

/-- The same tail mechanism for all integer thresholds implies that the terminal
selected maximum exceeds every fixed real multiple of the cubic scale
eventually almost surely. -/
theorem ae_terminal_extreme_unbounded_of_polynomial_tail
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (a A : ℝ) (ha : 0 < a) (hA : a < A)
    (capacity : ℕ → ℕ → ℕ) (k : ℕ → ℕ) (K : ℕ)
    (E : ℕ → ℕ → Set (Step ℕ ℝ)) (hE : ∀ m n, MeasurableSet (E m n))
    (hcap : ∀ n j, criticalRateCapacity a n ≤ capacity n j)
    (hterminal : ∀ᶠ n in atTop, capacity n (k n) * K ≤ capacity n (k n+1))
    (hslots : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, ∀ i, survive (ω p.1 p.2) i → i < K)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hne : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, 1 ≤ (ω p.1 p.2).childCount)
    (htail : ∀ m, ∃ d r : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      d / (n:ℝ)^r ≤ (μ (E m n)).toReal)
    (hdisplacement : ∀ m n ξ, ξ ∈ E m n →
      ∃ i x, ξ i = some x ∧ (A+(m:ℝ))*(n:ℝ)^(1/3:ℝ) ≤ x) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ), ∀ b : ℝ, ∀ᶠ n in atTop,
      ∃ q ∈ selectedPopulationTotalizedWithCapacity (capacity n)
        (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ)) id id (k n+1) ω,
        b*(n:ℝ)^(1/3:ℝ) <
          observedPositionAtGeneration (fun _ : ℕ => (0:ℝ)) id id (k n+1) ω q := by
  have hm (m : ℕ) : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ n in atTop, ∃ q ∈ selectedPopulationTotalizedWithCapacity (capacity n)
        (Finset.range (criticalRateCapacity a n)) (fun _ => (0:ℝ)) id id (k n+1) ω,
        (m:ℝ)*(n:ℝ)^(1/3:ℝ) <
          observedPositionAtGeneration (fun _ : ℕ => (0:ℝ)) id id (k n+1) ω q := by
    obtain ⟨d,r,hd,ht⟩ := htail m
    exact ae_eventually_terminal_extreme_of_polynomial_tail μ hboundary a A m d r ha hA hd
      capacity k K (E m) (hE m) hcap hterminal hslots hlf hne ht (hdisplacement m)
  filter_upwards [ae_all_iff.mpr hm] with ω hω
  intro b
  obtain ⟨m,hm⟩ := exists_nat_gt b
  filter_upwards [hω m] with n hn
  obtain ⟨q,hq,hpos⟩ := hn
  exact ⟨q,hq,(mul_le_mul_of_nonneg_right hm.le (Real.rpow_nonneg (by positivity) _)).trans_lt hpos⟩


end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
