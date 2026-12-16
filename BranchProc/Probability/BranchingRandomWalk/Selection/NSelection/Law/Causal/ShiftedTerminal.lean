/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.ThinnedPosition
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.Series

/-!
# Terminal fill and position control after a restricted intermediate start

## Public declarations

* `terminalRestrict`: Leave early steps unchanged and apply a finite-slot restriction starting at generation m.
* `terminalRestrict_measurable`: The terminal step restriction is measurable.
* `terminalRestrict_survive`: A surviving restricted slot survives in the raw step.
* `terminalRestrict_value'_eq`: The mark on each retained slot is unchanged.
* `terminalRestrictedSelectedPopulation_eq_at_start`: The terminal-restricted population equals the unrestricted one at the intermediate start.
* `terminalRestrictedSelectedPopulation_position_le`: From positions ≤ b at m, all retained positions at m+k are ≤ b+Mk.
* `measure_terminalRestrictedSelectedPopulation_succ_growth_failure`: After the intermediate start, truncated growth failure at size ≥ L has probability ≤ K²/(L(a-r)^2).
* `measure_terminalRestrictedSelectedPopulation_underfill_on`: Conditional on adequate intermediate size, terminal underfill probability on that event is ≤ kq.
* `exists_stageRestrictedSelectedPopulation_coupling_of_capacity_le`: A law-preserving coupling compares restricted selection with larger target capacities.
* `selectedPopulationTotalizedWithCapacity_eq_of_agree`: When capacities agree up to a generation, the selected populations there agree.
* `clipCapacity`: At the intermediate generation m clip capacity to at most L.
* `clipCapacity_le`: Clipped capacity never exceeds the original capacity.
* `selectedPopulation_clipCapacity_start`: At the intermediate generation clipping retains the first L existing particles, subject to availability.
* `measure_selectedPopulation_shifted_terminal_failure_le`: A shifted-start failure of either terminal fill or the position bound is controlled by the initial bad event and growth error.
* `measure_selectedPopulation_terminal_failure_le_of_threshold_count`: Terminal underfill or a position above b+Mk has probability bounded by the intermediate threshold shortfall plus kq.
* `summable_terminal_growth_failure_bound`: When L grows at least exponentially in n^(1/3) and k≤n, the terminal growth-error bounds are summable.
* `ae_eventually_terminal_control_of_summable_threshold_failure`: Under summable intermediate threshold failure and exponential backward-envelope hypotheses, eventually almost surely all terminal slots are filled and positions are bounded.

These estimates support a terminal-capacity repair to the recursive selection argument in B. Mallein,
*Branching random walk with selection at critical rate*, arXiv:1502.07390v3, Theorem 4.2,
pp. 25–26. They explicitly retain the backward capacity envelope rather than asserting terminal fill
under continuity alone.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open BranchProc
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators Classical
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open scoped Classical
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open scoped Classical
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open BranchProc.Combinatorics.Branching.Selection.Coupling

attribute [local instance 2000] orderedNodeDecidableEq

noncomputable def terminalRestrict (S : Step.FiniteSelection ℕ ℝ) (m j : ℕ)
    (ξ : Step ℕ ℝ) : Step ℕ ℝ :=
  if j < m then ξ else S.restrictStep ξ

theorem terminalRestrict_measurable (S : Step.FiniteSelection ℕ ℝ)
    (hS : Measurable S.select) (m j : ℕ) : Measurable (terminalRestrict S m j) := by
  by_cases h : j < m
  · have heq : terminalRestrict S m j = id := by funext ξ; simp [terminalRestrict,h]
    rw [heq]
    exact measurable_id
  · have heq : terminalRestrict S m j = S.restrictStep := by funext ξ; simp [terminalRestrict,h]
    rw [heq]
    exact S.restrictStep_measurable hS

theorem terminalRestrict_survive (S : Step.FiniteSelection ℕ ℝ) (m j : ℕ)
    (ξ : Step ℕ ℝ) (i : ℕ) (h : survive (terminalRestrict S m j ξ) i) : survive ξ i := by
  by_cases hj : j < m
  · simpa [terminalRestrict,hj] using h
  · simp only [terminalRestrict,hj,ite_false] at h
    exact S.mem_support _ ((S.restrictStep_survive_iff _ _).1 h)

theorem terminalRestrict_value'_eq (S : Step.FiniteSelection ℕ ℝ) (m j : ℕ)
    (ξ : Step ℕ ℝ) (i : ℕ) (h : survive (terminalRestrict S m j ξ) i) :
    value' (terminalRestrict S m j ξ) i = value' ξ i := by
  by_cases hj : j < m
  · simp [terminalRestrict,hj]
  · simp only [terminalRestrict,hj,ite_false] at h ⊢
    exact S.restrictStep_value'_eq ξ i h

theorem terminalRestrictedSelectedPopulation_eq_at_start
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ) (m : ℕ)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : RootIndexed.StepField Root ℕ ℝ) :
    selectedPopulationTotalizedWithCapacity capacity roots initial id id m
      (fun r u => terminalRestrict S m u.length (field r u)) =
    selectedPopulationTotalizedWithCapacity capacity roots initial id id m field := by
  apply RootIndexed.adapted_eq_of_agree_before m _
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id m)
  intro r u hu
  simp [terminalRestrict,hu]

theorem terminalRestrictedSelectedPopulation_position_le
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (S : Step.FiniteSelection ℕ ℝ) (m : ℕ)
    (M b : ℝ) (hS : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (field : RootIndexed.StepField Root ℕ ℝ)
    (hinit : ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id m field,
      RootIndexed.position initial id field p.1 p.2 ≤ b) :
    ∀ j : ℕ, ∀ p ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id (m+j)
      (fun r u => terminalRestrict S m u.length (field r u)),
        RootIndexed.position initial id (fun r u => terminalRestrict S m u.length (field r u)) p.1 p.2 ≤
          b + M*(j:ℝ) := by
  classical
  let β : RootIndexed.StepField Root ℕ ℝ := fun r u => terminalRestrict S m u.length (field r u)
  intro j
  induction j with
  | zero =>
    intro p hp
    simp only [Nat.add_zero] at hp
    have hp' := hp
    rw [terminalRestrictedSelectedPopulation_eq_at_start S m capacity roots initial field] at hp'
    rw [stageRestrictedSelectedPopulation_position_eq (terminalRestrict S m)
      (terminalRestrict_value'_eq S m) capacity roots initial field m p hp]
    simpa using hinit p hp'
  | succ j ih =>
    intro q hq
    change q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id (m+j+1) β at hq
    obtain ⟨p,hp,hpd,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff (m+j) _ β q).mp
        (selectedPopulationTotalizedWithCapacity_succ_subset capacity roots initial id id (m+j) β hq)
    have hh := ih p hp
    have hβ : β p.1 p.2 = S.restrictStep (field p.1 p.2) := by
      simp [β, terminalRestrict, hpd]
    rw [hβ] at hi
    have hslot := (S.restrictStep_survive_iff _ _).mp hi
    have hval := hS _ _ hslot
    rw [← S.restrictStep_value'_eq (field p.1 p.2) i hi] at hval
    change RootIndexed.position initial id β p.1 (p.2++[i]) ≤ b+M*(↑(j+1):ℝ)
    rw [RootIndexed.position_append_singleton, Step.map_id, hβ]
    push_cast
    linarith


theorem measure_terminalRestrictedSelectedPopulation_succ_growth_failure
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (m n L : ℕ) (hmn : m ≤ n) (hL : 0 < L) (rate : ℝ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ) :
    let f := fun j (ω : RootIndexed.StepField Root ℕ ℝ) =>
      selectedPopulationTotalizedWithCapacity capacity roots initial id id j
        (fun r u => terminalRestrict S m u.length (ω r u))
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | L ≤ (f n ω).card ∧ ((f (n+1) ω).card : ℝ) <
        min (capacity (n+1) : ℝ) (((f n ω).card : ℝ)*rate)} ≤
      ENNReal.ofReal ((K:ℝ)^2 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)) := by
  classical
  dsimp only
  let P := RootIndexed.stepFieldLaw (Root:=Root) μ
  let T (ω : RootIndexed.StepField Root ℕ ℝ) := fun r u => terminalRestrict S m u.length (ω r u)
  let f (j : ℕ) (ω : RootIndexed.StepField Root ℕ ℝ) :=
    selectedPopulationTotalizedWithCapacity capacity roots initial id id j (T ω)
  let g : Step ℕ ℝ → ℝ := fun ξ => (S ξ).card
  have hg : Measurable g := (measurable_of_countable (fun A : Finset ℕ => (A.card : ℝ))).comp hS
  have hb (ξ : Step ℕ ℝ) : g ξ ∈ Set.Icc (-(K:ℝ)) K := by
    constructor
    · change -(K:ℝ) ≤ ((S ξ).card : ℝ)
      exact (neg_nonpos.mpr (Nat.cast_nonneg K)).trans (Nat.cast_nonneg _)
    · change ((S ξ).card : ℝ) ≤ K
      exact_mod_cast hbound ξ
  have hLp : MemLp g 2 μ := memLp_of_bounded (ae_of_all _ hb) hg.aestronglyMeasurable 2
  have hsecond : (∫ ξ, (g ξ)^2 ∂μ) ≤ (K:ℝ)^2 := by
    calc
      _ ≤ ∫ _ : Step ℕ ℝ, (K:ℝ)^2 ∂μ := by
        apply integral_mono (hLp.integrable_sq) (integrable_const _)
        intro ξ
        have hsum : 0 ≤ (K:ℝ) + g ξ := by linarith [(hb ξ).1]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hb ξ).2) hsum]
      _ = _ := by simp
  have ht : @Measurable _ _
      (RootIndexed.stepFiltration (Root:=Root) (α:=ℕ) (X:=ℝ) n)
      (RootIndexed.stepFiltration (Root:=Root) (α:=ℕ) (X:=ℝ) n) T := by
    let _ : MeasurableSpace (RootIndexed.StepField Root ℕ ℝ) :=
      RootIndexed.stepFiltration (Root:=Root) (α:=ℕ) (X:=ℝ) n
    apply (RootIndexed.StepField.measurable_stepFiltration_iff_past n T).mpr
    refine measurable_pi_iff.mpr ?_
    intro q
    exact (terminalRestrict_measurable S hS m q.1.2.length).comp
      (RootIndexed.step_measurable (X:=ℝ) q.1.1 q.1.2 q.2)
  have hf (A : Finset (RootIndexed.TreeNode Root ℕ)) :
      @MeasurableSet _ (RootIndexed.stepGenerationSpace (Root:=Root) (α:=ℕ) (X:=ℝ) n)
        {ω | f n ω = A} :=
    ((selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id n).comp ht)
      (measurableSet_singleton A)
  refine (measure_mono (μ:=P) ?_).trans
    (measure_adapted_sum_coordinate_observable_le_rate μ n L hL (f n) hf g hg hLp
      _ ((K:ℝ)^2) rate hrate (sq_nonneg _) rfl hsecond)
  intro ω hω
  have hd (p) (hp : p ∈ f n ω) : p.2.length = n :=
    selectedPopulationTotalizedWithCapacity_depth capacity roots initial id id n (T ω) p hp
  have hstep (p) (hp : p ∈ f n ω) : T ω p.1 p.2 = S.restrictStep (ω p.1 p.2) := by
    simp [T,terminalRestrict,hd p hp,not_lt.mpr hmn]
  refine ⟨hω.1, fun p hp => (hd p hp).symm.le, ?_⟩
  have hgrowth := selectedPopulationTotalizedWithCapacity_card_succ_ge_min_slotCount
    capacity roots initial (T ω) n (fun p => S (ω p.1 p.2))
    hd (fun p hp => by rw [hstep p hp]; exact S.restrictStep_isLeftLocallyFinite _)
    (fun p hp i hi => by rw [hstep p hp]; exact (S.restrictStep_survive_iff _ _).2 hi)
  have hgrowthR : min (capacity (n+1) : ℝ) (∑ p ∈ f n ω, g (ω p.1 p.2)) ≤
      ((f (n+1) ω).card : ℝ) := by
    simp only [g,f]
    exact_mod_cast hgrowth
  have hfail : ((f (n+1) ω).card : ℝ) < min (capacity (n+1) : ℝ) (((f n ω).card : ℝ)*rate) := hω.2
  have hcontra := hgrowthR.trans_lt hfail
  by_contra! h
  exact (not_lt_of_ge (min_le_min le_rfl h.le)) hcontra


theorem measure_terminalRestrictedSelectedPopulation_underfill_on
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (m k L : ℕ) (hL : 0 < L) (rate : ℝ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ) (hr : 1 ≤ rate)
    (hcap : ∀ j ≤ k, L ≤ capacity (m+j))
    (E : Set (RootIndexed.StepField Root ℕ ℝ))
    (hinit : ∀ ω ∈ E, L ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id m ω).card)
    (hstart : (capacity (m+k) : ℝ) ≤ rate^k * L)
    (henvelope : ∀ j ≤ k, (capacity (m+k) : ℝ) ≤ rate^(k-j)*(capacity (m+j) : ℝ)) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      (E ∩ {ω | (selectedPopulationTotalizedWithCapacity capacity roots initial id id (m+k)
        (fun r u => terminalRestrict S m u.length (ω r u))).card < capacity (m+k)}) ≤
      (k : ℝ≥0∞) * ENNReal.ofReal ((K:ℝ)^2 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root:=Root) μ
  let f (j : ℕ) (ω : RootIndexed.StepField Root ℕ ℝ) :=
    selectedPopulationTotalizedWithCapacity capacity roots initial id id (m+j)
      (fun r u => terminalRestrict S m u.length (ω r u))
  let cnt (j : ℕ) (ω : RootIndexed.StepField Root ℕ ℝ) : ℝ := (f j ω).card
  have hzero (ω : RootIndexed.StepField Root ℕ ℝ) : f 0 ω =
      selectedPopulationTotalizedWithCapacity capacity roots initial id id m ω := by
    simpa only [f,Nat.add_zero] using terminalRestrictedSelectedPopulation_eq_at_start S m capacity roots initial ω
  have h0 (ω) (hω : ω ∈ E) : (L : ℝ) ≤ cnt 0 ω := by
    simp only [cnt,hzero]
    exact_mod_cast hinit ω hω
  have hstart' (ω) (hω : ω ∈ E) : (capacity (m+k) : ℝ) ≤ rate^k * cnt 0 ω :=
    hstart.trans (mul_le_mul_of_nonneg_left (h0 ω hω) (pow_nonneg (zero_le_one.trans hr) _))
  have hh := measure_terminalCapacity_failure_on_le P rate hr
    (fun j => (capacity (m+j) : ℝ)) cnt k (L : ℝ) (by positivity)
    (ENNReal.ofReal ((K:ℝ)^2 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)))
    (fun j hj => by exact_mod_cast hcap j hj) E h0 hstart' henvelope
    (fun j _ => by
      simpa only [cnt,f,Nat.cast_le,mul_comm rate,Nat.add_assoc] using
        measure_terminalRestrictedSelectedPopulation_succ_growth_failure μ S hS hbound
          capacity roots initial m (m+j) L (Nat.le_add_right m j) hL rate hrate)
  simpa only [cnt,f,Nat.cast_lt] using hh

theorem exists_stageRestrictedSelectedPopulation_coupling_of_capacity_le
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (F : ℕ → Step ℕ ℝ → Step ℕ ℝ) (hF : ∀ j, Measurable (F j))
    (hsurv : ∀ j ξ i, survive (F j ξ) i → survive ξ i)
    (hval : ∀ j ξ i, survive (F j ξ) i → value' (F j ξ) i = value' ξ i)
    (sourceCapacity capacity : ℕ → ℕ) (hsource : ∀ n, sourceCapacity n ≤ capacity n) (roots : Finset Root) (initial : Root → ℝ)
    (hroots : roots.card ≤ sourceCapacity 0) :
    ∃ V : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ,
      Measurable V ∧ (RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ).map V =
        RootIndexed.stepFieldLaw (Root:=Root) μ ∧
      ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ, ∀ n,
        capacity n ≤ (selectedPopulationTotalizedWithCapacity sourceCapacity roots initial id id n
          (fun r u => F u.length (ω (Sum.inl r) u))).card →
        capacity n ≤ (selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)).card ∧
        ∀ q ∈ selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω),
          ∃ p ∈ selectedPopulationTotalizedWithCapacity sourceCapacity roots initial id id n
            (fun r u => F u.length (ω (Sum.inl r) u)),
            RootIndexed.position initial id (V ω) q.1 q.2 ≤
              RootIndexed.position initial id (fun r u => F u.length (ω (Sum.inl r) u)) p.1 p.2 := by
  classical
  let Q := stageRestrictedSelectedCausalPopulation F hF hsurv sourceCapacity roots initial
  let hQ := stageRestrictedSelectedCausalPopulation_finiteSlices F hF hsurv sourceCapacity roots initial
  have hs (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      hQ.toFinset n ω = selectedPopulationTotalizedWithCapacity sourceCapacity roots initial id id n
        (fun r u => F u.length (ω (Sum.inl r) u)) :=
    stageRestrictedSelectedCausalPopulation_toFinset F hF hsurv sourceCapacity roots initial n ω
  have hbase : ∀ field, Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial
        (RootIndexed.StepField.left field)) (hQ.toFinset 0 field))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial
        (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity capacity roots initial
          id hQ.toFinset 0 field)) () := by
    intro ω
    rw [hs]
    change Cloud.SliceDominatingMap id
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω))
        (initialPopulation roots))
      (populationCloud id (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.right ω))
        (initialPopulation roots)) ()
    refine ⟨id, fun p hp => hp, fun p hp q hq h => h, ?_⟩
    intro p hp
    obtain ⟨r,hr,hrp⟩ := mem_initialPopulation_iff.mp hp
    change RootIndexed.position initial id (RootIndexed.StepField.right ω) p.1 p.2 ≤
      RootIndexed.position initial id (RootIndexed.StepField.left ω) p.1 p.2
    rw [hrp]
    simp
  have hcap (n : ℕ) (ω : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ) :
      (hQ.toFinset (n+1) ω).card ≤ capacity (n+1) := by
    rw [hs]
    exact (selectedPopulationTotalizedWithCapacity_card_le sourceCapacity roots initial id id hroots _ _).trans (hsource _)
  obtain ⟨hm,hlaw,_,hc⟩ := RootIndexed.restartedRealPositionComparisonWithCapacity_ae
    μ capacity roots initial
    (RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite μ hlf capacity roots initial)
    Q hQ hbase hcap
  let V := RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity capacity roots initial id hQ.toFinset
  refine ⟨V,hm,hlaw,?_⟩
  filter_upwards [hc] with ω hω
  intro n hn
  obtain ⟨f⟩ := (hω n).1
  refine ⟨?_, ?_⟩
  · exact (by rwa [hs] : capacity n ≤ (hQ.toFinset n ω).card).trans
      (Finset.card_le_card_of_injOn f.toFun f.mapsTo f.injOn)
  intro q hq
  have htargetCard := selectedPopulationTotalizedWithCapacity_card_le capacity roots initial id id (hroots.trans (hsource 0)) n (V ω)
  have hdomCard : (selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)).card ≤
      (hQ.toFinset n ω).card := htargetCard.trans (by rwa [hs])
  have hsurj : Set.SurjOn f.toFun ↑(hQ.toFinset n ω)
      ↑(selectedPopulationTotalizedWithCapacity capacity roots initial id id n (V ω)) :=
    Finset.surjOn_of_injOn_of_card_le f.toFun
      (by exact f.mapsTo) (by exact f.injOn) hdomCard
  obtain ⟨p,hp,hpq⟩ := hsurj hq
  refine ⟨p,by rwa [← hs],?_⟩
  have hpos := f.dominates p hp
  change RootIndexed.position initial id (V ω) (f.toFun p).1 (f.toFun p).2 ≤
    RootIndexed.position initial id (RootIndexed.StepField.left ω) p.1 p.2 at hpos
  rw [hpq] at hpos
  change RootIndexed.position initial id (V ω) q.1 q.2 ≤
    RootIndexed.position initial id (fun r u => F u.length (RootIndexed.StepField.left ω r u)) p.1 p.2
  rw [stageRestrictedSelectedPopulation_position_eq F hval sourceCapacity roots initial (RootIndexed.StepField.left ω) n p
    (by change p ∈ selectedPopulationTotalizedWithCapacity sourceCapacity roots initial id id n
          (fun r u => F u.length (ω (Sum.inl r) u))
        rwa [← hs])]
  exact hpos



theorem selectedPopulationTotalizedWithCapacity_eq_of_agree
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (C D : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (n : ℕ) (h : ∀ j ≤ n, C j = D j) (ω : RootIndexed.StepField Root ℕ ℝ) :
    selectedPopulationTotalizedWithCapacity C roots initial id id n ω =
      selectedPopulationTotalizedWithCapacity D roots initial id id n ω := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp :=
      ih (fun j hj => h j (hj.trans (Nat.le_succ n)))
    simp only [selectedPopulationTotalizedWithCapacity, h (n+1) le_rfl]
    apply Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr
    · rw [hp]
    · intro p hp
      rfl

noncomputable def clipCapacity (C : ℕ → ℕ) (m L : ℕ) : ℕ → ℕ :=
  fun j => if j = m then min L (C j) else C j

theorem clipCapacity_le (C : ℕ → ℕ) (m L j : ℕ) : clipCapacity C m L j ≤ C j := by
  by_cases h : j = m <;> simp [clipCapacity,h]

theorem selectedPopulation_clipCapacity_start
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (C : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (n L : ℕ) (hL : L ≤ C (n+1)) (b : ℝ) (ω : RootIndexed.StepField Root ℕ ℝ)
    (hgood : Combinatorics.Selection.NSelection.IsLowerFiniteBy
      (observedPositionAtGeneration initial id id (n+1) ω)
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity C roots initial id id n ω) ω))
    (hcount : L ≤ ((selectedPopulationTotalizedWithCapacity C roots initial id id (n+1) ω).filter
      (fun p => RootIndexed.position initial id ω p.1 p.2 ≤ b)).card) :
    let P := selectedPopulationTotalizedWithCapacity (clipCapacity C (n+1) L) roots initial id id (n+1) ω
    P.card = L ∧ ∀ p ∈ P, RootIndexed.position initial id ω p.1 p.2 ≤ b := by
  classical
  dsimp only
  let D := clipCapacity C (n+1) L
  let A := Combinatorics.Branching.Population.childrenAtGeneration n
    (selectedPopulationTotalizedWithCapacity C roots initial id id n ω) ω
  let v := observedPositionAtGeneration initial id id (n+1) ω
  have heq := selectedPopulationTotalizedWithCapacity_eq_of_agree D C roots initial n
    (fun j hj => by simp [D,clipCapacity,show j ≠ n+1 by omega]) ω
  have hD : D (n+1) = L := by simp [D,clipCapacity,min_eq_left hL]
  have hgoodD : Combinatorics.Selection.NSelection.IsLowerFiniteBy v
      (Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedPopulationTotalizedWithCapacity D roots initial id id n ω) ω) := by
    rw [heq]
    exact hgood
  have hspec := selectedPopulationTotalizedWithCapacity_succ_spec D roots initial id id n ω hgoodD
  rw [heq,hD] at hspec
  have hspecC := selectedPopulationTotalizedWithCapacity_succ_spec C roots initial id id n ω hgood
  have hv (p) (hp : p ∈ A) : v p = RootIndexed.position initial id ω p.1 p.2 := by
    have hd := Combinatorics.Branching.Population.childrenAtGeneration_depth n
      (selectedPopulationTotalizedWithCapacity C roots initial id id n ω) ω p hp
    exact observedPositionAtGeneration_eq initial id id (n+1) ω p hd
  have hsub : ↑((selectedPopulationTotalizedWithCapacity C roots initial id id (n+1) ω).filter
      (fun p => RootIndexed.position initial id ω p.1 p.2 ≤ b)) ⊆ {p | p ∈ A ∧ v p ≤ b} := by
    intro p hp
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    have ha := hspecC.subset hp
    exact ⟨ha,by rw [hv p ha]; exact hb⟩
  have hcnt : (L : ℕ∞) ≤ {p | p ∈ A ∧ v p ≤ b}.encard := by
    exact (by exact_mod_cast hcount : (L : ℕ∞) ≤
      (((selectedPopulationTotalizedWithCapacity C roots initial id id (n+1) ω).filter
        (fun p => RootIndexed.position initial id ω p.1 p.2 ≤ b)).card : ℕ∞)).trans
        (by simpa only [ProbabilityTheory.encard_coe_finset] using Set.encard_mono hsub)
  have hc := hspec.encard_filter_eq_min b
  rw [min_eq_left hcnt] at hc
  have hcard : (selectedPopulationTotalizedWithCapacity D roots initial id id (n+1) ω).card = L := by
    exact le_antisymm hspec.card_le (by
      have hh := Finset.card_filter_le (s:=selectedPopulationTotalizedWithCapacity D roots initial id id (n+1) ω) (p:=fun p => v p ≤ b)
      have hcf : ((selectedPopulationTotalizedWithCapacity D roots initial id id (n+1) ω).filter (fun p => v p ≤ b)).card = L := by exact_mod_cast hc
      omega)
  refine ⟨hcard,?_⟩
  intro p hp
  have hpos := hspec.value_le_of_le_encard b hcnt hp
  change v p ≤ b at hpos
  rwa [hv p (hspec.subset hp)] at hpos


theorem measure_selectedPopulation_shifted_terminal_failure_le
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    {K : ℕ} (hbound : S.IsBoundedBy K)
    (M b : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (D C : ℕ → ℕ) (hDC : ∀ j, D j ≤ C j)
    (roots : Finset Root) (initial : Root → ℝ)
    (hroots : roots.card ≤ D 0)
    (m k L : ℕ) (hL : 0 < L) (rate : ℝ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hr : 1 ≤ rate) (hcap : ∀ j ≤ k, L ≤ D (m+j))
    (E : Set (RootIndexed.StepField Root ℕ ℝ)) (hE : MeasurableSet E)
    (hinit : ∀ ω ∈ E, L ≤ (selectedPopulationTotalizedWithCapacity D roots initial id id m ω).card)
    (hpos : ∀ ω ∈ E, ∀ p ∈ selectedPopulationTotalizedWithCapacity D roots initial id id m ω,
      RootIndexed.position initial id ω p.1 p.2 ≤ b)
    (hterminal : D (m+k) = C (m+k))
    (hstart : (D (m+k) : ℝ) ≤ rate^k * L)
    (henvelope : ∀ j ≤ k, (D (m+k) : ℝ) ≤ rate^(k-j)*(D (m+j) : ℝ)) :
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    Q {ω | (selectedPopulationTotalizedWithCapacity C roots initial id id (m+k) ω).card < C (m+k) ∨
      ∃ q ∈ selectedPopulationTotalizedWithCapacity C roots initial id id (m+k) ω,
        b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2} ≤
      Q Eᶜ + (k : ℝ≥0∞) * ENNReal.ofReal ((K:ℝ)^2 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)) := by
  classical
  dsimp only
  let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
  let P := RootIndexed.stepFieldLaw (Root:=Root ⊕ Root) μ
  let T (ω : RootIndexed.StepField Root ℕ ℝ) := fun r u => terminalRestrict S m u.length (ω r u)
  let bad : Set (RootIndexed.StepField Root ℕ ℝ) :=
    {ω | (selectedPopulationTotalizedWithCapacity C roots initial id id (m+k) ω).card < C (m+k) ∨
      ∃ q ∈ selectedPopulationTotalizedWithCapacity C roots initial id id (m+k) ω,
        b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2}
  let underfill : Set (RootIndexed.StepField Root ℕ ℝ) :=
    {ω | (selectedPopulationTotalizedWithCapacity D roots initial id id (m+k) (T ω)).card < D (m+k)}
  have hsel : Measurable (selectedPopulationTotalizedWithCapacity (α:=ℕ) C roots initial id id (m+k)) :=
    (selectedPopulationTotalizedWithCapacity_adapted (α:=ℕ) C roots initial id measurable_id id measurable_id (m+k)).mono
      (RootIndexed.stepFiltration.le (m+k)) le_rfl
  have hselD : Measurable (selectedPopulationTotalizedWithCapacity (α:=ℕ) D roots initial id id (m+k)) :=
    (selectedPopulationTotalizedWithCapacity_adapted (α:=ℕ) D roots initial id measurable_id id measurable_id (m+k)).mono
      (RootIndexed.stepFiltration.le (m+k)) le_rfl
  have hbad : MeasurableSet bad := by
    rw [show bad = {ω | (selectedPopulationTotalizedWithCapacity C roots initial id id (m+k) ω).card < C (m+k)} ∪
      ⋃ q : RootIndexed.TreeNode Root ℕ,
        {ω | q ∈ selectedPopulationTotalizedWithCapacity C roots initial id id (m+k) ω} ∩
        {ω | b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2} by
      ext ω; simp [bad]]
    exact (measurableSet_lt ((measurable_of_countable Finset.card).comp hsel) measurable_const).union
      (MeasurableSet.iUnion fun q =>
      ((measurable_finset_iff.mp hsel q).setOf).inter
        (measurableSet_lt measurable_const
          ((RootIndexed.position_measurable initial id measurable_id q.1 q.2).mono
            (RootIndexed.stepFiltration.le q.2.length) le_rfl)))
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro u
    exact (terminalRestrict_measurable S hS m u.length).comp ((measurable_pi_apply u).comp (measurable_pi_apply r))
  have hunder : MeasurableSet underfill := measurableSet_lt
    ((measurable_of_countable Finset.card).comp (hselD.comp hT)) measurable_const
  obtain ⟨V,hV,hlaw,hc⟩ := exists_stageRestrictedSelectedPopulation_coupling_of_capacity_le μ hlf
    (terminalRestrict S m) (terminalRestrict_measurable S hS m) (terminalRestrict_survive S m)
    (terminalRestrict_value'_eq S m) D C hDC roots initial hroots
  let left : RootIndexed.StepField (Root ⊕ Root) ℕ ℝ → RootIndexed.StepField Root ℕ ℝ :=
    fun ω r u => ω (Sum.inl r) u
  have hleft : Measurable left := measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl r)
  have hleftlaw : P.map left = Q := RootIndexed.stepFieldLaw_reindex μ Sum.inl Sum.inl_injective
  change P.map V = Q at hlaw
  change Q bad ≤ _
  rw [← hlaw, Measure.map_apply hV hbad]
  calc
    _ ≤ P (left ⁻¹' Eᶜ ∪ left ⁻¹' (E ∩ underfill)) := by
      apply measure_mono_ae
      filter_upwards [hc] with ω hω hωbad
      by_cases hgood : left ω ∈ E
      · right
        refine ⟨hgood,?_⟩
        by_contra hh
        have hfull : C (m+k) ≤ (selectedPopulationTotalizedWithCapacity D roots initial id id (m+k)
          (fun r u => terminalRestrict S m u.length (ω (Sum.inl r) u))).card := by
          rw [← hterminal]
          apply Nat.le_of_not_gt
          exact hh
        obtain ⟨hcard,hdom⟩ := hω (m+k) hfull
        rcases hωbad with hcount | ⟨q,hq,hqbad⟩
        · exact (not_lt_of_ge hcard) hcount
        · obtain ⟨p,hp,hpq⟩ := hdom q hq
          exact (not_lt_of_ge (hpq.trans (terminalRestrictedSelectedPopulation_position_le S m M b hedge
            D roots initial (left ω) (hpos (left ω) hgood) k p hp))) hqbad
      · exact Or.inl hgood
    _ ≤ P (left ⁻¹' Eᶜ) + P (left ⁻¹' (E ∩ underfill)) := measure_union_le _ _
    _ = Q Eᶜ + Q (E ∩ underfill) := by
      rw [← hleftlaw, Measure.map_apply hleft hE.compl, Measure.map_apply hleft (hE.inter hunder)]
    _ ≤ _ := add_le_add_right
      (measure_terminalRestrictedSelectedPopulation_underfill_on μ S hS hbound D roots initial
        m k L hL rate hrate hr hcap E hinit hstart henvelope) _

theorem measure_selectedPopulation_terminal_failure_le_of_threshold_count
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    {K : ℕ} (hbound : S.IsBoundedBy K)
    (M b : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (C : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (hroots : roots.card ≤ C 0)
    (n k L : ℕ) (hk : 0 < k) (hL : 0 < L) (rate : ℝ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hr : 1 ≤ rate) (hcap : ∀ j ≤ k, L ≤ C (n+1+j))
    (hstart : (C (n+1+k) : ℝ) ≤ rate^k * L)
    (henvelope : ∀ j ≤ k, (C (n+1+k) : ℝ) ≤ rate^(k-j)*(C (n+1+j) : ℝ)) :
    let Q := RootIndexed.stepFieldLaw (Root := Root) μ
    Q {ω | (selectedPopulationTotalizedWithCapacity C roots initial id id (n+1+k) ω).card < C (n+1+k) ∨
      ∃ q ∈ selectedPopulationTotalizedWithCapacity C roots initial id id (n+1+k) ω,
        b + M*(k:ℝ) < RootIndexed.position initial id ω q.1 q.2} ≤
      Q {ω | ((selectedPopulationTotalizedWithCapacity C roots initial id id (n+1) ω).filter
        (fun p => RootIndexed.position initial id ω p.1 p.2 ≤ b)).card < L} +
        (k : ℝ≥0∞) * ENNReal.ofReal ((K:ℝ)^2 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)) := by
  classical
  dsimp only
  let m := n+1
  let D := clipCapacity C m L
  let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
  let sel := selectedPopulationTotalizedWithCapacity (α:=ℕ) D roots initial id id m
  let E : Set (RootIndexed.StepField Root ℕ ℝ) :=
    {ω | L ≤ (sel ω).card ∧ ∀ p ∈ sel ω, RootIndexed.position initial id ω p.1 p.2 ≤ b}
  have hsel : Measurable sel :=
    (selectedPopulationTotalizedWithCapacity_adapted (α:=ℕ) D roots initial id measurable_id id measurable_id m).mono
      (RootIndexed.stepFiltration.le m) le_rfl
  have hE : MeasurableSet E := by
    rw [show E = {ω | L ≤ (sel ω).card} ∩
      (⋃ q : RootIndexed.TreeNode Root ℕ, {ω | q ∈ sel ω} ∩
        {ω | b < RootIndexed.position initial id ω q.1 q.2})ᶜ by
      ext ω
      simp [E, not_lt, imp_iff_not_or]]
    exact (measurableSet_le measurable_const ((measurable_of_countable Finset.card).comp hsel)).inter
      (MeasurableSet.iUnion fun q =>
        ((measurable_finset_iff.mp hsel q).setOf).inter
          (measurableSet_lt measurable_const
            ((RootIndexed.position_measurable initial id measurable_id q.1 q.2).mono
              (RootIndexed.stepFiltration.le q.2.length) le_rfl))).compl
  have hD0 : D 0 = C 0 := by simp [D,clipCapacity,m]
  have hDm : D m = L := by
    have hh := hcap 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at hh
    simp [D,clipCapacity,m,min_eq_left hh]
  have hDj (j : ℕ) (hj : 0 < j) : D (m+j) = C (m+j) := by simp [D,clipCapacity,Nat.ne_of_gt hj]
  have hcapD (j : ℕ) (hj : j ≤ k) : L ≤ D (m+j) := by
    by_cases hz : j = 0
    · simp [hz,hDm]
    · rw [hDj j (Nat.pos_of_ne_zero hz)]
      exact hcap j hj
  have henvelopeD (j : ℕ) (hj : j ≤ k) :
      (D (m+k) : ℝ) ≤ rate^(k-j)*(D (m+j) : ℝ) := by
    rw [hDj k hk]
    by_cases hz : j = 0
    · simpa [hz,hDm,m] using hstart
    · rw [hDj j (Nat.pos_of_ne_zero hz)]
      exact henvelope j hj
  have hEbad : Q Eᶜ ≤ Q {ω | ((selectedPopulationTotalizedWithCapacity C roots initial id id m ω).filter
        (fun p => RootIndexed.position initial id ω p.1 p.2 ≤ b)).card < L} := by
    apply measure_mono_ae
    filter_upwards [selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite μ hlf C roots initial] with ω hω hbad
    by_contra hh
    have hcount := Nat.le_of_not_gt hh
    have hLm : L ≤ C (n+1) := by simpa using hcap 0 (Nat.zero_le _)
    obtain ⟨hc,hpos⟩ := selectedPopulation_clipCapacity_start C roots initial n L hLm b ω (hω n) hcount
    exact hbad ⟨hc.ge,hpos⟩
  exact (measure_selectedPopulation_shifted_terminal_failure_le μ hlf S hS hbound M b hedge
      D C (clipCapacity_le C m L) roots initial (by rwa [hD0]) m k L hL rate hrate hr
      hcapD E hE (fun ω hω => hω.1) (fun ω hω => hω.2) (hDj k hk)
      (by rwa [hDj k hk]) henvelopeD).trans (add_le_add_left hEbad _)

theorem summable_terminal_growth_failure_bound
    (k L : ℕ → ℕ) (K : ℕ) (δ gap : ℝ) (hδ : 0 < δ) (hgap : 0 < gap)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hL : ∀ᶠ n : ℕ in atTop, Real.exp (δ*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ)) :
    Summable (fun n : ℕ => (k n:ℝ) * ((K:ℝ)^2 / ((L n:ℝ)*gap^2))) := by
  have hs : Summable (fun n : ℕ => (2*(K:ℝ)^2/gap^2) * ((2*(n:ℝ)+1)*Real.exp (-δ*(n:ℝ)^(1/3:ℝ)))) :=
    (BranchProc.Asymptotics.summable_linear_mul_exp_neg_cubicRoot hδ).mul_left _
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hk,hL] with n hkn hLn
  have hExp : 0 < Real.exp (δ*(n:ℝ)^(1/3:ℝ)) := Real.exp_pos _
  have hLnPos : 0 < (L n:ℝ) := by linarith
  have hgap2 : 0 < gap^2 := by positivity
  have hkR : (k n:ℝ) ≤ n := by exact_mod_cast hkn
  rw [Real.norm_of_nonneg (by positivity)]
  have hh : (K:ℝ)^2 / ((L n:ℝ)*gap^2) ≤ (K:ℝ)^2 / ((Real.exp (δ*(n:ℝ)^(1/3:ℝ))/2)*gap^2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hLn hgap2.le
  calc
    _ ≤ (n:ℝ) * ((K:ℝ)^2 / ((Real.exp (δ*(n:ℝ)^(1/3:ℝ))/2)*gap^2)) :=
      mul_le_mul hkR hh (by positivity) (by positivity)
    _ = (2*(K:ℝ)^2/gap^2) * (n:ℝ) * Real.exp (-δ*(n:ℝ)^(1/3:ℝ)) := by
      rw [neg_mul, Real.exp_neg]
      field_simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (Real.exp_nonneg _)) (by positivity)

theorem tsum_measure_terminal_control_failure_ne_top_of_summable_threshold_failure
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    {K : ℕ} (hbound : S.IsBoundedBy K)
    (M : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (C : ℕ → ℕ → ℕ) (roots : ℕ → Finset Root) (initial : ℕ → Root → ℝ)
    (m k L : ℕ → ℕ) (b : ℕ → ℝ) (rate δ : ℝ) (hδ : 0 < δ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ) (hr : 1 ≤ rate)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hL : ∀ᶠ n : ℕ in atTop, Real.exp (δ*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ))
    (hgeo : ∀ᶠ n : ℕ in atTop,
      (roots n).card ≤ C n 0 ∧ 0 < k n ∧ 0 < L n ∧
      (∀ j ≤ k n, L n ≤ C n (m n+1+j)) ∧
      (C n (m n+1+k n):ℝ) ≤ rate^(k n)*L n ∧
      ∀ j ≤ k n, (C n (m n+1+k n):ℝ) ≤ rate^(k n-j)*(C n (m n+1+j):ℝ))
    (hsmall : Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root:=Root) μ).real
      {ω | ((selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1) ω).filter
        (fun p => RootIndexed.position (initial n) id ω p.1 p.2 ≤ b n)).card < L n})) :
    (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root:=Root) μ)
      {ω | (selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω).card < C n (m n+1+k n) ∨
        ∃ q ∈ selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω,
          b n + M*(k n:ℝ) < RootIndexed.position (initial n) id ω q.1 q.2}) ≠ ∞ := by
  classical
  let Q := RootIndexed.stepFieldLaw (Root:=Root) μ
  let E : ℕ → Set (RootIndexed.StepField Root ℕ ℝ) := fun n =>
    {ω | ((selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1) ω).filter
        (fun p => RootIndexed.position (initial n) id ω p.1 p.2 ≤ b n)).card < L n}
  let B : ℕ → Set (RootIndexed.StepField Root ℕ ℝ) := fun n =>
    {ω | (selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω).card < C n (m n+1+k n) ∨
      ∃ q ∈ selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω,
        b n + M*(k n:ℝ) < RootIndexed.position (initial n) id ω q.1 q.2}
  let gap := (∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate
  let err := fun n : ℕ => (k n:ℝ)*((K:ℝ)^2 / ((L n:ℝ)*gap^2))
  have hg : 0 < gap := by dsimp [gap]; linarith
  have hserr := summable_terminal_growth_failure_bound k L K δ gap hδ hg hk hL
  have hs : Summable (fun n => Q.real (E n) + err n) := hsmall.add hserr
  have hsbad : Summable (fun n => Q.real (B n)) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [hgeo] with n hn
    obtain ⟨ha,hk0,hL0,hc,hstart,henvelope⟩ := hn
    have hb := measure_selectedPopulation_terminal_failure_le_of_threshold_count μ hlf S hS hbound M
      (b n) hedge (C n) (roots n) (initial n) ha (m n) (k n) (L n) hk0 hL0 rate hrate hr hc hstart henvelope
    change Q (B n) ≤ Q (E n) + (k n:ℝ≥0∞)*ENNReal.ofReal ((K:ℝ)^2 / ((L n:ℝ)*gap^2)) at hb
    have heq : (k n:ℝ≥0∞)*ENNReal.ofReal ((K:ℝ)^2 / ((L n:ℝ)*gap^2)) = ENNReal.ofReal (err n) := by
      dsimp [err]
      rw [ENNReal.ofReal_mul (by positivity)]
      simp
    rw [heq] at hb
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hbR := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩)).mpr hb
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by dsimp [err]; positivity)] at hbR
    exact hbR
  have hfinite : (∑' n, Q (B n)) ≠ ∞ := by
    convert hsbad.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := B n)).symm
  exact hfinite


theorem ae_eventually_terminal_control_of_summable_threshold_failure
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    {K : ℕ} (hbound : S.IsBoundedBy K)
    (M : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (C : ℕ → ℕ → ℕ) (roots : ℕ → Finset Root) (initial : ℕ → Root → ℝ)
    (m k L : ℕ → ℕ) (b : ℕ → ℝ) (rate δ : ℝ) (hδ : 0 < δ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ) (hr : 1 ≤ rate)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hL : ∀ᶠ n : ℕ in atTop, Real.exp (δ*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ))
    (hgeo : ∀ᶠ n : ℕ in atTop,
      (roots n).card ≤ C n 0 ∧ 0 < k n ∧ 0 < L n ∧
      (∀ j ≤ k n, L n ≤ C n (m n+1+j)) ∧
      (C n (m n+1+k n):ℝ) ≤ rate^(k n)*L n ∧
      ∀ j ≤ k n, (C n (m n+1+k n):ℝ) ≤ rate^(k n-j)*(C n (m n+1+j):ℝ))
    (hsmall : Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root:=Root) μ).real
      {ω | ((selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1) ω).filter
        (fun p => RootIndexed.position (initial n) id ω p.1 p.2 ≤ b n)).card < L n})) :
    ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root:=Root) μ, ∀ᶠ n : ℕ in atTop,
      C n (m n+1+k n) ≤ (selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω).card ∧
      ∀ p ∈ selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω,
        RootIndexed.position (initial n) id ω p.1 p.2 ≤ b n + M*(k n:ℝ) := by
  have hfinite := tsum_measure_terminal_control_failure_ne_top_of_summable_threshold_failure
    μ hlf S hS hbound M hedge C roots initial m k L b rate δ hδ hrate hr hk hL hgeo hsmall
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  simpa only [Set.mem_ofPred_eq,not_or,not_lt,not_exists,not_and] using hn

/-- A vanishing intermediate shortfall and summable growth errors imply vanishing terminal failure. -/
theorem tendsto_terminal_control_failure_of_threshold_shortfall
    {Root : Type*} [Countable Root] [MeasurableSpace Root] [MeasurableSingletonClass Root]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    {K : ℕ} (hbound : S.IsBoundedBy K)
    (M : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (C : ℕ → ℕ → ℕ) (roots : ℕ → Finset Root) (initial : ℕ → Root → ℝ)
    (m k L : ℕ → ℕ) (b : ℕ → ℝ) (rate δ : ℝ) (hδ : 0 < δ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ) (hr : 1 ≤ rate)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hL : ∀ᶠ n : ℕ in atTop, Real.exp (δ*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ))
    (hgeo : ∀ᶠ n : ℕ in atTop,
      (roots n).card ≤ C n 0 ∧ 0 < k n ∧ 0 < L n ∧
      (∀ j ≤ k n, L n ≤ C n (m n+1+j)) ∧
      (C n (m n+1+k n):ℝ) ≤ rate^(k n)*L n ∧
      ∀ j ≤ k n, (C n (m n+1+k n):ℝ) ≤ rate^(k n-j)*(C n (m n+1+j):ℝ))
    (hsmall : Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root:=Root) μ)
      {ω | ((selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1) ω).filter
        (fun p => RootIndexed.position (initial n) id ω p.1 p.2 ≤ b n)).card < L n}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root:=Root) μ)
      {ω | (selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω).card < C n (m n+1+k n) ∨
        ∃ q ∈ selectedPopulationTotalizedWithCapacity (C n) (roots n) (initial n) id id (m n+1+k n) ω,
          b n + M*(k n:ℝ) < RootIndexed.position (initial n) id ω q.1 q.2}) atTop (𝓝 0) := by
  classical
  let gap := (∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate
  let err := fun n : ℕ => (k n:ℝ)*((K:ℝ)^2 / ((L n:ℝ)*gap^2))
  have hg : 0 < gap := by dsimp [gap]; linarith
  have hs := summable_terminal_growth_failure_bound k L K δ gap hδ hg hk hL
  have he := ENNReal.tendsto_ofReal hs.tendsto_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hsmall.add he)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hgeo] with n hn
  obtain ⟨ha,hk0,hL0,hc,hstart,henvelope⟩ := hn
  have hb := measure_selectedPopulation_terminal_failure_le_of_threshold_count μ hlf S hS hbound M
      (b n) hedge (C n) (roots n) (initial n) ha (m n) (k n) (L n) hk0 hL0 rate hrate hr hc hstart henvelope
  exact hb

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
