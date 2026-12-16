/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.BarrierTrajectory
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.FiniteRootCubicScale
public import BranchProc.MeasureTheory.Measure.EventLimits
public import BranchProc.MeasureTheory.MeasurableSpace.Finset.Filter

/-!
# Almost-sure sublevel comparison at the cubic scale

## Public declarations

* `exists_ae_eventually_cubicScale_sublevel_comparison`: under boundary normalization, positive tilted variance, Gaussian escape and the marked-tail condition, a family of coupled fields has the prescribed marginal law at each horizon; almost surely eventually for every horizon and generation, the selected-population sublevel count is bounded by that of the sublevel process.

B. Mallein, *Branching random walk with selection at critical rate*, arXiv:1502.07390v3, Lemma 4.5 (p. 23), reflected convention. The comparison is by sublevel counts, not a minimum comparison between unequal-cardinality populations.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Classical _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false

open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor

noncomputable local instance cubicScaleNatAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ

set_option maxHeartbeats 1600000 in
theorem exists_ae_eventually_cubicScale_sublevel_comparison
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (ε : ℝ) (hε : 0 < ε)
    (hεh : ∀ t, ε < h t) (hε4 : ε ≤ 4)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp ((ε/4)*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let initial : ℕ → ℝ := fun _ => 0
    let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
    let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
    let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
    let roots := fun N => Finset.range (capacity N 0)
    let A := fun N => Finset.range ⌊Real.exp (a N*(h 0+2*ε))⌋₊
    let M := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
    let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∃ upper : C(unitInterval,ℝ),
      (∀ t : unitInterval, upper t = -h 0+ε+h t+Real.pi^2/2 *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) *
        (∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))) ∧
      ∃ V : ℕ → RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ,
        (∀ N, Measurable (V N) ∧ M.map (V N) = M₀) ∧
        M.map RootIndexed.StepField.left = M₀ ∧
        ∀ᵐ ω ∂M, ∀ᶠ N : ℕ in atTop,
          ∀ n ≤ N, ∀ x : ℝ,
            ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N) initial id id n (V N ω)).filter fun p =>
              (RootIndexed.BranchingWalk.ofStepField initial (V N ω)).position id p.1 p.2 ≤ x).card ≤
            ((RootIndexed.CausalPopulation.selectedBy (RootIndexed.initialPopulation (α:=ℕ) (A N))
              (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial (fun k => upper (q N k)*a N))
              (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
                (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
                  (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial (fun k => upper (q N k)*a N))
              n (RootIndexed.StepField.left ω)).filter fun p =>
                (RootIndexed.BranchingWalk.ofStepField initial (RootIndexed.StepField.left ω)).position id p.1 p.2 ≤ x).card := by
  dsimp only
  obtain ⟨upper,hu,hpop⟩ :=
    RootIndexed.CausalPopulation.exists_ae_eventually_sublevelPopulation_gt_capacity_at_cubic_scale
      μ hb hcenter hvar hEscape h ε hε hεh hε4 htail
  let initial : ℕ → ℝ := fun _ => 0
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
  let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
  let roots := fun N => Finset.range (capacity N 0)
  let A := fun N => Finset.range ⌊Real.exp (a N*(h 0+2*ε))⌋₊
  let M := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
  let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
  have hroots (N : ℕ) : (roots N).card ≤ capacity N 0 := by simp [roots]
  have hsubroots (N : ℕ) : roots N ⊆ A N := by
    apply Finset.range_mono
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hq : q N 0 = 0 := by
      simp [q, Set.projIcc]
    rw [hq]
    linarith
  have hcouple (N : ℕ) := exists_sublevel_reverseRanked_trajectory_ae μ hb (capacity N)
    (roots N) (A N) (hroots N) (hsubroots N) (fun k => upper (q N k)*a N)
  choose V hVmeas hVlaw hleftlaw hVae using hcouple
  refine ⟨upper,hu,V,fun N => ⟨hVmeas N,hVlaw N⟩,hleftlaw 0,?_⟩
  have hleftM : Measurable (RootIndexed.StepField.left :
      RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)
  have hpmap : ∀ᵐ ω ∂M.map RootIndexed.StepField.left,
      ∀ᶠ N : ℕ in atTop, ∀ t : Fin (N+1),
        capacity N t < (RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) (A N))
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial (fun k => upper (q N k)*a N))
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial (fun k => upper (q N k)*a N))
          t ω).card := by
    rw [hleftlaw 0]
    exact hpop
  have hp := MeasureTheory.ae_of_ae_map hleftM.aemeasurable hpmap
  have hv := ae_all_iff.mpr hVae
  filter_upwards [hp,hv] with ω hpω hvω
  filter_upwards [hpω] with N hN
  intro n hn x
  apply hvω N N _ n hn x
  intro k hk
  exact (hN ⟨k,by omega⟩).le


/-- The large-root comparison excludes both prematurely low reflected endpoints on the coupled family.
Each horizon law is the original selected process law; no independence across horizons is asserted. -/
theorem exists_ae_eventually_coupled_endpoint_lower_control
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (hpos : ∀ t, 0 < h t) (η : ℝ) (hη : 0 < η)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let initial : ℕ → ℝ := fun _ => 0
    let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
    let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
    let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
    let roots := fun N => Finset.range (capacity N 0)
    let M := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
    let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    ∃ V : ℕ → RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ,
        (∀ N, Measurable (V N) ∧ M.map (V N) = M₀) ∧
        ∀ᵐ ω ∂M, ∀ᶠ N : ℕ in atTop,
          let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N)
            initial id id N (V N ω)
          (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial (V N ω)).position id p.1 p.2 ≤
            a N*(g-η))).card = 0 ∧
          (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial (V N ω)).position id p.1 p.2 ≤
            a N*(g+h 1-η))).card < capacity N N := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,hguard⟩ :=
    RootIndexed.CausalPopulation.exists_ae_eventually_large_root_guarded_endpoint_control
      μ hb hcenter hvar hEscape h hpos η hη
  obtain ⟨upper,hu,V,hV,hleft,hcomparison⟩ :=
    exists_ae_eventually_cubicScale_sublevel_comparison μ hb hcenter hvar hEscape h ε hε hεh hε4
      (htail _ (by positivity))
  dsimp only at hV hleft hcomparison ⊢
  refine ⟨V,hV,?_⟩
  let M := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
  have hleftM : Measurable (RootIndexed.StepField.left :
      RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)
  have hguard' := hguard
  rw [← hleft] at hguard'
  have hg := MeasureTheory.ae_of_ae_map hleftM.aemeasurable hguard'
  filter_upwards [hg,hcomparison] with ω hω hcω
  filter_upwards [hω,hcω,eventually_gt_atTop (0:ℕ)] with n hn hc hn0
  dsimp only at hn ⊢
  have hth : (fun k : ℕ => upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) =
    (fun k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))) := by
    funext k
    rw [hu]
    ring
  have ht : Set.projIcc 0 1 zero_le_one ((n:ℝ)/n) = (1:unitInterval) := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
    rw [div_self hn']
    simp
  have hbest := hc n le_rfl ((n:ℝ)^(1/3:ℝ)*
    (-h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) - η))
  have hworst := hc n le_rfl ((n:ℝ)^(1/3:ℝ)*
    (-h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + h 1 - η))
  rw [hth] at hbest hworst
  obtain ⟨hb',hw'⟩ := hn
  rw [ht]
  exact ⟨Nat.eq_zero_of_le_zero (hbest.trans hb'.le),hworst.trans_lt hw'⟩

/-- The marginal selected process has vanishing lower-endpoint failure probabilities. -/
theorem tendsto_measure_selected_endpoint_lower_failure_zero
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (hpos : ∀ t, 0 < h t) (η : ℝ) (hη : 0 < η)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let initial : ℕ → ℝ := fun _ => 0
    let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
    let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
    let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
    let roots := fun N => Finset.range (capacity N 0)
    let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    Tendsto (fun N : ℕ => M₀ {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N)
          initial id id N ω
      0 < (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤
        a N*(g-η))).card ∨
      capacity N N ≤ (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤
        a N*(g+h 1-η))).card}) atTop (𝓝 0) := by
  obtain ⟨V,hV,hcontrol⟩ := exists_ae_eventually_coupled_endpoint_lower_control μ hb hcenter hvar hEscape
    h hpos η hη htail
  dsimp only at hV hcontrol ⊢
  let initial : ℕ → ℝ := fun _ => 0
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
  let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
  let roots := fun N => Finset.range (capacity N 0)
  let M := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
  let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let S := fun (N : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N) initial id id N ω
  let test := fun x : ℝ => fun ω : RootIndexed.StepField ℕ ℕ ℝ => fun p : RootIndexed.TreeNode ℕ ℕ =>
    (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤ x
  let C := fun N : ℕ => {ω | 0 < ((S N ω).filter (test (a N*(g-η)) ω)).card ∨
      capacity N N ≤ ((S N ω).filter (test (a N*(g+h 1-η)) ω)).card}
  have hm (N : ℕ) (x : ℝ) : Measurable (fun ω => ((S N ω).filter (test x ω)).card) := by
    have htest (p : RootIndexed.TreeNode ℕ ℕ) : Measurable (fun ω => test x ω p) := by
      apply measurableSet_setOfPred.mp
      exact measurableSet_le ((RootIndexed.position_measurable initial id measurable_id p.1 p.2).mono
        (RootIndexed.stepFiltration.le p.2.length) le_rfl) measurable_const
    have hSm : Measurable (S N) :=
      (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted (capacity N) (roots N) initial
        id measurable_id id measurable_id N).mono (RootIndexed.stepFiltration.le N) le_rfl
    exact (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter hSm (test x) htest)
  have hC (N : ℕ) : MeasurableSet (C N) :=
    (measurableSet_lt measurable_const (hm N _)).union (measurableSet_le measurable_const (hm N _))
  have hgood : ∀ᵐ ω ∂M, ∀ᶠ n : ℕ in atTop, ω ∉ V n ⁻¹' C n := by
    filter_upwards [hcontrol] with ω hw
    filter_upwards [hw] with n hn
    simp only [Set.mem_preimage, C, Set.mem_ofPred_eq, not_or, not_lt, not_le]
    exact ⟨hn.1.le,hn.2⟩
  have hh := BranchProc.MeasureTheory.tendsto_measure_zero_of_ae_eventually_notMem M
    (fun n => V n ⁻¹' C n) (fun n => (hC n).preimage (hV n).1) hgood
  have heq : (fun n => M (V n ⁻¹' C n)) = (fun n => M₀ (C n)) := by
    funext n
    rw [← Measure.map_apply (hV n).1 (hC n), (hV n).2]
  rw [heq] at hh
  exact hh

theorem measure_overcount_le_of_coupled_sublevelCount
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E) (V L : Ω → E)
    (hV : Measurable V) (hL : Measurable L)
    (hVlaw : P.map V = Q) (hLlaw : P.map L = Q)
    (C : Set E) (hC : MeasurableSet C)
    (aux selected : E → ℕ) (haux : Measurable aux) (hselected : Measurable selected)
    (m : ℕ)
    (hc : ∀ᵐ ω ∂P, L ω ∉ C → selected (V ω) ≤ aux (L ω)) :
    Q {ω | m ≤ selected ω} ≤ Q C + Q {ω | m ≤ aux ω} := by
  have hS : MeasurableSet {ω | m ≤ selected ω} := measurableSet_le measurable_const hselected
  have hA : MeasurableSet {ω | m ≤ aux ω} := measurableSet_le measurable_const haux
  rw [← hVlaw, Measure.map_apply hV hS, hVlaw]
  calc
    P (V ⁻¹' {ω | m ≤ selected ω}) ≤
        P ((L ⁻¹' C) ∪ (L ⁻¹' {ω | m ≤ aux ω})) := by
      apply measure_mono_ae
      filter_upwards [hc] with ω hω hbad
      by_cases h : L ω ∈ C
      · exact Or.inl h
      · exact Or.inr (hbad.trans (hω h))
    _ ≤ P (L ⁻¹' C) + P (L ⁻¹' {ω | m ≤ aux ω}) := measure_union_le _ _
    _ = Q C + Q {ω | m ≤ aux ω} := by
      rw [← Measure.map_apply hL hC, ← Measure.map_apply hL hA, hLlaw]

set_option maxHeartbeats 1000000 in
theorem measure_selectedSublevel_overcount_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (capacity : ℕ → ℕ) (roots A : Finset ℕ) (hroots : roots.card ≤ capacity 0) (hsubroots : roots ⊆ A)
    (b : ℕ → ℝ) (N m : ℕ) (x : ℝ) :
    let initial : ℕ → ℝ := fun _ => 0
    let init := RootIndexed.initialPopulation (α:=ℕ) A
    let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial b
    let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial b
    let K := RootIndexed.CausalPopulation.selectedBy init keep hf
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    Q {ω | m ≤ ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial id id N ω).filter
      fun q => (RootIndexed.BranchingWalk.ofStepField initial ω).position id q.1 q.2 ≤ x).card} ≤
    Q {ω | ∃ n ≤ N, (K n ω).card < capacity n} +
      Q {ω | m ≤ ((K N ω).filter fun q =>
        (RootIndexed.BranchingWalk.ofStepField initial ω).position id q.1 q.2 ≤ x).card} := by
  dsimp only
  let initial : ℕ → ℝ := fun _ => 0
  let init := RootIndexed.initialPopulation (α:=ℕ) A
  let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial b
  let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
    (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
      (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial b
  let K := RootIndexed.CausalPopulation.selectedBy init keep hf
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let P := RootIndexed.stepFieldLaw (Root := ℕ ⊕ ℕ) μ
  let C : Set (RootIndexed.StepField ℕ ℕ ℝ) := {ω | ∃ n ≤ N, (K n ω).card < capacity n}
  let test := fun (ω : RootIndexed.StepField ℕ ℕ ℝ) (q : RootIndexed.TreeNode ℕ ℕ) =>
    (RootIndexed.BranchingWalk.ofStepField initial ω).position id q.1 q.2 ≤ x
  let S := RootIndexed.selectedPopulationTotalizedWithCapacity (α:=ℕ) capacity roots initial id id N
  have hinit : ∀ p ∈ init, p.2.length = 0 := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := RootIndexed.mem_initialPopulation_iff.mp hp
    rfl
  let hk := RootIndexed.locallyFinitePositionSublevel_adapted (α:=ℕ) initial b
  let Q0 := RootIndexed.CausalPopulation.ofPredicate init hinit keep hf hk
  have hQ0 := RootIndexed.CausalPopulation.ofPredicate_finiteSlices init hinit keep hf hk
  have heq (n : ℕ) : hQ0.toFinset n = K n := by
    funext ω
    ext q
    rw [hQ0.mem_toFinset]
    rfl
  have hKm (n : ℕ) : Measurable (K n) := by
    rw [← heq n]
    exact (hQ0.measurable_toFinset n).mono (RootIndexed.stepFiltration.le n) le_rfl
  have hC : MeasurableSet C := by
    rw [show C = ⋃ n : Fin (N+1), {ω | (K n ω).card < capacity n} by
      ext ω
      simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨n,hn,hh⟩
        exact ⟨⟨n,by omega⟩,hh⟩
      · rintro ⟨n,hn⟩
        exact ⟨n,by omega,hn⟩]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt ((measurable_of_countable Finset.card).comp (hKm n)) measurable_const
  have htest (q : RootIndexed.TreeNode ℕ ℕ) : Measurable (fun ω => test ω q) := by
    apply measurableSet_setOfPred.mp
    exact measurableSet_le ((RootIndexed.position_measurable initial id measurable_id q.1 q.2).mono
      (RootIndexed.stepFiltration.le q.2.length) le_rfl) measurable_const
  have hSm : Measurable S :=
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id N).mono
      (RootIndexed.stepFiltration.le N) le_rfl
  have haux : Measurable (fun ω => ((K N ω).filter (test ω)).card) :=
    (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter (hKm N) test htest)
  have hselected : Measurable (fun ω => ((S ω).filter (test ω)).card) :=
    (measurable_of_countable Finset.card).comp (BranchProc.MeasureTheory.Measurable.finset_filter hSm test htest)
  obtain ⟨V,hV,hVlaw,hLlaw,hcompare⟩ := exists_sublevel_reverseRanked_trajectory_ae μ hb capacity roots A hroots hsubroots b
  let L : RootIndexed.StepField (ℕ ⊕ ℕ) ℕ ℝ → RootIndexed.StepField ℕ ℕ ℝ :=
    RootIndexed.StepField.left
  have hL : Measurable L := measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl r)
  refine measure_overcount_le_of_coupled_sublevelCount P Q V L hV hL hVlaw hLlaw C hC
    _ _ haux hselected m ?_
  filter_upwards [hcompare] with ω hω hn
  apply hω N (fun n hn' => Nat.le_of_not_gt fun h => hn ⟨n,hn',h⟩) N le_rfl x

theorem tsum_measure_selected_horizon_lower_failure_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (hpos : ∀ t, 0 < h t) (η : ℝ) (hη : 0 < η)
    (H : ℕ → ℕ) (hH : ∀ n, H n ≤ n)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let initial : ℕ → ℝ := fun _ => 0
    let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
    let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
    let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
    let roots := fun N => Finset.range (capacity N 0)
    let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
    let g := fun N : ℕ => -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((q N (H N)):ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    (∑' N : ℕ, M₀ {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N)
          initial id id (H N) ω
      0 < (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤
        a N*(g N-η))).card ∨
      capacity N (H N) ≤ (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤
        a N*(g N+h (q N (H N))-η))).card}) ≠ ∞ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,hguard⟩ :=
    RootIndexed.CausalPopulation.exists_tsum_measure_large_root_guarded_horizon_failure_ne_top
      μ hb hcenter hvar hEscape h hpos η hη H (Eventually.of_forall hH)
  obtain ⟨upper,hu,hpop⟩ :=
    RootIndexed.CausalPopulation.exists_tsum_measure_sublevelPopulation_capacity_failure_ne_top
      μ hb hcenter hvar hEscape h ε hε hεh hε4 (htail _ (by positivity))
  dsimp only
  let initial : ℕ → ℝ := fun _ => 0
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
  let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
  let roots := fun N => Finset.range (capacity N 0)
  let A := fun N => Finset.range ⌊Real.exp (a N*(h 0+2*ε))⌋₊
  let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let g := fun N : ℕ => -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((q N (H N)):ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let threshold := fun N k : ℕ => upper (q N k)*a N
  let K := fun N => RootIndexed.CausalPopulation.selectedBy (RootIndexed.initialPopulation (α:=ℕ) (A N))
    (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial (threshold N))
    (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial (threshold N))
  have hroots (N : ℕ) : (roots N).card ≤ capacity N 0 := by simp [roots]
  have hsubroots (N : ℕ) : roots N ⊆ A N := by
    apply Finset.range_mono
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hq : q N 0 = 0 := by simp [q, Set.projIcc]
    rw [hq]
    linarith
  let test := fun (x : ℝ) (ω : RootIndexed.StepField ℕ ℕ ℝ) (p : RootIndexed.TreeNode ℕ ℕ) =>
    (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤ x
  let S := fun (N : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N) initial id id (H N) ω
  let C := fun N : ℕ => {ω | ∃ n ≤ H N, (K N n ω).card < capacity N n}
  let D₁ := fun N : ℕ => {ω | 1 ≤ ((K N (H N) ω).filter (test (a N*(g N-η)) ω)).card}
  let D₂ := fun N : ℕ => {ω | capacity N (H N) ≤ ((K N (H N) ω).filter (test (a N*(g N+h (q N (H N))-η)) ω)).card}
  let E₁ := fun N : ℕ => {ω | 1 ≤ ((S N ω).filter (test (a N*(g N-η)) ω)).card}
  let E₂ := fun N : ℕ => {ω | capacity N (H N) ≤ ((S N ω).filter (test (a N*(g N+h (q N (H N))-η)) ω)).card}
  have hC : (∑' N : ℕ, M₀ (C N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hpop
    apply tsum_le_tsum
    intro N
    apply measure_mono
    intro ω hω
    obtain ⟨n,hn,hbad⟩ := hω
    exact ⟨⟨n,by have := hH N; omega⟩,not_lt_of_ge hbad.le⟩
  have hthreshold (N : ℕ) : threshold N = (fun j : ℕ => a N * (-h 0 + ε + h (q N j) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((q N j):ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))) := by
    funext j
    dsimp only [threshold]
    rw [hu]
    ring
  have hsumD : (∑' N : ℕ, M₀ (D₁ N ∪ D₂ N)) ≠ ∞ := by
    apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union M₀ _ (fun _ => ∅) _ hguard (by simp)
    apply Eventually.of_forall
    intro N ω hω
    apply Or.inl
    dsimp only [D₁,D₂,K] at hω
    rw [hthreshold] at hω
    dsimp only at hω ⊢
    rcases hω with hω | hω
    · intro hh
      change 1 ≤ _ at hω
      have hle := hω
      rw [show _ = 0 from hh.1] at hle
      exact (Nat.not_succ_le_zero 0) hle
    · intro hh
      change capacity N (H N) ≤ _ at hω
      exact (not_lt_of_ge hω) hh.2
  have hD₁ : (∑' N : ℕ, M₀ (D₁ N)) ≠ ∞ := ne_top_of_le_ne_top hsumD
    (tsum_le_tsum fun N => measure_mono Set.subset_union_left)
  have hD₂ : (∑' N : ℕ, M₀ (D₂ N)) ≠ ∞ := ne_top_of_le_ne_top hsumD
    (tsum_le_tsum fun N => measure_mono Set.subset_union_right)
  have hE₁ : (∑' N : ℕ, M₀ (E₁ N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∑' N : ℕ, (M₀ (C N)+M₀ (D₁ N)))
    · rw [tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hC,hD₁⟩
    · apply tsum_le_tsum
      intro N
      exact measure_selectedSublevel_overcount_le μ hb (capacity N) (roots N) (A N) (hroots N) (hsubroots N)
        (threshold N) (H N) 1 (a N*(g N-η))
  have hE₂ : (∑' N : ℕ, M₀ (E₂ N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∑' N : ℕ, (M₀ (C N)+M₀ (D₂ N)))
    · rw [tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hC,hD₂⟩
    · apply tsum_le_tsum
      intro N
      exact measure_selectedSublevel_overcount_le μ hb (capacity N) (roots N) (A N) (hroots N) (hsubroots N)
        (threshold N) (H N) (capacity N (H N)) (a N*(g N+h (q N (H N))-η))
  apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union M₀ E₁ E₂ _ hE₁ hE₂
  apply Eventually.of_forall
  intro N ω hω
  exact hω



theorem tsum_measure_selected_endpoint_lower_failure_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (hpos : ∀ t, 0 < h t) (η : ℝ) (hη : 0 < η)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let initial : ℕ → ℝ := fun _ => 0
    let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
    let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
    let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
    let roots := fun N => Finset.range (capacity N 0)
    let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    (∑' N : ℕ, M₀ {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N)
          initial id id N ω
      0 < (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤
        a N*(g-η))).card ∨
      capacity N N ≤ (S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤
        a N*(g+h 1-η))).card}) ≠ ∞ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,hguard⟩ :=
    RootIndexed.CausalPopulation.exists_tsum_measure_large_root_guarded_endpoint_failure_ne_top
      μ hb hcenter hvar hEscape h hpos η hη
  obtain ⟨upper,hu,hpop⟩ :=
    RootIndexed.CausalPopulation.exists_tsum_measure_sublevelPopulation_capacity_failure_ne_top
      μ hb hcenter hvar hEscape h ε hε hεh hε4 (htail _ (by positivity))
  dsimp only
  let initial : ℕ → ℝ := fun _ => 0
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let q := fun N k : ℕ => Set.projIcc 0 1 zero_le_one ((k:ℝ)/N)
  let capacity := fun N k : ℕ => ⌊Real.exp (a N*h (q N k))⌋₊
  let roots := fun N => Finset.range (capacity N 0)
  let A := fun N => Finset.range ⌊Real.exp (a N*(h 0+2*ε))⌋₊
  let M₀ := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let threshold := fun N k : ℕ => upper (q N k)*a N
  let K := fun N => RootIndexed.CausalPopulation.selectedBy (RootIndexed.initialPopulation (α:=ℕ) (A N))
    (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) initial (threshold N))
    (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) initial (threshold N))
  have hroots (N : ℕ) : (roots N).card ≤ capacity N 0 := by simp [roots]
  have hsubroots (N : ℕ) : roots N ⊆ A N := by
    apply Finset.range_mono
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hq : q N 0 = 0 := by simp [q, Set.projIcc]
    rw [hq]
    linarith
  let test := fun (x : ℝ) (ω : RootIndexed.StepField ℕ ℕ ℝ) (p : RootIndexed.TreeNode ℕ ℕ) =>
    (RootIndexed.BranchingWalk.ofStepField initial ω).position id p.1 p.2 ≤ x
  let S := fun (N : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity N) (roots N) initial id id N ω
  let C := fun N : ℕ => {ω | ∃ n ≤ N, (K N n ω).card < capacity N n}
  let D₁ := fun N : ℕ => {ω | 1 ≤ ((K N N ω).filter (test (a N*(g-η)) ω)).card}
  let D₂ := fun N : ℕ => {ω | capacity N N ≤ ((K N N ω).filter (test (a N*(g+h 1-η)) ω)).card}
  let E₁ := fun N : ℕ => {ω | 1 ≤ ((S N ω).filter (test (a N*(g-η)) ω)).card}
  let E₂ := fun N : ℕ => {ω | capacity N N ≤ ((S N ω).filter (test (a N*(g+h 1-η)) ω)).card}
  have hC : (∑' N : ℕ, M₀ (C N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hpop
    apply tsum_le_tsum
    intro N
    apply measure_mono
    intro ω hω
    obtain ⟨n,hn,hbad⟩ := hω
    exact ⟨⟨n,by omega⟩,not_lt_of_ge hbad.le⟩
  have hthreshold (N : ℕ) : threshold N = (fun j : ℕ => a N * (-h 0 + ε + h (q N j) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((q N j):ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))) := by
    funext j
    dsimp only [threshold]
    rw [hu]
    ring
  have hsumD : (∑' N : ℕ, M₀ (D₁ N ∪ D₂ N)) ≠ ∞ := by
    apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union M₀ _ (fun _ => ∅) _ hguard (by simp)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    intro ω hω
    apply Or.inl
    have hq : q N N = (1:unitInterval) := by
      dsimp only [q]
      rw [div_self (by exact_mod_cast Nat.ne_of_gt hN : (N:ℝ) ≠ 0)]
      simp
    dsimp only [D₁,D₂,K] at hω
    rw [hthreshold] at hω
    dsimp only at hω ⊢
    rcases hω with hω | hω
    · intro hh
      change 1 ≤ _ at hω
      have hle := hω
      rw [show _ = 0 from hh.1] at hle
      exact (Nat.not_succ_le_zero 0) hle
    · intro hh
      change capacity N N ≤ _ at hω
      have hcap : capacity N N = ⌊Real.exp (a N*h 1)⌋₊ := by
        dsimp only [capacity]
        rw [hq]
      rw [hcap] at hω
      exact (not_lt_of_ge hω) hh.2
  have hD₁ : (∑' N : ℕ, M₀ (D₁ N)) ≠ ∞ := ne_top_of_le_ne_top hsumD
    (tsum_le_tsum fun N => measure_mono Set.subset_union_left)
  have hD₂ : (∑' N : ℕ, M₀ (D₂ N)) ≠ ∞ := ne_top_of_le_ne_top hsumD
    (tsum_le_tsum fun N => measure_mono Set.subset_union_right)
  have hE₁ : (∑' N : ℕ, M₀ (E₁ N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∑' N : ℕ, (M₀ (C N)+M₀ (D₁ N)))
    · rw [tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hC,hD₁⟩
    · apply tsum_le_tsum
      intro N
      exact measure_selectedSublevel_overcount_le μ hb (capacity N) (roots N) (A N) (hroots N) (hsubroots N)
        (threshold N) N 1 (a N*(g-η))
  have hE₂ : (∑' N : ℕ, M₀ (E₂ N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∑' N : ℕ, (M₀ (C N)+M₀ (D₂ N)))
    · rw [tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hC,hD₂⟩
    · apply tsum_le_tsum
      intro N
      exact measure_selectedSublevel_overcount_le μ hb (capacity N) (roots N) (A N) (hroots N) (hsubroots N)
        (threshold N) N (capacity N N) (a N*(g+h 1-η))
  apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union M₀ E₁ E₂ _ hE₁ hE₂
  apply Eventually.of_forall
  intro N ω hω
  exact hω

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
