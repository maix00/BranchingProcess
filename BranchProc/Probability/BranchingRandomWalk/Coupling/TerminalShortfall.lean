/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.ForwardBarrierTrajectory
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.CubicScaleLower
public import BranchProc.MeasureTheory.Measure.EventLimits
public import BranchProc.Analysis.Asymptotics.Power.PolynomialExponential
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.TerminalEnvelope
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.ShiftedTerminal

/-!
# Terminal sublevel population shortfall

For the reflected critical-rate branching-selection process, transfer the
almost sure auxiliary population lower bound to a vanishing terminal sublevel
shortfall probability for the actual selected population. This establishes
one estimate towards Mallein, arXiv:1502.07390v3, Theorem 4.2, not the full
endpoint theorem.
-/
@[expose] public section

open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
open scoped _root_.Classical _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- Every guarded particle at a positive generation satisfies the barrier. -/
theorem guardedSelected_filter_eq
    (field : RootIndexed.StepField ℕ ℕ ℝ) (A : Finset ℕ)
    (threshold : ℕ → ℝ) (n : ℕ) :
    let init := RootIndexed.initialPopulation (α:=ℕ) A
    let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
    let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold
    let S := selectedBy init keep hf (n+1) field
    S.filter (fun q => (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ threshold (n+1)) = S := by
  dsimp only
  apply Finset.filter_eq_self.mpr
  intro q hq
  have hm := (mem_selectedBy_succ _ _ _ n field q).mp hq
  have hd := Combinatorics.Branching.Population.childrenAtGeneration_depth n _ field q hm.1
  have hp := hm.2.2
  change RootIndexed.observedPositionAtGeneration (fun _ : ℕ => 0) id id (n+1) field q ≤ threshold (n+1) at hp
  rw [RootIndexed.observedPositionAtGeneration_eq _ _ _ _ _ _ hd] at hp
  exact hp

/-- An almost sure eventual population lower bound yields a vanishing
probability of terminal sublevel shortfall. -/
theorem tendsto_guardedSelected_shortfall_zero
    (Q : Measure (RootIndexed.StepField ℕ ℕ ℝ)) [IsFiniteMeasure Q]
    (A : ℕ → Finset ℕ) (threshold : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (K : ℕ → RootIndexed.StepField ℕ ℕ ℝ → Finset (RootIndexed.TreeNode ℕ ℕ))
    (hK : ∀ n, K n =
      let init := RootIndexed.initialPopulation (α:=ℕ) (A n)
      let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n)
      let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
        (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
          (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n)
      selectedBy init keep hf n)
    (h : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, m n ≤ (K n ω).card) :
    Tendsto (fun n => Q {ω | ((K n ω).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n n)).card < m n})
      atTop (𝓝 0) := by
  have hKm (n : ℕ) : Measurable (K n) := by
    rw [hK n]
    exact (selectedBy_adapted _ _ _ (RootIndexed.locallyFinitePositionSublevel_adapted
      (α:=ℕ) (fun _ : ℕ => 0) (threshold n)) n).mono (RootIndexed.stepFiltration.le n) le_rfl
  have hfilter : ∀ᶠ n : ℕ in atTop, ∀ ω, (K n ω).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n n) = K n ω := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    cases n with
    | zero => omega
    | succ k =>
      intro ω
      rw [hK (k+1)]
      exact guardedSelected_filter_eq ω (A (k+1)) (threshold (k+1)) k
  have h0 : Tendsto (fun n => Q {ω | (K n ω).card < m n}) atTop (𝓝 0) := by
    apply BranchProc.MeasureTheory.tendsto_measure_zero_of_ae_eventually_notMem
    · intro n
      exact measurableSet_lt ((measurable_of_countable Finset.card).comp (hKm n)) measurable_const
    · filter_upwards [h] with ω hw
      filter_upwards [hw] with n hn
      exact not_lt_of_ge hn
  apply h0.congr'
  filter_upwards [hfilter] with n hn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,hn]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The smaller-root auxiliary population attains the terminal cubic-scale
count with probability tending to one. -/
theorem exists_tendsto_guarded_cubic_terminal_shortfall
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let A := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊
      let K := fun n : ℕ => selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) (A n))
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n))
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n)) n
      Tendsto (fun n => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((K n ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n n)).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊}) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    symm
    exact div_self (by exact_mod_cast Nat.ne_of_gt hn)
  obtain ⟨ε,hε,h3ε,h2ε,hpop⟩ := ae_eventually_small_root_guarded_population_gt μ hb hcenter hvar
    hEscape h hpos η hη (v:=1) (by norm_num) id (Eventually.of_forall fun _ => le_rfl) ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  let threshold : ℕ → ℕ → ℝ := fun n k => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  let A : ℕ → Finset ℕ := fun n => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊
  let m : ℕ → ℕ := fun n => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊
  let K := fun n : ℕ => selectedBy
    (RootIndexed.initialPopulation (α:=ℕ) (A n))
    (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n))
    (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n)) n
  exact tendsto_guardedSelected_shortfall_zero (RootIndexed.stepFieldLaw (Root := ℕ) μ)
    A threshold m K (fun n => rfl) (by
      filter_upwards [hpop] with ω hw
      filter_upwards [hw] with n hn
      dsimp only [id] at hn
      have hm : (⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊ : ℝ) ≤
          Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η)) := Nat.floor_le (Real.exp_pos _).le
      have hm' := (ENNReal.ofReal_le_ofReal hm).trans hn.le
      have hnat : (↑(m n):ENNReal) ≤ (↑((K n ω).card):ENNReal) := by
        rw [← ENNReal.ofReal_natCast]
        exact hm'
      exact_mod_cast hnat)

noncomputable local instance : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ

set_option maxHeartbeats 4000000 in
/-- The actual selected population attains the terminal cubic-scale sublevel
count with probability tending to one. -/
theorem exists_tendsto_selected_cubic_terminal_shortfall
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n n)).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,h3ε,h2ε,hguard⟩ := exists_tendsto_guarded_cubic_terminal_shortfall μ hb hcenter hvar
    hEscape h hpos η hη htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  obtain ⟨upper,hu,hbound⟩ := exists_eventually_measure_selectedSublevel_shortfall_le_at_cubic_scale
    μ hb hcenter hvar hEscape h hpos hε (by linarith)
  have hth (n k : ℕ) : (n:ℝ)^(1/3:ℝ) * upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) =
    (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) := by
    rw [hu]
    unfold realPotential
    congr 1
    ring
  dsimp only at hguard ⊢
  apply BranchProc.MeasureTheory.tendsto_measure_shortfall_zero_of_eventually_le
    (p := fun n : ℕ => ((2*n+1:ℕ):ENNReal) *
      ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))))
    _ _ _ (BranchProc.Asymptotics.tendsto_cubic_exponential_budget_zero hε) hguard
  filter_upwards [hbound] with n hn
  dsimp only at hn
  have hroots : Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊ ⊆
      Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊ := by
    apply Finset.range_subset_range.mpr
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hh := hn _ hroots ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊
    ((n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((n:ℝ)/n)))
  simp only [hth] at hh
  exact hh

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open scoped _root_.Classical _root_.Topology _root_.ENNReal
noncomputable local instance : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000 in
/-- Transfer the overload comparison to any horizon bounded by the reference horizon. -/
theorem exists_eventually_measure_selectedSublevel_shortfall_le_at_cubic_scale_horizon
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization (⟨id,measurable_id⟩ : Potential ℝ) μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (h : C(unitInterval, ℝ)) (hh : ∀ t, 0 < h t)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < h 0 / 2)
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n) :
    ∃ upper : C(unitInterval,ℝ),
      (∀ t : unitInterval, upper t = -h 0 + ε + h t +
        Real.pi^2/2 * (∫ s in (0:ℝ)..(t:ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) *
          (∫ x, x^2 ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ)) ∧
      ∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let m := ⌊Real.exp (a*(h 0-2*ε))⌋₊
        let threshold := fun k : ℕ => a*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))
        let init := RootIndexed.initialPopulation (α:=ℕ) (Finset.range m)
        let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
        let hf := @RootIndexed.locallyFinitePositionSublevel_finite (ℕ) ℕ
          (@instDecidableEqProd (ℕ) (TreeNode ℕ) (Classical.decEq (ℕ))
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold

        let capacity := fun k : ℕ => ⌊Real.exp (a*h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
        let K := RootIndexed.CausalPopulation.selectedBy init keep hf
        let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
        ∀ (roots : Finset ℕ), Finset.range m ⊆ roots → ∀ (j : ℕ) (x : ℝ),
        Q {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots (fun _ => 0) id id (horizon n) ω).filter
          fun q => (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ x).card < j} ≤
          ((2*n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(-ε/2))) +
          Q {ω | ((K (horizon n) ω).filter fun q =>
            (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ x).card < j} := by
  obtain ⟨upper,hu,hover⟩ :=
    RootIndexed.CausalPopulation.exists_eventually_measure_finsetRootPositionSublevelCapacityOverload_le_exp_at_cubic_scale
      μ hboundary hcenter hvar hEscape h hh hε hεh
  refine ⟨upper,hu,?_⟩
  filter_upwards [hover, hhorizon] with n hn hN
  dsimp only at hn ⊢
  intro roots hr j x
  refine (measure_selectedSublevel_shortfall_le μ hboundary _ roots _ hr
    (fun k : ℕ => (n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))) (horizon n) j x).trans ?_
  apply add_le_add _ le_rfl
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  obtain ⟨k,hk,hbad⟩ := hω
  exact ⟨k,hk.trans hN,hbad⟩

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
open scoped _root_.Classical _root_.Topology _root_.ENNReal
/-- The guarded population shortfall tends to zero at an eventually positive horizon. -/
theorem tendsto_guardedSelected_shortfall_zero_horizon
    (Q : Measure (RootIndexed.StepField ℕ ℕ ℝ)) [IsFiniteMeasure Q]
    (A : ℕ → Finset ℕ) (threshold : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (horizon : ℕ → ℕ) (hpositive : ∀ᶠ n in atTop, 0 < horizon n)
    (K : ℕ → RootIndexed.StepField ℕ ℕ ℝ → Finset (RootIndexed.TreeNode ℕ ℕ))
    (hK : ∀ n, K n =
      let init := RootIndexed.initialPopulation (α:=ℕ) (A n)
      let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n)
      let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
        (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
          (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n)
      selectedBy init keep hf (horizon n))
    (h : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, m n ≤ (K n ω).card) :
    Tendsto (fun n => Q {ω | ((K n ω).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n))).card < m n})
      atTop (𝓝 0) := by
  have hKm (n : ℕ) : Measurable (K n) := by
    rw [hK n]
    exact (selectedBy_adapted _ _ _ (RootIndexed.locallyFinitePositionSublevel_adapted
      (α:=ℕ) (fun _ : ℕ => 0) (threshold n)) (horizon n)).mono (RootIndexed.stepFiltration.le (horizon n)) le_rfl
  have hfilter : ∀ᶠ n : ℕ in atTop, ∀ ω, (K n ω).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n)) = K n ω := by
    filter_upwards [hpositive] with n hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    intro ω
    rw [hK n]
    simp only [hk]
    exact guardedSelected_filter_eq ω (A n) (threshold n) k
  have h0 : Tendsto (fun n => Q {ω | (K n ω).card < m n}) atTop (𝓝 0) := by
    apply BranchProc.MeasureTheory.tendsto_measure_zero_of_ae_eventually_notMem
    · intro n
      exact measurableSet_lt ((measurable_of_countable Finset.card).comp (hKm n)) measurable_const
    · filter_upwards [h] with ω hw
      filter_upwards [hw] with n hn
      exact not_lt_of_ge hn
  apply h0.congr'
  filter_upwards [hfilter] with n hn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,hn]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
open scoped _root_.Classical _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The cubic-scale guarded lower bound holds at an asymptotically proportional horizon. -/
theorem exists_tendsto_guarded_cubic_shortfall_horizon
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (hpositive : ∀ᶠ n in atTop, 0 < horizon n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let A := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊
      let K := fun n : ℕ => selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) (A n))
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n))
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n)) (horizon n)
      Tendsto (fun n => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((K n ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n))).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,h3ε,h2ε,hpop⟩ := ae_eventually_small_root_guarded_population_gt μ hb hcenter hvar
    hEscape h hpos η hη hv horizon hhorizon ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  let threshold : ℕ → ℕ → ℝ := fun n k => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  let A : ℕ → Finset ℕ := fun n => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊
  let m : ℕ → ℕ := fun n => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊
  let K := fun n : ℕ => selectedBy
    (RootIndexed.initialPopulation (α:=ℕ) (A n))
    (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n))
    (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n)) (horizon n)
  exact tendsto_guardedSelected_shortfall_zero_horizon (RootIndexed.stepFieldLaw (Root := ℕ) μ)
    A threshold m horizon hpositive K (fun n => rfl) (by
      filter_upwards [hpop] with ω hw
      filter_upwards [hw] with n hn
      dsimp only [id] at hn
      have hm : (⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊ : ℝ) ≤
          Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η)) := Nat.floor_le (Real.exp_pos _).le
      have hm' := (ENNReal.ofReal_le_ofReal hm).trans hn.le
      have hnat : (↑(m n):ENNReal) ≤ (↑((K n ω).card):ENNReal) := by
        rw [← ENNReal.ofReal_natCast]
        exact hm'
      exact_mod_cast hnat)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
open scoped _root_.Classical _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
noncomputable local instance : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ
set_option maxHeartbeats 4000000 in
/-- The actual selected population inherits the cubic-scale sublevel lower bound at such a horizon. -/
theorem exists_tendsto_selected_cubic_shortfall_horizon
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (hpositive : ∀ᶠ n in atTop, 0 < horizon n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n))).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,h3ε,h2ε,hguard⟩ := exists_tendsto_guarded_cubic_shortfall_horizon μ hb hcenter hvar
    hEscape h hpos η hη hv horizon hhorizon hpositive ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  obtain ⟨upper,hu,hbound⟩ := exists_eventually_measure_selectedSublevel_shortfall_le_at_cubic_scale_horizon
    μ hb hcenter hvar hEscape h hpos hε (by linarith) horizon hhorizon
  have hth (n k : ℕ) : (n:ℝ)^(1/3:ℝ) * upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) =
    (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) := by
    rw [hu]
    unfold realPotential
    congr 1
    ring
  dsimp only at hguard ⊢
  apply BranchProc.MeasureTheory.tendsto_measure_shortfall_zero_of_eventually_le
    (p := fun n : ℕ => ((2*n+1:ℕ):ENNReal) *
      ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))))
    _ _ _ (BranchProc.Asymptotics.tendsto_cubic_exponential_budget_zero hε) hguard
  filter_upwards [hbound] with n hn
  dsimp only at hn
  have hroots : Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊ ⊆
      Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊ := by
    apply Finset.range_subset_range.mpr
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hh := hn _ hroots ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊
    ((n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)))
  simp only [hth] at hh
  exact hh

/-- The sublevel count bound at the start of a terminal growth window. -/
theorem exists_tendsto_selected_cubic_shortfall_before_terminal_window
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (ζ : ℝ) (hζ : 0 < ζ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let horizon := fun n : ℕ => n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n))).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊}) atTop (𝓝 0) := by
  have hh := BranchProc.Asymptotics.eventually_cubic_terminal_window ζ hζ
  exact exists_tendsto_selected_cubic_shortfall_horizon μ hb hcenter hvar hEscape h hpos η hη
    (v := 1) (by norm_num) _ (Filter.Eventually.of_forall fun n => Nat.sub_le n _)
    (hh.mono fun n hn => Nat.sub_pos_of_lt hn.2)
    (by simpa using BranchProc.Asymptotics.tendsto_cubic_terminal_window_ratio ζ hζ) htail

/-- Continuity gives a uniform lower profile bound throughout the shrinking terminal window. -/
theorem eventually_terminal_window_profile_lower (h : C(unitInterval,ℝ)) (η ζ : ℝ) (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i ≤ n → h 1-η ≤ h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)) := by
  have hp : Continuous (fun x : ℝ => h (Set.projIcc 0 1 zero_le_one x)) :=
    h.continuous.comp (continuous_projIcc)
  have h1 : h (Set.projIcc 0 1 zero_le_one (1:ℝ)) = h 1 := by
    congr 1
    ext
    simp
  have ht : Tendsto (fun x : ℝ => h (Set.projIcc 0 1 zero_le_one x)) (𝓝 1) (𝓝 (h 1)) := by
    rw [← h1]; exact hp.continuousAt
  obtain ⟨δ,hδ,hnear⟩ := Metric.tendsto_nhds_nhds.mp ht η hη
  have hratio := (BranchProc.Asymptotics.tendsto_cubic_terminal_window_ratio ζ hζ).eventually
    (Ioi_mem_nhds (show 1-δ < (1:ℝ) by linarith))
  filter_upwards [hratio,BranchProc.Asymptotics.eventually_cubic_terminal_window ζ hζ] with n hn hwin i hi hin
  have hnpos : (0:ℝ)<n := by exact_mod_cast (lt_trans hwin.1 hwin.2)
  have hlow : 1-δ < (i:ℝ)/n := hn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hi) hnpos.le)
  have hu : (i:ℝ)/n ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hin)
  have hd : dist ((i:ℝ)/n) 1 < δ := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu)]; linarith
  have hh := hnear hd
  rw [Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).1]

open BranchProc.Asymptotics
/-- The shrinking terminal window approaches its limiting positive-proportion time. -/
theorem eventually_proportional_horizon_window_profile_near (h : C(unitInterval,ℝ))
    (ζ : ℝ) (hζ : 0 < ζ) (η : ℝ) (hη : 0 < η)
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i ≤ H n →
      |h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))-h v| < η := by
  have hp : Continuous (fun x : ℝ => h (Set.projIcc 0 1 zero_le_one x)) :=
    h.continuous.comp continuous_projIcc
  have hpv : h (Set.projIcc 0 1 zero_le_one (v:ℝ)) = h v := by
    congr 1
    ext
    simp
  have ht' : Tendsto (fun x : ℝ => h (Set.projIcc 0 1 zero_le_one x)) (𝓝 (v:ℝ)) (𝓝 (h v)) := by
    rw [← hpv]; exact hp.continuousAt
  obtain ⟨δ,hδ,hnear⟩ := Metric.tendsto_nhds_nhds.mp ht' η hη
  have hsub := tendsto_proportional_horizon_sub_cubicWindow ζ hζ H (v:ℝ) hv ht
  filter_upwards [(tendsto_order.1 hsub).1 ((v:ℝ)-δ) (by linarith),
    (tendsto_order.1 ht).2 ((v:ℝ)+δ) (by linarith),eventually_gt_atTop (0:ℕ)] with n hn₁ hn₂ hn i hi hj
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlo : (v:ℝ)-δ < (i:ℝ)/n := hn₁.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hi) hnR.le)
  have hup : (i:ℝ)/n < (v:ℝ)+δ := (div_le_div_of_nonneg_right (by exact_mod_cast hj) hnR.le).trans_lt hn₂
  have hd : dist ((i:ℝ)/n) (v:ℝ) < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  simpa only [Real.dist_eq] using hnear hd


/-- At a positive proportional horizon, a strict terminal backward slope
gives the same rounded capacity envelope around the limiting endpoint. -/
theorem eventually_proportional_horizon_geometry (h : C(unitInterval,ℝ)) (η ζ c d : ℝ)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hcd : c < d)
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ)))
    (hH : η < h v) (hmargin : η < ζ*c)
    (hslope : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < H n →
      (n:ℝ)^(1/3:ℝ)*(h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-
        h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c) :
    let k := fun n : ℕ => ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
    let L := fun n : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊
    let C := fun n i : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)))⌋₊
    ∀ᶠ n in atTop, (∀ i, H n-k n ≤ i → i ≤ H n → L n ≤ C n i) ∧
      (C n (H n):ℝ) ≤ (Real.exp d)^(k n)*(L n:ℝ) ∧
      ∀ i, H n-k n ≤ i → i ≤ H n → (C n (H n):ℝ) ≤ (Real.exp d)^(H n-i)*(C n i:ℝ) := by
  dsimp only
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let e := (ζ*c-η)/2
  have he : 0 < e := by dsimp [e]; linarith
  have ha : Tendsto a atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hstart := eventually_terminal_capacity_le_of_growth a ha ζ (η+e) (h v+e) c d hζ hc hcd
    (by dsimp [e]; linarith) (by linarith)
  rw [show h v+e-(η+e)=h v-η by ring] at hstart
  have hslack := eventually_exp_roundingSlack a ha c d (h v-η) hcd (sub_pos.mpr hH)
  have hnear := eventually_proportional_horizon_window_profile_near h ζ hζ η hη H v hv ht
  have hnear' := eventually_proportional_horizon_window_profile_near h ζ hζ e he H v hv ht
  filter_upwards [hstart,hslack,hslope,hnear,hnear'] with n hst hsl hs hl hu
  have hlow (i : ℕ) (hi : H n-⌊ζ*a n⌋₊ ≤ i) (hj : i ≤ H n) :
      h v-η ≤ h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)) := by
    linarith [(abs_lt.mp (hl i hi hj)).1]
  have hupper : h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n)) ≤ h v+e := by
    linarith [(abs_lt.mp (hu (H n) (Nat.sub_le _ _) le_rfl)).2]
  refine ⟨?_,?_,?_⟩
  · intro i hi hj
    exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlow i hi hj) (by positivity)))
  · refine (Nat.cast_le (α:=ℝ).mpr (Nat.floor_mono (Real.exp_le_exp.mpr ?_))).trans hst
    exact mul_le_mul_of_nonneg_left hupper (by positivity)
  · intro i hi hj
    by_cases hij : i = H n
    · subst i; simp
    · have hlt := lt_of_le_of_ne hj hij
      exact floor_exp_le_pow_mul_floor_exp_of_terminalSlope (a n) c d
        (fun j => h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))) (H n) i hlt hcd.le
        (hs i hi hlt) (hsl _ (hlow i hi hj))



/-- A strict terminal backward slope and continuity ensure the rounded capacity envelope. -/
theorem eventually_terminal_geometry (h : C(unitInterval,ℝ)) (η ζ c d : ℝ)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hcd : c < d)
    (hH : η < h 1) (hmargin : η < ζ*c)
    (hslope : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c) :
    let k := fun n : ℕ => ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
    let L := fun n : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊
    let C := fun n i : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)))⌋₊
    ∀ᶠ n in atTop, (∀ i, n-k n ≤ i → i ≤ n → L n ≤ C n i) ∧
      (C n n:ℝ) ≤ (Real.exp d)^(k n)*(L n:ℝ) ∧
      ∀ i, n-k n ≤ i → i ≤ n → (C n n:ℝ) ≤ (Real.exp d)^(n-i)*(C n i:ℝ) := by
  dsimp only
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  have ha : Tendsto a atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hstart := eventually_terminal_capacity_le_of_growth a ha ζ η (h 1) c d hζ hc hcd hmargin hH
  have hslack := eventually_exp_roundingSlack a ha c d (h 1-η) hcd (sub_pos.mpr hH)
  filter_upwards [hstart,hslack,hslope,eventually_terminal_window_profile_lower h η ζ hη hζ,
    BranchProc.Asymptotics.eventually_cubic_terminal_window ζ hζ] with n hst hsl hs hl hw
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_trans hw.1 hw.2))
  have hend : h (Set.projIcc 0 1 zero_le_one ((n:ℝ)/n)) = h 1 := by simp [hn]
  refine ⟨?_,?_,?_⟩
  · intro i hi hj
    exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl i hi hj) (by positivity)))
  · rw [hend]; exact hst
  · intro i hi hj
    by_cases hij : i = n
    · subst i; simp
    · have hlt := lt_of_le_of_ne hj hij
      have hs' := hs i hi hlt
      have hsl' := hsl _ (hl i hi hj)
      rw [hend]
      have hb := floor_exp_le_pow_mul_floor_exp_of_terminalSlope (a n) c d
        (fun j => h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))) n i hlt hcd.le
        (by rw [hend]; exact hs') hsl'
      rw [hend] at hb
      exact hb

/-- Under the strict terminal backward slope condition, terminal underfill and excessive
positions have vanishing probability for the actual recursively selected population. -/
theorem exists_tendsto_terminal_failure_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (ζ : ℝ) (hζ : 0 < ζ)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hηH : η < h 1) (hmargin : η < ζ*c)
    (hslope : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let horizon := fun n : ℕ => n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card < capacity n n ∨
          ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          threshold n (horizon n)+M*(⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) <
            RootIndexed.position (fun _ => 0) id ω q.1 q.2}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hε0,hεη,hsmall⟩ := exists_tendsto_selected_cubic_shortfall_before_terminal_window
    μ hb hcenter hvar hEscape h hpos η hη ζ hζ htail
  refine ⟨ε,hε,hε0,hεη,?_⟩
  dsimp only at hsmall ⊢
  let k := fun n : ℕ => ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
  let L := fun n : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊
  let C := fun n i : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
  let m := fun n : ℕ => n-k n-1
  let b := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one (((n-k n:ℕ):ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((n-k n:ℕ):ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  have hw := BranchProc.Asymptotics.eventually_cubic_terminal_window ζ hζ
  have hmk : ∀ᶠ n in atTop, m n+1=n-k n ∧ m n+1+k n=n := by
    filter_upwards [hw] with n hn
    dsimp [m,k] at *
    omega
  have hgeom := eventually_terminal_geometry h η ζ c d hη hζ hc hcd hηH hmargin hslope
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hL : ∀ᶠ n : ℕ in atTop, Real.exp ((h 1-η)*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ) := by
    have ht := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const (sub_pos.mpr hηH))
    filter_upwards [ht.eventually (eventually_ge_atTop (2:ℝ))] with n hn
    dsimp [L] at *
    rw [mul_comm (h 1-η)]
    linarith [Nat.lt_floor_add_one (Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η)))]
  have hg : ∀ᶠ n in atTop, (roots n).card ≤ C n 0 ∧ 0 < k n ∧ 0 < L n ∧
      (∀ j ≤ k n, L n ≤ C n (m n+1+j)) ∧
      (C n (m n+1+k n):ℝ) ≤ Real.exp d^(k n)*L n ∧
      ∀ j ≤ k n, (C n (m n+1+k n):ℝ) ≤ Real.exp d^(k n-j)*(C n (m n+1+j):ℝ) := by
    filter_upwards [hw,hmk,hgeom,hL] with n hn hm hg hl
    obtain ⟨hm1,hm2⟩ := hm
    change (∀ i, n-k n ≤ i → i ≤ n → L n ≤ C n i) ∧ (C n n:ℝ) ≤ Real.exp d^(k n)*(L n:ℝ) ∧ ∀ i, n-k n ≤ i → i ≤ n → (C n n:ℝ) ≤ Real.exp d^(n-i)*(C n i:ℝ) at hg
    obtain ⟨hcap,hstart,henv⟩ := hg
    refine ⟨?_,hn.1,?_,?_,?_,?_⟩
    · simp [roots,C]
    · exact_mod_cast (show (0:ℝ)<L n by linarith [Real.exp_pos ((h 1-η)*(n:ℝ)^(1/3:ℝ))])
    · intro j hj
      exact hcap _ (by omega) (by omega)
    · rw [hm2]; exact hstart
    · intro j hj
      rw [hm2]
      have he := henv (m n+1+j) (by omega) (by omega)
      rw [show n-(m n+1+j)=k n-j by omega] at he
      exact he
  have hsmall' : Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
        (fun _ => 0) id id (m n+1) ω).filter (fun q =>
        RootIndexed.position (fun _ => 0) id ω q.1 q.2 ≤ b n)).card < L n}) atTop (𝓝 0) := by
    apply hsmall.congr'
    filter_upwards [hmk] with n hn
    rw [hn.1]
    rfl
  have hd : (fun a b : RootIndexed.TreeNode ℕ ℕ => instDecidableEqProd a b) =
      (fun a b : RootIndexed.TreeNode ℕ ℕ => RootIndexed.orderedNodeDecidableEq a b) := Subsingleton.elim _ _
  have ht := RootIndexed.tendsto_terminal_control_failure_of_threshold_shortfall μ hlf S hS hbound M hedge
    C roots (fun _ _ => 0) m k L b (Real.exp d) (h 1-η) (sub_pos.mpr hηH) hrate
    (Real.one_le_exp (hc.le.trans hcd.le)) (hw.mono fun n hn => hn.2.le) hL hg (by rw [← hd]; exact hsmall')
  rw [← hd] at ht
  apply ht.congr'
  filter_upwards [hmk] with n hn
  rw [hn.2]

open Set
/-- The terminal-window corridor coefficient converges to its value at time one. -/
theorem tendsto_terminal_corridor_value (h : C(unitInterval, ℝ))
    (hpos : ∀ t, 0 < h t) (ζ : ℝ) (hζ : 0 < ζ) (ε K : ℝ) :
    Tendsto (fun n : ℕ => -h 0 + ε +
      h (Set.projIcc 0 1 zero_le_one (((n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n)) +
      K * (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n):unitInterval):ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) atTop
      (𝓝 (-h 0 + ε + h 1 + K * (∫ s in (0:ℝ)..1,
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))) := by
  let density : ℝ → ℝ := fun s => h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))
  have hd : Continuous density := (h.continuous.comp continuous_projIcc).rpow_const
    (fun s => Or.inl (hpos _).ne')
  let F : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, density s
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => hd.intervalIntegrable a b) 0
  let G : unitInterval → ℝ := fun t => -h 0 + ε + h t + K * F t
  have hG : Continuous G := (continuous_const.add h.continuous).add
    (continuous_const.mul (hF.comp continuous_subtype_val))
  have ht := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp
    (BranchProc.Asymptotics.tendsto_cubic_terminal_window_ratio ζ hζ)
  have hg := hG.continuousAt.tendsto.comp ht
  simpa [G,F,density, Function.comp_def] using hg
/-- The terminal growth window adds at most the prescribed spatial tolerance. -/
theorem eventually_terminal_threshold_le (h : C(unitInterval, ℝ))
    (hpos : ∀ t, 0 < h t) (ζ : ℝ) (hζ : 0 < ζ) (ε K M δ : ℝ)
    (hsmall : ε + |M| * ζ < δ) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
      h (Set.projIcc 0 1 zero_le_one (((n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n)) +
      K * (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n):unitInterval):ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) +
      M * (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) ≤
      (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 + K * (∫ s in (0:ℝ)..1,
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) := by
  have ht := tendsto_terminal_corridor_value h hpos ζ hζ ε K
  have hh : -h 0 + ε + h 1 + K * (∫ s in (0:ℝ)..1,
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) <
      -h 0 + h 1 + K * (∫ s in (0:ℝ)..1,
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ - |M| * ζ := by linarith
  filter_upwards [ht.eventually_lt_const hh] with n hn
  have hf : (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) ≤ ζ*(n:ℝ)^(1/3:ℝ) :=
    Nat.floor_le (by positivity)
  have hm : M * (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) ≤
      (n:ℝ)^(1/3:ℝ) * (|M| * ζ) := by
    calc
      _ ≤ |M| * (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
      _ ≤ |M| * (ζ*(n:ℝ)^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hf (abs_nonneg M)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hn.le
    (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity)
  linarith only [hm,hmul]
/-- The reflected upper endpoint bound and terminal filling hold in probability under
the terminal backward slope condition. -/
theorem tendsto_terminal_endpoint_failure_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card < capacity n n ∨
          ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) <
            RootIndexed.position (fun _ => 0) id ω q.1 q.2}) atTop (𝓝 0) := by
  let ζ := δ / (4 * (|M| + 1))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζM : |M| * ζ < δ/4 := by
    dsimp [ζ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(|M|+1))).2
    nlinarith
  let η := min (h 1/2) (min (ζ*c/2) (δ/2))
  have hη : 0 < η := by have hh := hpos 1; dsimp [η]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηH : η < h 1 := (min_le_left _ _).trans_lt (by linarith [hpos 1])
  have hm : η < ζ*c := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by nlinarith))
  have hηδ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε,hε,hε0,hεη,ht⟩ := exists_tendsto_terminal_failure_of_backward_slope
    μ hb hcenter hvar hEscape h hpos η hη ζ hζ hlf S hS hbound M c d hedge hc hcd hrate hηH hm
    (hslope ζ hζ) htail
  have hsmall : ε + |M| * ζ < δ := by linarith
  have hth := eventually_terminal_threshold_le h hpos ζ hζ ε
    (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) M δ hsmall
  dsimp only at ht ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hth] with n hn
  apply measure_mono
  intro ω hω
  rcases hω with hω | ⟨q,hq,hbad⟩
  · exact Or.inl hω
  · exact Or.inr ⟨q,hq,hn.trans_lt hbad⟩

set_option maxHeartbeats 4000000 in
/-- At an asymptotically proportional horizon, selected sublevel shortfall has a summable probability bound. -/
theorem exists_eventually_measure_selected_cubic_shortfall_horizon_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (hpositive : ∀ᶠ n in atTop, 0 < horizon n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      ∀ᶠ n : ℕ in atTop, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n))).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊} ≤
      ((2*n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))) +
      ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (-ε/2*(n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨ε,hε,h3ε,h2ε,hguard⟩ := eventually_measure_small_root_guarded_population_le μ hb hcenter hvar
    hEscape h hpos η hη hv horizon hhorizon ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  obtain ⟨upper,hu,hbound⟩ := exists_eventually_measure_selectedSublevel_shortfall_le_at_cubic_scale_horizon
    μ hb hcenter hvar hEscape h hpos hε (by linarith) horizon hhorizon
  have hth (n k : ℕ) : (n:ℝ)^(1/3:ℝ) * upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) =
    (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) := by
    rw [hu]
    unfold realPotential
    congr 1
    ring
  dsimp only at hguard ⊢
  filter_upwards [hbound,hguard,hpositive] with n hn hg hp
  dsimp only at hn
  have hroots : Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊ ⊆
      Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊ := by
    apply Finset.range_subset_range.mpr
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hh := hn _ hroots ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊
    ((n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)))
  simp only [hth] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  refine (measure_mono ?_).trans hg
  intro ω hw
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [hk] at hw ⊢
  have hf := guardedSelected_filter_eq ω (Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊)
    (fun j : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))) k
  dsimp only at hf
  rw [hf] at hw
  have hm : (⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊ : ℝ) ≤
      Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η)) := Nat.floor_le (by positivity)
  exact (show (_:ENNReal) ≤ (⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊:ℕ) from by exact_mod_cast hw.le).trans
    (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hm)

/-- The selected sublevel shortfall probabilities are summable at a proportional horizon. -/
theorem exists_summable_selected_cubic_shortfall_horizon
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (hpositive : ∀ᶠ n in atTop, 0 < horizon n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ).real
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ threshold n (horizon n))).card <
          ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊}) := by
  obtain ⟨ε,hε,hε0,hεη,hs⟩ := exists_eventually_measure_selected_cubic_shortfall_horizon_le
    μ hb hcenter hvar hEscape h hpos η hη hv horizon hhorizon hpositive ht htail
  refine ⟨ε,hε,hε0,hεη,?_⟩
  dsimp only at hs ⊢
  have hsum := (BranchProc.Asymptotics.summable_linear_mul_exp_neg_cubicRoot
    (show 0 < ε/2 by positivity)).mul_left 9
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [hs] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have heq : ((2*n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))) =
      ENNReal.ofReal (((2*n+1:ℕ):ℝ)*Real.exp (-ε/2*(n:ℝ)^(1/3:ℝ))) := by
    rw [show (n:ℝ)^(1/3:ℝ)*(-ε/2) = -ε/2*(n:ℝ)^(1/3:ℝ) by ring]
    rw [ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_natCast]
  rw [heq] at hn
  have hr := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)).mpr hn
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  refine hr.trans ?_
  push_cast
  have h : (2*(n:ℝ)+1)+8*((n:ℝ)+1) ≤ 9*(2*(n:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ = ((2*(n:ℝ)+1)+8*((n:ℝ)+1))*Real.exp (-(ε/2)*(n:ℝ)^(1/3:ℝ)) := by rw [neg_div]; ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

set_option maxHeartbeats 4000000 in
/-- At a proportional horizon the best reflected particle reaches the lower endpoint plus slack. -/
theorem exists_eventually_measure_selected_best_endpoint_shortfall_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let cutoff := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      ∀ᶠ n : ℕ in atTop, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ cutoff n)).card < 1} ≤
      ((2*n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))) +
      ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (-ε/2*(n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨ε,hε,h3ε,h2ε,hguard⟩ := eventually_measure_small_root_guarded_terminal_sublevel_le μ hb hcenter hvar
    hEscape h hpos η hη hv horizon hhorizon ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  obtain ⟨upper,hu,hbound⟩ := exists_eventually_measure_selectedSublevel_shortfall_le_at_cubic_scale_horizon
    μ hb hcenter hvar hEscape h hpos hε (by linarith) horizon hhorizon
  have hth (n k : ℕ) : (n:ℝ)^(1/3:ℝ) * upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) =
    (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) := by
    rw [hu]
    unfold realPotential
    congr 1
    ring
  dsimp only at hguard ⊢
  filter_upwards [hbound,hguard] with n hn hg
  dsimp only at hn
  have hroots : Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊ ⊆
      Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊ := by
    apply Finset.range_subset_range.mpr
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hh := hn _ hroots 1
    ((n:ℝ)^(1/3:ℝ) * (-h 0 + η +
      (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
      (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))))
  simp only [hth] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  refine (measure_mono ?_).trans hg
  intro ω hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  exact_mod_cast hw.le

/-- The failure of a selected particle to reach the lower endpoint bound is summable. -/
theorem exists_summable_selected_best_endpoint_shortfall
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let cutoff := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ).real
        {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ cutoff n)).card < 1}) := by
  obtain ⟨ε,hε,hε0,hεη,hs⟩ := exists_eventually_measure_selected_best_endpoint_shortfall_le
    μ hb hcenter hvar hEscape h hpos η hη hv horizon hhorizon ht htail
  refine ⟨ε,hε,hε0,hεη,?_⟩
  dsimp only at hs ⊢
  have hsum := (BranchProc.Asymptotics.summable_linear_mul_exp_neg_cubicRoot
    (show 0 < ε/2 by positivity)).mul_left 9
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [hs] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have heq : ((2*n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))) =
      ENNReal.ofReal (((2*n+1:ℕ):ℝ)*Real.exp (-ε/2*(n:ℝ)^(1/3:ℝ))) := by
    rw [show (n:ℝ)^(1/3:ℝ)*(-ε/2) = -ε/2*(n:ℝ)^(1/3:ℝ) by ring]
    rw [ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_natCast]
  rw [heq] at hn
  have hr := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)).mpr hn
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  refine hr.trans ?_
  push_cast
  have h : (2*(n:ℝ)+1)+8*((n:ℝ)+1) ≤ 9*(2*(n:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ = ((2*(n:ℝ)+1)+8*((n:ℝ)+1))*Real.exp (-(ε/2)*(n:ℝ)^(1/3:ℝ)) := by rw [neg_div]; ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

/-- At a proportional horizon, almost surely a selected particle eventually reaches the lower bound. -/
theorem ae_eventually_selected_best_endpoint_upper
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v:ℝ))
    (horizon : ℕ → ℕ) (hhorizon : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n : ℕ => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
      let cutoff := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ n : ℕ in atTop,
        ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω,
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ cutoff n := by
  obtain ⟨ε,hε,hε0,hεη,hs⟩ := exists_summable_selected_best_endpoint_shortfall
    μ hb hcenter hvar hEscape h hpos η hη hv horizon hhorizon ht htail
  dsimp only at hs ⊢
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let cutoff := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
  let B := fun n : ℕ => {ω : RootIndexed.StepField ℕ ℕ ℝ | ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (horizon n) ω).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ cutoff n)).card < 1}
  have hfinite : (∑' n, Q (B n)) ≠ ∞ := by
    convert hs.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := B n)).symm
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  have hcard : 0 < ((RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
      (fun _ => 0) id id (horizon n) ω).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id q.1 q.2 ≤ cutoff n)).card := by
    have hh := not_lt.mp (show ¬ _ < 1 from hn)
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hcard
  exact ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩

/-- The terminal population fills and stays within the bound almost surely eventually. -/
theorem exists_tsum_measure_proportional_terminal_control_failure_ne_top_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (ζ : ℝ) (hζ : 0 < ζ)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (hH : ∀ n, H n ≤ n)
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ)))
    (hηH : η < h v) (hmargin : η < ζ*c)
    (hslope : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < H n →
      (n:ℝ)^(1/3:ℝ)*(h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let horizon := fun n : ℕ => H n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (H n) ω).card < capacity n (H n) ∨
          ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id (H n) ω,
            threshold n (horizon n)+M*(⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) <
              RootIndexed.position (fun _ => 0) id ω q.1 q.2}) ≠ ∞ := by
  obtain ⟨ε,hε,hε0,hεη,hsmall⟩ := exists_summable_selected_cubic_shortfall_horizon
    μ hb hcenter hvar hEscape h hpos η hη (v := v) hv
    (fun n : ℕ => H n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊) (Eventually.of_forall fun n => (Nat.sub_le _ _).trans (hH n))
    ((BranchProc.Asymptotics.eventually_proportional_horizon_window ζ hζ H (v:ℝ) hv ht).mono fun n hn => Nat.sub_pos_of_lt hn.2)
    (BranchProc.Asymptotics.tendsto_proportional_horizon_sub_cubicWindow ζ hζ H (v:ℝ) hv ht) htail
  refine ⟨ε,hε,hε0,hεη,?_⟩
  dsimp only at hsmall ⊢
  let k := fun n : ℕ => ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
  let L := fun n : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η))⌋₊
  let C := fun n i : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
  let m := fun n : ℕ => H n-k n-1
  let b := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one (((H n-k n:ℕ):ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((H n-k n:ℕ):ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  have hw := BranchProc.Asymptotics.eventually_proportional_horizon_window ζ hζ H (v:ℝ) hv ht
  have hmk : ∀ᶠ n in atTop, m n+1=H n-k n ∧ m n+1+k n=H n := by
    filter_upwards [hw] with n hn
    dsimp [m,k] at *
    omega
  have hgeom := eventually_proportional_horizon_geometry h η ζ c d hη hζ hc hcd H v hv ht hηH hmargin hslope
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hL : ∀ᶠ n : ℕ in atTop, Real.exp ((h v-η)*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ) := by
    have ht := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const (sub_pos.mpr hηH))
    filter_upwards [ht.eventually (eventually_ge_atTop (2:ℝ))] with n hn
    dsimp [L] at *
    rw [mul_comm (h v-η)]
    linarith [Nat.lt_floor_add_one (Real.exp ((n:ℝ)^(1/3:ℝ)*(h v-η)))]
  have hg : ∀ᶠ n in atTop, (roots n).card ≤ C n 0 ∧ 0 < k n ∧ 0 < L n ∧
      (∀ j ≤ k n, L n ≤ C n (m n+1+j)) ∧
      (C n (m n+1+k n):ℝ) ≤ Real.exp d^(k n)*L n ∧
      ∀ j ≤ k n, (C n (m n+1+k n):ℝ) ≤ Real.exp d^(k n-j)*(C n (m n+1+j):ℝ) := by
    filter_upwards [hw,hmk,hgeom,hL] with n hn hm hg hl
    obtain ⟨hm1,hm2⟩ := hm
    change (∀ i, H n-k n ≤ i → i ≤ H n → L n ≤ C n i) ∧ (C n (H n):ℝ) ≤ Real.exp d^(k n)*(L n:ℝ) ∧ ∀ i, H n-k n ≤ i → i ≤ H n → (C n (H n):ℝ) ≤ Real.exp d^(H n-i)*(C n i:ℝ) at hg
    obtain ⟨hcap,hstart,henv⟩ := hg
    refine ⟨?_,hn.1,?_,?_,?_,?_⟩
    · simp [roots,C]
    · exact_mod_cast (show (0:ℝ)<L n by linarith [Real.exp_pos ((h v-η)*(n:ℝ)^(1/3:ℝ))])
    · intro j hj
      exact hcap _ (by omega) (by omega)
    · rw [hm2]; exact hstart
    · intro j hj
      rw [hm2]
      have he := henv (m n+1+j) (by omega) (by omega)
      rw [show H n-(m n+1+j)=k n-j by omega] at he
      exact he
  have hsmall' : Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ).real
      {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
        (fun _ => 0) id id (m n+1) ω).filter (fun q =>
        RootIndexed.position (fun _ => 0) id ω q.1 q.2 ≤ b n)).card < L n}) := by
    apply hsmall.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hmk] with n hn
    rw [hn.1]
    rfl
  have hd : (fun a b : RootIndexed.TreeNode ℕ ℕ => instDecidableEqProd a b) =
      (fun a b : RootIndexed.TreeNode ℕ ℕ => RootIndexed.orderedNodeDecidableEq a b) := Subsingleton.elim _ _
  have ht := RootIndexed.tsum_measure_terminal_control_failure_ne_top_of_summable_threshold_failure μ hlf S hS hbound M hedge
    C roots (fun _ _ => 0) m k L b (Real.exp d) (h v-η) (sub_pos.mpr hηH) hrate
    (Real.one_le_exp (hc.le.trans hcd.le)) (hw.mono fun n hn => hn.2.le.trans (hH n)) hL hg (by rw [← hd]; exact hsmall')
  have hs := ENNReal.summable_toReal ht
  have hs' : Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root:=ℕ) μ).real
      {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
        (fun _ => 0) id id (H n) ω).card < C n (H n) ∨
        ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
          (fun _ => 0) id id (H n) ω, b n+M*(k n:ℝ) < RootIndexed.position (fun _ => 0) id ω q.1 q.2}) := by
    apply hs.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hmk] with n hn
    rw [hn.2, ← hd]
    rfl

  convert hs'.tsum_ofReal_ne_top using 1
  congr 1
  ext n
  exact (ofReal_measureReal (μ := RootIndexed.stepFieldLaw (Root:=ℕ) μ) (s := _)).symm





open Set
theorem tendsto_proportional_terminal_corridor_value (h : C(unitInterval, ℝ))
    (hpos : ∀ t, 0 < h t) (ζ : ℝ) (hζ : 0 < ζ)
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ))) (ε K : ℝ) :
    Tendsto (fun n : ℕ => -h 0 + ε +
      h (Set.projIcc 0 1 zero_le_one (((H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n)) +
      K * (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n):unitInterval):ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) atTop
      (𝓝 (-h 0 + ε + h v + K * (∫ s in (0:ℝ)..(v:ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))) := by
  let density : ℝ → ℝ := fun s => h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))
  have hd : Continuous density := (h.continuous.comp continuous_projIcc).rpow_const
    (fun s => Or.inl (hpos _).ne')
  let F : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, density s
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => hd.intervalIntegrable a b) 0
  let G : unitInterval → ℝ := fun t => -h 0 + ε + h t + K * F t
  have hG : Continuous G := (continuous_const.add h.continuous).add
    (continuous_const.mul (hF.comp continuous_subtype_val))
  have hproj := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp
    (BranchProc.Asymptotics.tendsto_proportional_horizon_sub_cubicWindow ζ hζ H (v:ℝ) hv ht)
  have hg := hG.continuousAt.tendsto.comp hproj
  simpa [G,F,density, Function.comp_def] using hg
/-- The terminal growth window adds at most the prescribed spatial tolerance. -/
theorem eventually_proportional_terminal_threshold_le (h : C(unitInterval, ℝ))
    (hpos : ∀ t, 0 < h t) (ζ : ℝ) (hζ : 0 < ζ)
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ))) (ε K M δ : ℝ)
    (hsmall : ε + |M| * ζ < δ) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
      h (Set.projIcc 0 1 zero_le_one (((H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n)) +
      K * (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ):ℝ)/n):unitInterval):ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) +
      M * (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) ≤
      (n:ℝ)^(1/3:ℝ) * (-h 0 + h v + K * (∫ s in (0:ℝ)..(v:ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) := by
  have ht := tendsto_proportional_terminal_corridor_value h hpos ζ hζ H v hv ht ε K
  have hh : -h 0 + ε + h v + K * (∫ s in (0:ℝ)..(v:ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) <
      -h 0 + h v + K * (∫ s in (0:ℝ)..(v:ℝ),
        h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ - |M| * ζ := by linarith
  filter_upwards [ht.eventually_lt_const hh] with n hn
  have hf : (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) ≤ ζ*(n:ℝ)^(1/3:ℝ) :=
    Nat.floor_le (by positivity)
  have hm : M * (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) ≤
      (n:ℝ)^(1/3:ℝ) * (|M| * ζ) := by
    calc
      _ ≤ |M| * (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
      _ ≤ |M| * (ζ*(n:ℝ)^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hf (abs_nonneg M)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hn.le
    (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity)
  linarith only [hm,hmul]


theorem tsum_measure_proportional_terminal_endpoint_failure_ne_top_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (hH : ∀ n, H n ≤ n)
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ)))
    (hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < H n →
      (n:ℝ)^(1/3:ℝ)*(h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c)
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id (H n) ω).card < capacity n (H n) ∨
        ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id (H n) ω,
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h v +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) <
          RootIndexed.position (fun _ => 0) id ω q.1 q.2}) ≠ ∞ := by
  let ζ := δ / (4 * (|M| + 1))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζM : |M| * ζ < δ/4 := by
    dsimp [ζ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(|M|+1))).2
    nlinarith
  let η := min (h v/2) (min (ζ*c/2) (δ/2))
  have hη : 0 < η := by have hh := hpos v; dsimp [η]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηH : η < h v := (min_le_left _ _).trans_lt (by linarith [hpos v])
  have hm : η < ζ*c := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by nlinarith))
  have hηδ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε,hε,hε0,hεη,hs⟩ := exists_tsum_measure_proportional_terminal_control_failure_ne_top_of_backward_slope
    μ hb hcenter hvar hEscape h hpos η hη ζ hζ hlf S hS hbound M c d hedge hc hcd hrate H v hv hH ht hηH hm
    (hslope ζ hζ) htail
  have hsmall : ε + |M| * ζ < δ := by linarith
  have hth := eventually_proportional_terminal_threshold_le h hpos ζ hζ H v hv ht ε
    (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) M δ hsmall
  dsimp only at hs ⊢
  apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union _ _ (fun _ => ∅) _ hs (by simp)
  filter_upwards [hth] with n hbn
  intro ω hω
  apply Set.mem_union_left
  rcases hω with hbad | ⟨p,hp,hbad⟩
  · exact Or.inl hbad
  · exact Or.inr ⟨p,hp,hbn.trans_lt hbad⟩




theorem exists_tsum_measure_terminal_control_failure_ne_top_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (ζ : ℝ) (hζ : 0 < ζ)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hηH : η < h 1) (hmargin : η < ζ*c)
    (hslope : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let horizon := fun n : ℕ => n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card < capacity n n ∨
          ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
            threshold n (horizon n)+M*(⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) <
              RootIndexed.position (fun _ => 0) id ω q.1 q.2}) ≠ ∞ := by
  obtain ⟨ε,hε,hε0,hεη,hsmall⟩ := exists_summable_selected_cubic_shortfall_horizon
    μ hb hcenter hvar hEscape h hpos η hη (v := 1) (by norm_num)
    (fun n : ℕ => n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊) (Eventually.of_forall fun _ => Nat.sub_le _ _)
    ((BranchProc.Asymptotics.eventually_cubic_terminal_window ζ hζ).mono fun n hn => Nat.sub_pos_of_lt hn.2)
    (by simpa using BranchProc.Asymptotics.tendsto_cubic_terminal_window_ratio ζ hζ) htail
  refine ⟨ε,hε,hε0,hεη,?_⟩
  dsimp only at hsmall ⊢
  let k := fun n : ℕ => ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
  let L := fun n : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η))⌋₊
  let C := fun n i : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
  let m := fun n : ℕ => n-k n-1
  let b := fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one (((n-k n:ℕ):ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one (((n-k n:ℕ):ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  have hw := BranchProc.Asymptotics.eventually_cubic_terminal_window ζ hζ
  have hmk : ∀ᶠ n in atTop, m n+1=n-k n ∧ m n+1+k n=n := by
    filter_upwards [hw] with n hn
    dsimp [m,k] at *
    omega
  have hgeom := eventually_terminal_geometry h η ζ c d hη hζ hc hcd hηH hmargin hslope
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hL : ∀ᶠ n : ℕ in atTop, Real.exp ((h 1-η)*(n:ℝ)^(1/3:ℝ))/2 ≤ (L n:ℝ) := by
    have ht := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const (sub_pos.mpr hηH))
    filter_upwards [ht.eventually (eventually_ge_atTop (2:ℝ))] with n hn
    dsimp [L] at *
    rw [mul_comm (h 1-η)]
    linarith [Nat.lt_floor_add_one (Real.exp ((n:ℝ)^(1/3:ℝ)*(h 1-η)))]
  have hg : ∀ᶠ n in atTop, (roots n).card ≤ C n 0 ∧ 0 < k n ∧ 0 < L n ∧
      (∀ j ≤ k n, L n ≤ C n (m n+1+j)) ∧
      (C n (m n+1+k n):ℝ) ≤ Real.exp d^(k n)*L n ∧
      ∀ j ≤ k n, (C n (m n+1+k n):ℝ) ≤ Real.exp d^(k n-j)*(C n (m n+1+j):ℝ) := by
    filter_upwards [hw,hmk,hgeom,hL] with n hn hm hg hl
    obtain ⟨hm1,hm2⟩ := hm
    change (∀ i, n-k n ≤ i → i ≤ n → L n ≤ C n i) ∧ (C n n:ℝ) ≤ Real.exp d^(k n)*(L n:ℝ) ∧ ∀ i, n-k n ≤ i → i ≤ n → (C n n:ℝ) ≤ Real.exp d^(n-i)*(C n i:ℝ) at hg
    obtain ⟨hcap,hstart,henv⟩ := hg
    refine ⟨?_,hn.1,?_,?_,?_,?_⟩
    · simp [roots,C]
    · exact_mod_cast (show (0:ℝ)<L n by linarith [Real.exp_pos ((h 1-η)*(n:ℝ)^(1/3:ℝ))])
    · intro j hj
      exact hcap _ (by omega) (by omega)
    · rw [hm2]; exact hstart
    · intro j hj
      rw [hm2]
      have he := henv (m n+1+j) (by omega) (by omega)
      rw [show n-(m n+1+j)=k n-j by omega] at he
      exact he
  have hsmall' : Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ).real
      {ω | ((RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
        (fun _ => 0) id id (m n+1) ω).filter (fun q =>
        RootIndexed.position (fun _ => 0) id ω q.1 q.2 ≤ b n)).card < L n}) := by
    apply hsmall.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hmk] with n hn
    rw [hn.1]
    rfl
  have hd : (fun a b : RootIndexed.TreeNode ℕ ℕ => instDecidableEqProd a b) =
      (fun a b : RootIndexed.TreeNode ℕ ℕ => RootIndexed.orderedNodeDecidableEq a b) := Subsingleton.elim _ _
  have ht := RootIndexed.tsum_measure_terminal_control_failure_ne_top_of_summable_threshold_failure μ hlf S hS hbound M hedge
    C roots (fun _ _ => 0) m k L b (Real.exp d) (h 1-η) (sub_pos.mpr hηH) hrate
    (Real.one_le_exp (hc.le.trans hcd.le)) (hw.mono fun n hn => hn.2.le) hL hg (by rw [← hd]; exact hsmall')
  have hs := ENNReal.summable_toReal ht
  have hs' : Summable (fun n : ℕ => (RootIndexed.stepFieldLaw (Root:=ℕ) μ).real
      {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
        (fun _ => 0) id id n ω).card < C n n ∨
        ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (C n) (roots n)
          (fun _ => 0) id id n ω, b n+M*(k n:ℝ) < RootIndexed.position (fun _ => 0) id ω q.1 q.2}) := by
    apply hs.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hmk] with n hn
    rw [hn.2, ← hd]
    rfl

  convert hs'.tsum_ofReal_ne_top using 1
  congr 1
  ext n
  exact (ofReal_measureReal (μ := RootIndexed.stepFieldLaw (Root:=ℕ) μ) (s := _)).symm



theorem exists_ae_eventually_terminal_control_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    (ζ : ℝ) (hζ : 0 < ζ)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hηH : η < h 1) (hmargin : η < ζ*c)
    (hslope : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      let horizon := fun n : ℕ => n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊
      let threshold := fun n k : ℕ => (n:ℝ)^(1/3:ℝ) * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
      let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
      ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root := ℕ) μ, ∀ᶠ n : ℕ in atTop,
        capacity n n ≤ (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card ∧
        ∀ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          RootIndexed.position (fun _ => 0) id ω q.1 q.2 ≤
            threshold n (horizon n)+M*(⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℕ) := by
  obtain ⟨ε,hε,hε0,hεη,hfinite⟩ := exists_tsum_measure_terminal_control_failure_ne_top_of_backward_slope
    μ hb hcenter hvar hEscape h hpos η hη ζ hζ hlf S hS hbound M c d hedge hc hcd hrate
    hηH hmargin hslope htail
  refine ⟨ε,hε,hε0,hεη,?_⟩
  dsimp only at hfinite ⊢
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  simpa only [Set.mem_ofPred_eq,not_or,not_lt,not_exists,not_and] using hn

/-- The normalized one-sided endpoint bound holds almost surely eventually under a backward slope. -/
theorem tsum_measure_terminal_endpoint_failure_ne_top_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card < capacity n n ∨
        ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) <
          RootIndexed.position (fun _ => 0) id ω q.1 q.2}) ≠ ∞ := by
  let ζ := δ / (4 * (|M| + 1))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζM : |M| * ζ < δ/4 := by
    dsimp [ζ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(|M|+1))).2
    nlinarith
  let η := min (h 1/2) (min (ζ*c/2) (δ/2))
  have hη : 0 < η := by have hh := hpos 1; dsimp [η]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηH : η < h 1 := (min_le_left _ _).trans_lt (by linarith [hpos 1])
  have hm : η < ζ*c := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by nlinarith))
  have hηδ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε,hε,hε0,hεη,ht⟩ := exists_tsum_measure_terminal_control_failure_ne_top_of_backward_slope
    μ hb hcenter hvar hEscape h hpos η hη ζ hζ hlf S hS hbound M c d hedge hc hcd hrate hηH hm
    (hslope ζ hζ) htail
  have hsmall : ε + |M| * ζ < δ := by linarith
  have hth := eventually_terminal_threshold_le h hpos ζ hζ ε
    (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) M δ hsmall
  dsimp only at ht ⊢
  apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union _ _ (fun _ => ∅) _ ht (by simp)
  filter_upwards [hth] with n hbn
  intro ω hω
  apply Set.mem_union_left
  rcases hω with hbad | ⟨p,hp,hbad⟩
  · exact Or.inl hbad
  · exact Or.inr ⟨p,hp,hbn.trans_lt hbad⟩


theorem ae_eventually_terminal_endpoint_control_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select) {K : ℕ} (hbound : S.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root := ℕ) μ, ∀ᶠ n : ℕ in atTop,
        capacity n n ≤ (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card ∧
        ∀ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          RootIndexed.position (fun _ => 0) id ω q.1 q.2 ≤
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) := by
  have hfinite := tsum_measure_terminal_endpoint_failure_ne_top_of_backward_slope
    μ hb hcenter hvar hEscape h hpos hlf S hS hbound M c d hedge hc hcd hrate hslope δ hδ htail
  dsimp only at hfinite ⊢
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  simpa only [Set.mem_ofPred_eq,not_or,not_lt,not_exists,not_and] using hn

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
