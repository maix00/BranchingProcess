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
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧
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
  obtain ⟨ε,hε,h3ε,hpop⟩ := ae_eventually_small_root_guarded_population_gt μ hb hcenter hvar
    hEscape h hpos η hη (v:=1) (by norm_num) id (Eventually.of_forall fun _ => le_rfl) ht htail
  refine ⟨ε,hε,h3ε,?_⟩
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
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧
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
  obtain ⟨ε,hε,h3ε,hguard⟩ := exists_tendsto_guarded_cubic_terminal_shortfall μ hb hcenter hvar
    hEscape h hpos η hη htail
  refine ⟨ε,hε,h3ε,?_⟩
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
