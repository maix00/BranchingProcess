/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.BarrierTrajectory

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


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
