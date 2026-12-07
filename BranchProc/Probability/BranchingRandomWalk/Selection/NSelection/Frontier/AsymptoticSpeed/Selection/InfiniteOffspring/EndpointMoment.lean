/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Structural
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Transport
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.Basic

/-!
# Exponential endpoint bounds for the ranked-batch selection law

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.generationEnvironmentLaw_lintegral_exp_neg_rankZero_le`:
  from N zero-position roots, E[exp(−X_n(0))]≤N for N>0 and every n.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.generationEnvironmentLaw_measure_run_below_le`:
  P(∃i:X_n(i)≤−y)≤N exp(−y), for every real y and every n.

Only E[Σexp(−ξ_j)]=1 and almost-sure nonempty offspring are required. No
supercriticality, displacement moment, ordered original slots or stable-law
hypothesis is used. The existing field-law estimate
`finiteRootStepFieldLaw_lintegral_exp_neg_selectedPopulationEndpoint_le` is
transported by `selectedPopulationRankBatch_hasLaw_generationEnvironment` and
the exact selected-population/run identity; its many-to-one proof is not copied.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
equation (2.4), p.4, and the reflected bound (4.2) in Lemma 4.3, p.14.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open scoped _root_.ENNReal

noncomputable local instance (N : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin N) ℕ) :=
  RootIndexed.addressLinearOrder (Fin N) ℕ
local instance (N : ℕ) : MeasurableSpace (RootIndexed.TreeNode (Fin N) ℕ) := ⊤

@[expose] public section

/-- The selected minimum has exponential weight at most the expected full
BRW generation weight. This transports the existing field-law estimate to the
actual ranked-batch recursion. Compare Mallein, *N-branching random walk with
α-stable spine*, arXiv:1503.03762v2, (2.4) and Lemma 4.3 (4.2), pp.4 and 14. -/
theorem generationEnvironmentLaw_lintegral_exp_neg_rankZero_le {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1) (n : ℕ) :
    (∫⁻ ω : GenerationEnvironment N, ENNReal.ofReal (Real.exp
      (-measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) ⟨0,hN⟩))
      ∂generationEnvironmentLaw μ N) ≤ ENNReal.ofReal (N : ℝ) := by
  classical
  let x : Fin N → ℝ := fun _ => 0
  let P := RootIndexed.stepFieldLaw (Root := Fin N) μ
  let rows : RootIndexed.StepField (Fin N) ℕ ℝ → GenerationEnvironment N :=
    fun field n => RootIndexed.selectedRootBatch (selectedPopulationRankRoots N x) n field
  have hrow : HasLaw rows (generationEnvironmentLaw μ N) P :=
    selectedPopulationRankBatch_hasLaw_generationEnvironment N x μ
  have hgoodEnv : ∀ᵐ ω ∂generationEnvironmentLaw μ N,
      ∀ t, IsGoodInfiniteOffspringBatch (ω t) :=
    generationEnvironmentLaw_ae_allGood μ (by
      simpa only [totalPotentialWeight_real_neg_one] using
        hboundary.ae_totalPotentialWeight_ne_top realPotential μ) hnonempty N
  have hgoodRaw : ∀ᵐ field ∂P, ∀ t, IsGoodInfiniteOffspringBatch (rows field t) :=
    ae_of_ae_map hrow.aemeasurable (hrow.map_eq.symm ▸ hgoodEnv)
  have heq : ∀ᵐ field ∂P,
      measurableRepairedInfiniteOffspringRun n (x,rows field) ⟨0,hN⟩ =
        RootIndexed.selectedPopulationEndpointWithParameter N N n (x,field) := by
    filter_upwards [hgoodRaw] with field hg
    have hmin := selectedPopulationEndpointWithParameter_eq_rankZero N n hN x field
      (selectedPopulationTotalized_card_eq_of_rankedBatches_good N x field hg n)
    have htraj := congrFun
      (selectedPopulationRankPosition_eq_infiniteOffspringRun N x field hg n) ⟨0,hN⟩
    have hinit : selectedPopulationRankPosition N 0 x field = x := by
      funext i
      unfold selectedPopulationRankPosition RootIndexed.observedPositionAtGeneration
        RootIndexed.positionAtGeneration
      split
      · rename_i hlength
        have hnil := List.length_eq_zero_iff.mp hlength
        simp [hnil,x,RootIndexed.position,RootIndexed.displace,displaceWith]
      · rfl
    have hmarks : (fun t => repairGenerationBatch (rows field t)) = rows field :=
      funext fun t => repairGenerationBatch_eq_of_isGood (rows field t) (hg t)
    rw [hmin,htraj,hinit,measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
    exact congrFun (infiniteOffspringRun_congr _ _ hmarks _ hg x n) ⟨0,hN⟩
  have hobs : Measurable (fun ω : GenerationEnvironment N => ENNReal.ofReal (Real.exp
      (-measurableRepairedInfiniteOffspringRun n (x,ω) ⟨0,hN⟩))) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Measurable.neg
    exact (measurable_pi_apply (⟨0,hN⟩ : Fin N)).comp
      ((measurable_measurableRepairedInfiniteOffspringRun (N := N) n).comp
        (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ field, ENNReal.ofReal (Real.exp
        (-measurableRepairedInfiniteOffspringRun n (x,rows field) ⟨0,hN⟩)) ∂P :=
      (hrow.lintegral_comp hobs.aemeasurable).symm
    _ = ∫⁻ field, ENNReal.ofReal (Real.exp
        (-RootIndexed.selectedPopulationEndpointWithParameter N N n (x,field))) ∂P :=
      lintegral_congr_ae (heq.mono fun _ h => congrArg (fun v => ENNReal.ofReal (Real.exp (-v))) h)
    _ ≤ ∑ r : Fin N, ENNReal.ofReal (Real.exp (-x r)) :=
      finiteRootStepFieldLaw_lintegral_exp_neg_selectedPopulationEndpoint_le
        N N n x hN hN μ hboundary hnonempty
    _ = ENNReal.ofReal (N : ℝ) := by simp [x]

/-- Any selected coordinate below −y forces rank zero below −y. The reflected
exponential bound in Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, (2.4) and Lemma 4.3 (4.2), needs neither a displacement
moment nor stable attraction; here y is any real number. -/
theorem generationEnvironmentLaw_measure_run_below_le {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1) (n : ℕ) (y : ℝ) :
    generationEnvironmentLaw μ N {ω | ∃ i,
      measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i ≤ -y} ≤
      ENNReal.ofReal ((N : ℝ)*Real.exp (-y)) := by
  let X : GenerationEnvironment N → ℝ := fun ω =>
    measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) ⟨0,hN⟩
  have hX : Measurable X := (measurable_pi_apply (⟨0,hN⟩ : Fin N)).comp
    ((measurable_measurableRepairedInfiniteOffspringRun (N := N) n).comp
      (measurable_const.prodMk measurable_id))
  have hfg : Measurable (fun ω => ENNReal.ofReal (Real.exp (-X ω-y))) :=
    ((hX.neg.sub measurable_const).exp).ennreal_ofReal
  have hE := meas_le_lintegral₀ (μ := generationEnvironmentLaw μ N) hfg.aemeasurable
    (s := {ω | ∃ i, measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i ≤ -y})
    (by
      intro ω hω
      obtain ⟨i,hi⟩ := hω
      have hmono : Monotone (measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω)) := by
        rw [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
        exact infiniteOffspringRun_monotone _ _ _ (fun _ _ _ => le_rfl) n
      have hxi : X ω ≤ -y := (hmono (show (⟨0,hN⟩ : Fin N) ≤ i from Nat.zero_le _)).trans hi
      have he : (1 : ℝ) ≤ Real.exp (-X ω-y) := Real.one_le_exp_iff.mpr (by linarith)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he)
  apply hE.trans
  have hfgEq (ω : GenerationEnvironment N) : ENNReal.ofReal (Real.exp (-X ω-y)) =
      ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (Real.exp (-X ω)) := by
    rw [show -X ω-y = -y + -X ω by ring, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [hfgEq]
  rw [lintegral_const_mul (μ := generationEnvironmentLaw μ N)
    (f := fun ω => ENNReal.ofReal (Real.exp (-X ω)))
    (ENNReal.ofReal (Real.exp (-y))) (by fun_prop)]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-y))*ENNReal.ofReal (N : ℝ) :=
      mul_le_mul_right (generationEnvironmentLaw_lintegral_exp_neg_rankZero_le hN μ hboundary hnonempty n) _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; congr 1; ring

end

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
