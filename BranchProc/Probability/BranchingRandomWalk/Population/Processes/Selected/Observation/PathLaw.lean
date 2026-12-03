/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Observation.Transition
public import BranchProc.Probability.Kernel.IonescuTulcea.Uniqueness
public import BranchProc.Probability.Kernel.IonescuTulcea.Markov

namespace BranchProc

/-!
# The actual N-selected position trajectory law

## Public declarations

- `RootIndexed.selectedPopulationPositionsByRank_law`: the entire position
  trajectory of the pre-sampled, full-candidate selected process is the native
  Ionescu--Tulcea law with the full-candidate position transition kernel and
  deterministic ordered initial positions. The root population may have any
  size at most N, including zero, and may have coincident positions. Only a.s.
  finite left sublevels of the offspring law are needed. There are no moment,
  nonempty-offspring or boundary-normalization hypotheses.

The theorem identifies the existing process; it does not define another
path recursion. It reuses `Kernel.eq_trajMeasure` for path-law uniqueness.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Selection.NSelection _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.Finset _root_.Preorder
open scoped _root_.ENNReal _root_.ProbabilityTheory

set_option maxHeartbeats 800000 in
/-- The complete actual ordered-position process realizes the native
trajectory law of its position transition kernel, including extinction. -/
theorem selectedPopulationPositionsByRank_law
    {Root α : Type*} [Countable Root] [Countable α] [LinearOrder Root]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (N : ℕ) [LinearOrder (Fin N × α)]
    (roots : Finset Root) (hroots : roots.card ≤ N) (initial : Root → ℝ) :
    (stepFieldLaw (Root := Root) μ).map
        (fun field n => fun i : Fin N => selectedPopulationPositionsByRank N roots initial n field i.val) =
      Kernel.trajMeasure
        (Measure.dirac (fun i : Fin N => valueAtRankBy? initial roots i.val))
        (Kernel.historyKernel (transitionKernel N μ)) := by
  let P := stepFieldLaw (Root := Root) μ
  let K := transitionKernel N μ
  let F := stepFiltration (Root := Root) (α := α) (X := ℝ)
  let X (field : StepField Root α ℝ) (n : ℕ) : Fin N → Option ℝ :=
    fun i => selectedPopulationPositionsByRank N roots initial n field i.val
  have hX : Measurable X := Measurable.of_eval fun n =>
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp
      (selectedPopulationPositionsByRank_measurable N roots initial n)
  have ha n : Measurable[F n] (fun field => X field n) := by
    let _ : MeasurableSpace (StepField Root α ℝ) := F n
    exact Measurable.of_eval fun i => (measurable_pi_apply i.val).comp
      (selectedPopulationPositionsByRank_adapted N roots initial n)
  apply Kernel.eq_trajMeasure
  · rw [Measure.map_map (measurable_pi_apply 0) hX]
    have hzero : (fun field => X field 0) =
        fun _ : StepField Root α ℝ => fun i : Fin N => valueAtRankBy? initial roots i.val := by
      funext field i
      exact congrFun (selectedPopulationPositionsByRank_zero N roots initial field) i.val
    change P.map (fun field => X field 0) = _
    rw [hzero]
    simp
  · intro n
    let past (field : StepField Root α ℝ) := frestrictLe n (X field)
    have hp : Measurable past := (measurable_frestrictLe n).comp hX
    have hpa : Measurable[F n] past := by
      let _ : MeasurableSpace (StepField Root α ℝ) := F n
      exact Measurable.of_eval fun k =>
        (ha k.1).mono (F.mono (mem_Iic.mp k.2)) le_rfl
    have hn : Measurable (fun field => X field (n + 1)) :=
      (measurable_pi_apply (n + 1)).comp hX
    rw [Measure.map_map (measurable_frestrictLe n) hX,
      Measure.map_map ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))) hX]
    change (P.map past) ⊗ₘ Kernel.historyKernel K n =
      P.map (fun field => (past field, X field (n + 1)))
    apply Measure.ext_prod
    intro U V hU hV
    have hm : Measurable (fun h : Iic n → (Fin N → Option ℝ) =>
        Kernel.historyKernel K n h V) := (Kernel.historyKernel K n).measurable_coe hV
    rw [Measure.compProd_apply_prod hU hV, setLIntegral_map hU hm hp,
      Measure.map_apply (hp.prodMk hn) (hU.prod hV)]
    change (∫⁻ field in past ⁻¹' U, K (X field n) V ∂P) = _
    have ht := selectedPopulationPositionsByRank_transition μ hfinite N roots hroots initial n
      (past ⁻¹' U) (hpa hU) V hV
    change ((P.restrict (past ⁻¹' U)).map (fun field => X field (n + 1))) V =
      ∫⁻ field in past ⁻¹' U, K (X field n) V ∂P at ht
    rw [← ht, Measure.map_apply hn hV, Measure.restrict_apply (hn hV)]
    congr 1
    ext field
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, and_comm]

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
