/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Immigration

/-!
# Actual marked count and the ordinary immigration-subtree law

## Public declarations

* `ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.MarkedCountLaw.relative_count_observation`
  independently identifies the actual relative-mark count with its additive
  state-tree observation, under the original normalized offspring law.
* `ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.MarkedCountLaw.relative_count_law`
  reconstructs the complete law transport from that identity and the existing
  full state-tree distribution, without the completed Core count-law bridge.
* `ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.MarkedCountLaw.immigration_count_condLExp`
  applies the existing general normal-subtree conditional law to that very count
  and any nonnegative measurable function of it, including its square,
  multiplied by a nonnegative stopped-information observable.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, pp.10–11: the conditional Λ(u)
calculation uses the original ordinary subtree distribution for siblings.
Positions follow Core's reflected spatial convention with bias exp(−X).
Core's general state-tree observation and optional-line law are reused; the
actual additive count identification is reassembled here without importing or
calling Core's Additive.MarkedPaths transport theorem. Recovery baseline:
caafa7548b0d83b8f42d20f32de475761ba0013a, before this observation bridge.

The reproductive score is log of the all-family weight relative to the chosen
child. It bounds the source's siblings-only weight; it is not an untruncated
cross-moment assumption. Neither the terminal-window first-moment entrance,
the finite-generation spine MRCA bound nor the complete Lemma 3.4 lower bound
is claimed by this entry. The floor entrance and its endpoint window remain
explicit downstream obligations in the source audit.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.MarkedCountLaw
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem relative_count_observation {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (x d : ℝ) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    ∀ᵐ field ∂offspringFieldLaw μ,
      State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F
        (stateTree (fun y e => y + φ e) x field) =
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0 := by
  have hfinite : ∀ᵐ field ∂offspringFieldLaw μ,
      ∀ u : List ι, totalPotentialWeight φ (-1) (field u) ≠ ∞ := by
    rw [ae_all_iff]
    intro u
    have h := hboundary.ae_totalPotentialWeight_ne_top φ μ
    rw [← offspringFieldLaw_coordinate μ u] at h
    exact ae_of_ae_map (measurable_pi_apply u).aemeasurable h
  filter_upwards [hfinite] with field hf
  rw [State.markedPathCount_stateTree]
  apply tsum_congr
  intro z
  by_cases hs : surviveAlong field [] (List.ofFn z)
  · rw [ite_eq_left hs, ite_eq_left hs]
    congr 1
    congr 1
    funext j
    apply relativeSpinalWeight_map_add φ _ _ _ (hf _)
    have hp := (surviveAlong_root_iff_forall_fin field (List.ofFn z)).mp hs
      (Fin.cast (by simp) j)
    simpa using hp
  · rw [ite_eq_right hs, ite_eq_right hs]

theorem relative_count_law {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (x d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (offspringFieldLaw μ).map (fun field =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0) =
      (State.treeKernel (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ) (some x)).map
        (State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F) := by
  have ha := relative_count_observation φ μ hboundary x d n F
  have hc : Measurable (State.markedPathCount d
      (relativeSpinalWeight (ι := ι) realPotential) n F) :=
    (State.markedPathCount_measurable d _
      (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
      (State.treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree (fun y e => y + φ e) x : StepField ι E → _) :=
    (stateTree_measurable (fun (y : ℝ) (e : E) => y + φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
      (measurable_const.prodMk measurable_id)
  rw [← BranchingRandomWalk.Spine.Additive.map_stateTree_law φ μ x, Measure.map_map hc ht]
  apply Measure.map_congr
  filter_upwards [ha] with field hh using hh.symm

theorem immigration_count_condLExp {ι E : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (B : BranchingProcess.Spine.LocalBias ℝ ι) (hB : B.IsAdmissible (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Unit ι) (d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (q : ℝ≥0∞ → ℝ≥0∞) (hq : Measurable q)
    (c : (Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ B.domain)) → ℝ≥0∞)
    (hc : Measurable[(BranchingProcess.Spine.LocalBias.isOptionalLine_normalEntranceLine
      (Root := Unit) B).measurableSpace] c) :
    let Q := BranchingRandomWalk.Spine.Additive.offspringKernel φ μ
    let hL := BranchingProcess.Spine.LocalBias.isOptionalLine_normalEntranceLine (Root := Unit) B
    let := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    (State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial)⁻[
      {x | u ∈ BranchingProcess.Spine.LocalBias.normalEntranceLine B x}.indicator (fun x =>
        c x * q (State.markedPathCount d (BranchingRandomWalk.relativeSpinalWeight (ι := ι)
          realPotential) n F (fun v =>
            (State.descendantTree u x v).map (Sum.elim id Subtype.val)))) | hL.measurableSpace]
      =ᵐ[State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial]
      {x | u ∈ BranchingProcess.Spine.LocalBias.normalEntranceLine B x}.indicator (fun x =>
        ∫⁻ t, c x * q (State.markedPathCount d
          (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F t)
          ∂State.treeKernel Q ((State.stateAt u x).bind (Sum.elim some (fun _ => none)))) := by
  have hcount : Measurable (State.markedPathCount d
      (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F) :=
    (State.markedPathCount_measurable d _
      (BranchingRandomWalk.relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
      (State.treeFiltration.le n) le_rfl
  exact BranchingProcess.Spine.LocalBias.condLExp_immigrationSubtree
    (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ) B hB initial u
    (fun p => c p.1 * q (State.markedPathCount d
      (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F p.2))
    ((hc.comp measurable_fst).mul ((hq.comp hcount).comp measurable_snd))

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.MarkedCountLaw

end BranchProc
