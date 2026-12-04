/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Decomposition.Generation
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Marked
namespace BranchProc
/-!
# Relative reproductive marks in the additive state realization

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine.Additive`:

* `ae_markedPathCount_stateTree` identifies the actual marked path count
  from the raw field with its observation on the canonical additive state tree.
  The observed score `log(∑ exp(−y_i))+y_j` equals the raw score
  `log(∑ exp(−φ(e_i)))+φ(e_j)` at each present ancestral child.
* `map_relativeMarkedPathCount_law` transfers the complete distribution of
  that count to the existing offspring-state kernel `y_i=x+φ(e_i)`.

* `lintegral_relativeMarkedPathCount` identifies the first moment of the actual
  state-tree count with its original joint marked-walk many-to-one integral,
  retaining every endpoint and ancestral reproductive observation.

* `markedPathCount_statePayoff` recovers the existing BRW `pathGeneration`
  when the payoff ignores the family marks, pointwise without probability premises.
* `lintegral_markedPathCount_le_pathGeneration` removes reproductive restrictions
  dominated by a measurable state-path payoff before ordinary-subtree averaging.
  This comparison needs neither normalization nor finite realized weight.

The relative-score law transport requires countable child slots, measurable raw marks,
a probability offspring law,
and almost surely finite realized exponential weight are required. In the
normalized model the last premise follows from `E[∑ exp(−φ(e_i))]=1`; that
equality itself is not required by the transport. Coordinate marginals give
simultaneous finiteness at all field coordinates. No injective potential,
finite family, cross moment or tail condition is added. The payoff is arbitrary
nonnegative measurable, so the law identification also covers second moments.

This is the observation/law identification in B. Mallein, *N-branching random
walk with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.4, pp.10–11.
It does not assert the subsequent conditional second-moment bound or survival
lower bound. The count and the state-tree law are reused, not redefined.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.ProbabilityTheory _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

/-- Raw and state-tree relative marked counts agree almost surely. -/
theorem ae_markedPathCount_stateTree {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞) (x d : ℝ) (n : ℕ)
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
    have h := hweight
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
/-- Distributional transport of the actual count, including unbounded payoffs. -/
theorem map_relativeMarkedPathCount_law {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞) (x d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (offspringFieldLaw μ).map (fun field =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0) =
      (State.treeKernel (offspringKernel φ μ) (some x)).map
        (State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F) := by
  have ha := ae_markedPathCount_stateTree φ μ hweight x d n F
  have hg := State.map_markedPathCount_offspringFieldLaw μ
    (fun (y : ℝ) (e : E) => y + φ e)
    (measurable_fst.add (φ.measurable_toFun.comp measurable_snd)) x d
    (relativeSpinalWeight (ι := ι) realPotential)
    (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF
  refine Eq.trans ?_ hg
  apply Measure.map_congr
  filter_upwards [ha] with field hh
  exact hh.symm.trans (State.markedPathCount_stateTree
    (fun y e => y + φ e) x d (relativeSpinalWeight (ι := ι) realPotential) n F field)

/-- The first moment of the existing state-tree marked count is the original
joint increment/family-mark many-to-one integral. This is the first-moment
identity in Mallein, arXiv:1503.03762v2, Lemma 3.4, p.10. -/
theorem lintegral_relativeMarkedPathCount {ι E : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (x d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t, State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F t
      ∂State.treeKernel (offspringKernel φ μ) (some x)) =
      ∫⁻ sequence, ENNReal.ofReal (Real.exp (∑ j : Fin n, (sequence j).1)) *
        F (AdditivePath.finitePrefix x (fun j => (sequence j).1),
          fun j : Fin n => (sequence j).2)
        ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
  have hc : Measurable (State.markedPathCount d
      (relativeSpinalWeight (ι := ι) realPotential) n F) :=
    (State.markedPathCount_measurable d _
      (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
        (State.treeFiltration.le n) le_rfl
  have hr : Measurable (fun field : StepField ι E =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0) := by
    apply Measurable.tsum
    intro z
    apply Measurable.ite (Combinatorics.Branching.surviveAlong_measurableSet [] (List.ofFn z))
    · apply hF.comp
      apply Measurable.prodMk
      · apply Measurable.of_eval
        intro j
        simpa only [stateAlong_add,
          _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory,
          _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathPotential,
          Function.comp_def] using
          (measurable_pi_apply j).comp (pathHistory_measurable φ n x (List.ofFn z))
      · exact Measurable.of_eval (fun j =>
          (relativeSpinalWeight_measurable_fixedSlot φ (z j)).comp (measurable_pi_apply _))
    · exact measurable_const
  have hmap := map_relativeMarkedPathCount_law φ μ
    (hb.ae_totalPotentialWeight_ne_top φ μ) x d n hF
  have hpay : Measurable (fun s : Fin n → ℝ × ℝ =>
      F (AdditivePath.finitePrefix x (fun j => (s j).1), fun j => (s j).2)) := by
    apply hF.comp
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        simp only [AdditivePath.finitePrefix_succ]
        exact ih.add (measurable_fst.comp (measurable_pi_apply j))
    · fun_prop
  calc
    _ = ∫⁻ field, ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0
        ∂offspringFieldLaw μ := by
      calc
        _ = ∫⁻ y, y ∂((State.treeKernel (offspringKernel φ μ) (some x)).map
            (State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F)) :=
          (lintegral_map (measurable_id' : Measurable (fun y : ℝ≥0∞ => y)) hc).symm
        _ = _ := by
          rw [← hmap]
          exact lintegral_map (measurable_id' : Measurable (fun y : ℝ≥0∞ => y)) hr
    _ = _ := by
      have hi := markedPathManyToOne φ μ hb (relativeSpinalWeight_measurable φ) n hpay
      refine (lintegral_congr fun field => ?_).trans hi
      apply tsum_congr
      intro z
      split_ifs
      · congr 1
        apply Prod.ext
        · funext j
          simpa only [stateAlong_add,
            _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory,
            _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathPotential] using
            congrFun (pathHistory_eq_finitePrefix_records φ n x field z) j
        · rfl
      · rfl

/-- Ignoring the family observations recovers the existing raw-field path count,
without adding a parallel unmarked count. -/
theorem markedPathCount_statePayoff {ι E M : Type*} [MeasurableSpace E]
    (φ : Potential E) (x d : ℝ) (mark : Step ι ℝ × ι → M) (n : ℕ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (field : StepField ι E) :
    State.markedPathCount d mark n (fun p => G p.1)
      (stateTree (fun y e => y + φ e) x field) = pathGeneration φ n G x field := by
  rw [State.markedPathCount_stateTree,pathGeneration_eq_tsum_fin]
  apply tsum_congr
  intro z
  split_ifs
  · simp only [stateAlong_add]
    rfl
  · rfl

/-- Dropping reproductive restrictions before ordinary-subtree averaging in
B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11. The smaller payoff and mark need not be measurable;
the dominating state-path payoff is measurable. No normalization is used. -/
theorem lintegral_markedPathCount_le_pathGeneration {ι E M : Type*} [Countable ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (x d : ℝ) (mark : Step ι ℝ × ι → M) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) × (Fin n → M) → ℝ≥0∞)
    {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ h m, F (h,m) ≤ G h) :
    (∫⁻ t, State.markedPathCount d mark n F t ∂State.treeKernel (offspringKernel φ μ) (some x)) ≤
      ∫⁻ field, pathGeneration φ n G x field ∂offspringFieldLaw μ := by
  have hle (t : List ι → Option ℝ) : State.markedPathCount d mark n F t ≤
      State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n (fun p => G p.1) t := by
    unfold State.markedPathCount
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs
    · apply hFG
    · exact le_rfl
  have hc : Measurable (State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n
      (fun p => G p.1)) :=
    (State.markedPathCount_measurable d _ (fun _ => measurable_const) n
      (hG.comp measurable_fst)).mono (State.treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree (fun (y : ℝ) (e : E) => y + φ e) x :
      StepField ι E → List ι → Option ℝ) :=
    (stateTree_measurable (fun (y : ℝ) (e : E) => y + φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ t, State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n
        (fun p => G p.1) t ∂State.treeKernel (offspringKernel φ μ) (some x) := lintegral_mono hle
    _ = _ := by
      rw [← map_stateTree_law φ μ x,lintegral_map hc ht]
      apply lintegral_congr
      intro field
      exact markedPathCount_statePayoff φ x d (fun _ => ()) n G field
end ProbabilityTheory.BranchingRandomWalk.Spine.Additive
end
