/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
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

Only countable child slots, measurable raw marks, a probability offspring law,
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

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive
end
