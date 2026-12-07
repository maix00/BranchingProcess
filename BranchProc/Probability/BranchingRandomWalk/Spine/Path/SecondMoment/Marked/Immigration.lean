/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.Spinal
public import BranchProc.Probability.BranchingProcess.State.Support
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Immigration

/-!
# Integrating first-normal-root weights on a spinal event

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ImmigrationIntegral.normalRoot_expWeightIntegral_le`:
  the exact event-weighted finite numerical sum bound.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ImmigrationIntegral.normalRoot_expWeightIntegral_ne_top`:
  finiteness derived from finite suffix coefficients.

Under a normalized probability offspring law on countably many slots,
∫ 1_A Σ_first-normal exp(V_n−y) q_depth ≤ P_hat(A) Σ_(k<n) exp(V_n−L_(k+1)+R) q_(k+1).
The pointwise bound is the existing general immigration theorem. Integrating
it retains the full spinal event; finite suffix coefficients imply a finite
actual integral. No cross moment or independent-event premise is needed.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, pp.10–11, in the reflected exp(−position) convention.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ImmigrationIntegral
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable (defaultChild : ι)

private noncomputable def rootMean
    (B : LocalBias ℝ ι) (t : List ι → Option (ℝ ⊕ B.domain))
    (n : ℕ) (U : ℝ) (q : ℕ → ℝ≥0∞) (u : List ι) : ℝ≥0∞ :=
  if u.length ≤ n then (t u).bind (Sum.elim some (fun _ => none)) |>.elim 0
    (fun y => ENNReal.ofReal (Real.exp (U-y)) * q u.length) else 0

private def treePath (B : LocalBias ℝ ι) (t : List ι → Option (ℝ ⊕ B.domain)) :=
  fun (n : ℕ) (p : Unit × (Fin n → ι)) => t (List.ofFn p.2)

private theorem root_bound_ae (defaultChild : ι) {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℕ → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      treePath B t ∈ ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.spinalCorridorEvent B n L V R →
      (∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, rootMean B t n (V n) q u.1.2) ≤
        ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1) := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let := reproductionKernel_isMarkovKernel Q B hB
  filter_upwards [ae_treeKernel_spineRay Q B hB s defaultChild,
    ae_normalRoot_expWeight_sum_le defaultChild 0 φ μ hb n (V n) R L q]
      with t hr hsum hA
  let f := spineRay defaultChild t
  have hpre (k : ℕ) : List.ofFn (spinePrefix defaultChild t k) = lineagePrefix f k :=
    spinePrefix_eq_of_isRay defaultChild t f hr.1 hr.2 k
  have htr : (fun v => State.stateAt ((),v) (treePath B t)) = t := by
    funext v
    simp [State.stateAt,treePath]
  have hstate (u : List ι) : State.stateAt ((),u) (treePath B t) = t u := congrFun htr u
  have hfamily (u : List ι) : State.offspringStates ((),u) (treePath B t) =
      fun i => t (u ++ [i]) := by
    funext i
    change State.stateAt ((),u ++ [i]) (treePath B t) = _
    exact hstate _
  have hc := (ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.spinalCorridorEvent_iff_on_ray B
    (treePath B t) f (by rw [htr]; exact hr.2) n L V R).mp hA
  simp only [ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.spinalCorridorCondition,
    hstate,hfamily] at hc
  have htake (k : ℕ) (hk : k ≤ n) : (lineagePrefix f n).take k = lineagePrefix f k := by
    simpa only [length_lineagePrefix] using
      (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f hk)).symm
  apply hsum
  · intro k hk
    have hj : k < (lineagePrefix f n).length := by simpa using hk
    have h := hc.2 (⟨k,hj⟩ : Fin (lineagePrefix f n).length)
    have hget : (lineagePrefix f n).get ⟨k,hj⟩ = f k := by
      simp [lineagePrefix_eq_ofFn]
    simp only [htake k hk.le,hget] at h
    have hm : Step.map (Sum.elim id Subtype.val)
        (fun i => t (lineagePrefix f k ++ [i])) =
        fun i => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val) := by
      funext i
      exact Step.map_apply _ _ i
    rw [hm] at h
    simpa only [hpre, f] using h
  · intro k hk
    have hj : k+1 < (lineagePrefix f n).length+1 := by simp; omega
    have h := (hc.1 (⟨k+1,hj⟩ : Fin ((lineagePrefix f n).length+1))).1
    simpa only [htake (k+1) (by omega), hpre] using h

/-- Exact sibling cutoffs retain the full-event probability when the actual
normal-root exponential weights are integrated. -/
theorem normalRoot_expWeightIntegral_le (defaultChild : ι)
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℕ → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ι)) => t (List.ofFn p.2)) ∈
      SpinalCorridor.spinalCorridorEvent B n L V R}
    (∫⁻ t, A.indicator (fun t =>
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then
          ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
            (fun y => ENNReal.ofReal (Real.exp (V n-y)) * q u.1.2.length) else 0) t ∂P) ≤
      (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1)) * P A := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | treePath B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R}
  let C := ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1)
  have hA : MeasurableSet A :=
    (SpinalCorridor.measurableSet_spinalCorridorEvent B n L V R).1.preimage
      (show Measurable (treePath B) from by fun_prop [treePath])
  calc
    _ ≤ ∫⁻ t, A.indicator (fun _ => C) t ∂P := by
      apply lintegral_mono_ae
      filter_upwards [root_bound_ae defaultChild φ μ hb n L V R q] with t ht
      change A.indicator (fun t => ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        rootMean B t n (V n) q u.1.2) t ≤ A.indicator (fun _ => C) t
      by_cases ha : t ∈ A
      · simp only [Set.indicator_of_mem ha]
        exact ht ha
      · simp only [Set.indicator_of_notMem ha,le_refl]
    _ = C * P A := by
      rw [lintegral_indicator_const hA]


/-- Finite uniform suffix envelopes give a finite actual root-weight integral,
without assuming a reproductive second moment. -/
theorem normalRoot_expWeightIntegral_ne_top (defaultChild : ι)
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℕ → ℝ≥0∞)
    (hq : ∀ k < n, q (k+1) ≠ ∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ι)) => t (List.ofFn p.2)) ∈
      SpinalCorridor.spinalCorridorEvent B n L V R}
    (∫⁻ t, A.indicator (fun t =>
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then
          ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
            (fun y => ENNReal.ofReal (Real.exp (V n-y)) * q u.1.2.length) else 0) t ∂P) ≠ ∞ := by
  dsimp only
  have h := normalRoot_expWeightIntegral_le defaultChild φ μ hb n L V R q
  dsimp only at h
  apply ne_top_of_le_ne_top _ h
  apply ENNReal.mul_ne_top
  · apply ENNReal.sum_ne_top.mpr
    intro k hk
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq k (Finset.mem_range.mp hk))
  · exact measure_ne_top _ _


end ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ImmigrationIntegral

end BranchProc
