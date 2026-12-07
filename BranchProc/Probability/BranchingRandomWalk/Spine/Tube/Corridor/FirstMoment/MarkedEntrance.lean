/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Basic
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Entrance
public import BranchProc.Probability.Kernel.Step.Endpoint
public import BranchProc.Probability.Sequence.IID.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First moments with a floor-rounded marked entrance

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.markedCount_firstMoment_lower`:
  the endpoint-weight lower bound on the actual marked count.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.corridor_endpoint_firstMoment_lower`:
  the marked corridor version retaining the final window.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.floor_entrance_firstMoment_lower`:
  the floor-rounded entrance product with the original global cutoff.

For a normalized probability offspring law on a countable alphabet, the
actual marked path count satisfies E[C] ≥ exp(b) P_hat(tube, cutoff, S_n≥b).
The endpoint version retains its terminal interval. A forced prefix of
p=floor(εa) steps and a uniform suffix lower bound give the actual product
exp(endpoint) ν(box)^p q. The drifted prefix lies in the proved compact
interval; no floor error, terminal observation or global cutoff is dropped.
The probability product belongs to the random-walk entrance module.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, pp.10–11, in the reflected exp(−position) convention.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

/-- Mallein v2 Lemma 3.4, p.10: the endpoint restriction is retained when
extracting the exponential weight from the actual first moment. -/
theorem markedCount_firstMoment_lower {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (lower upper : Fin (n+1) → ℝ) (R b : ℝ) :
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, lower j ≤ p.1 j ∧ p.1 j ≤ upper j) ∧
        ∀ j, p.2 j ≤ Real.log (1 + Real.exp R)}
    ENNReal.ofReal (Real.exp b) *
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        {s | (AdditivePath.finitePrefix 0 (fun j => (s j).1),
            fun j : Fin n => (s j).2) ∈ G ∧ b ≤ ∑ j : Fin n, (s j).1} ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro G
  have hG : MeasurableSet G := by
    change MeasurableSet
      ({p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | ∀ j, lower j ≤ p.1 j ∧ p.1 j ≤ upper j} ∩
        {p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | ∀ j, p.2 j ≤ Real.log (1 + Real.exp R)})
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      have hp : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.1 j) := by
        fun_prop
      exact (measurableSet_le measurable_const hp).inter
        (measurableSet_le hp measurable_const)
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le
        (show Measurable (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.2 j) by fun_prop)
        measurable_const
  rw [lintegral_relativeMarkedPathCount φ μ hb 0 0 n (measurable_const.indicator hG)]
  let A : Set (ℕ → ℝ × ℝ) := {s | (AdditivePath.finitePrefix 0 (fun j => (s j).1),
      fun j : Fin n => (s j).2) ∈ G ∧ b ≤ ∑ j : Fin n, (s j).1}
  have hread : Measurable (fun s : ℕ → ℝ × ℝ =>
      (AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1),
        fun j : Fin n => (s j).2)) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        simp only [AdditivePath.finitePrefix_succ]
        exact ih.add (measurable_fst.comp (measurable_pi_apply j.val))
    · fun_prop
  have hA : MeasurableSet A := by
    change MeasurableSet
      ((fun s : ℕ → ℝ × ℝ => (AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1),
        fun j : Fin n => (s j).2)) ⁻¹' G ∩ {s | b ≤ ∑ j : Fin n, (s j).1})
    exact (hG.preimage hread).inter (measurableSet_le measurable_const (by fun_prop))
  calc
    _ = ∫⁻ s, A.indicator (fun _ => ENNReal.ofReal (Real.exp b)) s
        ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
      exact (lintegral_indicator_const hA _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro s
      dsimp only
      by_cases hs : s ∈ A
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs.1, mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hs.2)
      · rw [Set.indicator_of_notMem hs]
        exact bot_le

/-- The lower first-moment estimate in Mallein v2 Lemma 3.4, p.10,
written as an actual marked-walk endpoint probability. The final interval is
retained when passing from the walk event to the existing tree count. -/
theorem corridor_endpoint_firstMoment_lower {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (lower upper drift R targetLower targetUpper : ℝ)
    (hinit : 0 ∈ Set.Icc lower upper) :
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, lower + drift*j ≤ p.1 j ∧ p.1 j ≤ upper + drift*j) ∧
        ∀ j, p.2 j ≤ Real.log (1 + Real.exp R)}
    ENNReal.ofReal (Real.exp (drift*n + targetLower)) *
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (corridorEndpointEvent lower upper drift (Real.log (1+Real.exp R)) n 0
          (Set.Icc targetLower targetUpper)) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro G
  have hmean := markedCount_firstMoment_lower φ μ hb n
    (fun j => lower + drift*j) (fun j => upper + drift*j) R (drift*n+targetLower)
  apply le_trans (mul_le_mul' le_rfl (measure_mono ?_)) hmean
  intro s hs
  have hshift (k : ℕ) : AdditivePath.displacement k (fun j => (s j).1-drift) =
      AdditivePath.displacement k (fun j => (s j).1) - (k : ℝ)*drift := by
    simp [AdditivePath.displacement, Finset.sum_sub_distrib]
  have hpos (j : Fin (n+1)) :
      AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1) j =
        AdditivePath.displacement j (fun j => (s j).1) := by
    simpa only [AdditivePath.finitePrefix, zero_add] using
      AdditivePath.partialSum_eq_displacement (fun k : ℕ => (s k).1) j
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    dsimp only
    rw [hpos]
    by_cases hj : j.val = 0
    · simpa only [hj, AdditivePath.displacement_zero, Nat.cast_zero, mul_zero, add_zero, Set.mem_Icc]
        using hinit
    · have hp := hs.1.1 ⟨j.val-1, by omega⟩
      have he : j.val-1+1=j.val := by omega
      change lower ≤ 0 + AdditivePath.displacement (j.val-1+1)
        (fun k => (s k).1-drift) ∧
        0 + AdditivePath.displacement (j.val-1+1) (fun k => (s k).1-drift) ≤ upper at hp
      rw [he, zero_add, hshift] at hp
      constructor <;> nlinarith [hp.1, hp.2]
  · intro j
    exact hs.1.2 j j.isLt
  · have hend := hs.2.1
    change targetLower ≤ 0 + AdditivePath.displacement n (fun j => (s j).1-drift) at hend
    rw [zero_add, hshift] at hend
    have hsum : AdditivePath.displacement n (fun j => (s j).1) =
        ∑ j : Fin n, (s j).1 := by
      exact (_root_.Fin.sum_univ_eq_sum_range (fun j : ℕ => (s j).1) n).symm
    rw [hsum] at hend
    nlinarith

/-- Exact floor entrance geometry in Mallein v2 Lemma 3.4, p.10.
The raw prefix position is not replaced by εa: the compact interval is a
proved enclosure of the actual drifted [−yp,−xp] interval. -/
private theorem floor_entrance_window (a ε x y drift width : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hdrift : 0 ≤ drift) (hdriftY : drift ≤ y)
    (hsize : 2 ≤ ε*a) (hfit : (y+drift)*ε ≤ width) :
    let p := ⌊ε*a⌋₊
    ε*a/2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε*a ∧
      (y+drift)*(p : ℝ) ≤ width*a ∧
      Set.Icc (-(y+drift)*(p : ℝ)) (-(x+drift)*(p : ℝ)) ⊆
        Set.Icc (-2*y*ε*a) (-x*ε*a/2) := by
  intro p
  have hp : (p : ℝ) ≤ ε*a := Nat.floor_le (mul_nonneg hε.le ha.le)
  have hp' : ε*a < (p : ℝ)+1 := Nat.lt_floor_add_one _
  have hpHalf : ε*a/2 ≤ (p : ℝ) := by linarith
  have hy : 0 ≤ y := hx.trans hxy
  have hmul := mul_le_mul_of_nonneg_left hp (add_nonneg hy hdrift)
  have hfit' := mul_le_mul_of_nonneg_right hfit ha.le
  refine ⟨hpHalf, hp, by nlinarith, ?_⟩
  intro z hz
  constructor
  · have hdy := mul_le_mul_of_nonneg_right hdriftY (mul_nonneg hε.le ha.le)
    nlinarith [hz.1]
  · have hxp := mul_le_mul_of_nonneg_left hpHalf hx
    have hdp := mul_nonneg hdrift (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    nlinarith [hz.2]

/-- The actual first-moment entrance product in Mallein v2 Lemma 3.4,
p.10, with the exact floor prefix and a uniform compact suffix window.
The terminal target and the original global cutoff are retained throughout. -/
theorem floor_entrance_firstMoment_lower {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (a ε x y drift width A R targetLower targetUpper : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hdrift : 0 ≤ drift) (hdriftY : drift ≤ y)
    (hsize : 2 ≤ ε*a) (hfit : (y+drift)*ε ≤ width) (horizon : ε*a ≤ n)
    (hA : A ≤ Real.log (1+Real.exp R)) (q : ℝ≥0∞)
    (hsuffix : ∀ z ∈ Set.Icc (-2*y*ε*a) (-x*ε*a/2), q ≤
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (corridorEndpointEvent (-(width*a)) 0 drift (Real.log (1+Real.exp R))
          (n-⌊ε*a⌋₊) z (Set.Icc targetLower targetUpper))) :
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, -(width*a) + drift*j ≤ p.1 j ∧ p.1 j ≤ drift*j) ∧
        ∀ j, p.2 j ≤ Real.log (1+Real.exp R)}
    ENNReal.ofReal (Real.exp (drift*n+targetLower)) *
      ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} ^ ⌊ε*a⌋₊ * q) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro G
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let : IsProbabilityMeasure ν :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  obtain ⟨_, hp, hfitP, hwindow⟩ :=
    floor_entrance_window a ε x y drift width ha hε hx hxy hdrift hdriftY hsize hfit
  have hpn : ⌊ε*a⌋₊ ≤ n := by
    exact_mod_cast hp.trans horizon
  have hwidth : 0 ≤ width*a :=
    (mul_nonneg (add_nonneg (hx.trans hxy) hdrift) (Nat.cast_nonneg _)).trans hfitP
  have hprefix := RandomWalk.SmallDeviation.Marked.Moving.Entrance.entrance_endpoint_lower ν ⌊ε*a⌋₊ (n-⌊ε*a⌋₊)
    x y A (Real.log (1+Real.exp R)) drift (width*a) hx hxy hdrift hA hfitP
    (Set.Icc targetLower targetUpper) measurableSet_Icc q
    (fun z hz => hsuffix z (hwindow hz))
  rw [Nat.add_sub_of_le hpn] at hprefix
  have hmean := corridor_endpoint_firstMoment_lower φ μ hb n
    (-(width*a)) 0 drift R targetLower targetUpper
    (show (0 : ℝ) ∈ Set.Icc (-(width*a)) 0 from ⟨neg_nonpos.mpr hwidth, le_rfl⟩)
  simpa only [zero_add] using (mul_le_mul' le_rfl hprefix).trans hmean


end ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

end BranchProc
