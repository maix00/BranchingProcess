/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight

namespace BranchProc
/-!
# Numerical first-normal-root weight bounds

## Public declarations

* `ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_normalRoot_expWeight_sum_le`
  bounds the actual first-normal-root sum of exp(U−y) q_(depth) through
  generation n by Σ_(k<n) exp(U−L_(k+1)+R) q_(k+1), on the event that
  spinal child positions are at least L_(k+1) and their exact relative
  sibling weights satisfy log S≤R. The latter cutoff is expressed by the
  equivalent measurable all-family mark B≤log(1+exp R).

This is the sibling summation in B. Mallein, *N-branching random walk with
α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.4, p.11, in the
reflected exp(−position) convention. The root position is arbitrary and child slots may have any countable type.
Only the normalized raw branching law is required. Finiteness of each actual spinal family weight and ancestral
presence are derived from the existing biased-tree law. No finite family,
cross moment, original variance, event independence or additional integrability
is assumed. The coefficients q may be infinite; finiteness of a numerical
second-moment envelope is a separate consequence when finite coefficients are
inserted. This theorem does not assert the complete survival lower bound.
-/
@[expose] public section
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open Combinatorics.Branching Combinatorics.UlamHarris
open ProbabilityTheory.BranchingProcess ProbabilityTheory.BranchingProcess.Spine
open ProbabilityTheory.BranchingProcess.Spine.LocalBias
open ProbabilityTheory.BranchingRandomWalk
open scoped _root_.ENNReal _root_.Classical
namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive
set_option backward.isDefEq.respectTransparency false

private theorem family_weight_ne_top {ι : Type*} (defaultChild : ι) (k : ℕ)
    (t : List ι → Option (ℝ ⊕ (LocalBias.ofWeight (ι := ι) weight).domain))
    (v : (LocalBias.ofWeight (ι := ι) weight).domain)
    (hv : t (List.ofFn (spinePrefix defaultChild t k)) = some (Sum.inr v))
    (hf : spineFamilyWeight (LocalBias.ofWeight weight) defaultChild k t ≠ ∞) :
    totalPotentialWeight realPotential (-1)
      (fun i : ι => (t (List.ofFn (spinePrefix defaultChild t k) ++ [i])).map (Sum.elim id Subtype.val)) ≠ ∞ := by
  have he : spineFamilyWeight (LocalBias.ofWeight weight) defaultChild k t =
      totalPotentialWeight realPotential (-1)
        (fun i : ι => (t (List.ofFn (spinePrefix defaultChild t k) ++ [i])).map (Sum.elim id Subtype.val)) / weight v.1 := by
    have hd : v.1 ∈ {s : ℝ | weight s ≠ 0 ∧ weight s ≠ ∞} := v.2
    unfold spineFamilyWeight
    simp_rw [stepWeight_comap,hv]
    simp only [Option.map_some,Sum.elim_inr,stepWeight,Option.elim_some,
      LocalBias.ofWeight,LocalBias.weighted,hd,ite_true]
    simp_rw [div_eq_mul_inv]
    unfold totalPotentialWeight
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    cases h : t (List.ofFn (spinePrefix defaultChild t k) ++ [i]) with
    | none => simp [h,realizedPotentialWeight,survive]
    | some e => simp [h,realizedPotentialWeight,survive,Step.potentialValue',Step.potentialAt?,weight,realPotential]
  rw [he] at hf
  intro htop
  exact hf (by rw [htop,div_eq_mul_inv,ENNReal.top_mul (ENNReal.inv_ne_zero.mpr (weight_ne_top v.1))])

private noncomputable def rootMean {ι : Type*}
    (B : LocalBias ℝ ι) (t : List ι → Option (ℝ ⊕ B.domain))
    (n : ℕ) (U : ℝ) (q : ℕ → ℝ≥0∞) (u : List ι) : ℝ≥0∞ :=
  if u.length ≤ n then (t u).bind (Sum.elim some (fun _ => none)) |>.elim 0
    (fun y => ENNReal.ofReal (Real.exp (U-y)) * q u.length) else 0

private theorem normal_sum_bound {ι : Type*} (B : LocalBias ℝ ι) (t : List ι → Option (ℝ ⊕ B.domain)) (f : ℕ → ι)
    (hc : distinguishedNodes t = Set.range (lineagePrefix f))
    (hp : ∀ u v : List ι, survive t (u++v) → survive t u)
    (n : ℕ) (U R : ℝ) (L : ℕ → ℝ) (q : ℕ → ℝ≥0∞)
    (hfin : ∀ k < n, totalPotentialWeight realPotential (-1)
      (fun i : ι => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)) ≠ ∞)
    (hcut : ∀ k < n, relativeSpinalWeight realPotential
      ((fun i : ι => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)),f k) ≤
        Real.log (1+Real.exp R))
    (hlo : ∀ k < n, L (k+1) ≤ ((t (lineagePrefix f (k+1))).map (Sum.elim id Subtype.val)).getD 0) :
    (∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, rootMean B t n U q u.1.2) ≤
    ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U-L (k+1)+R)) * q (k+1) := by
  have hsupport (u : List ι) (hu : rootMean B t n U q u ≠ 0) :
      u.length ≤ n ∧ survive t u := by
    by_cases h : u.length ≤ n
    · refine ⟨h,?_⟩
      cases he : t u with
      | none => exact False.elim (hu (by simp [rootMean,h,he]))
      | some x => exact ⟨x,he⟩
    · exact False.elim (hu (by simp [rootMean,h]))
  have ha (u : List ι) (hu : rootMean B t n U q u ≠ 0) (k : ℕ) : survive t (u.take k) :=
    hp (u.take k) (u.drop k) ((List.take_append_drop k u).symm ▸ (hsupport u hu).2)
  rw [tsum_normalEntrance_eq_spineSiblings t f hc n (rootMean B t n U q) ha
    (fun u hu => (hsupport u hu).1)]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  let ξ : Step ι ℝ := fun i => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)
  have hright : (t (lineagePrefix f (k+1))).any Sum.isRight = true := by
    change lineagePrefix f (k+1) ∈ distinguishedNodes t
    rw [hc]
    exact ⟨k+1,rfl⟩
  have hs : survive ξ (f k) := by
    rw [survive_iff_ne_none]
    intro h
    have he : t (lineagePrefix f (k+1)) = none := by
      have hh : (t (lineagePrefix f (k+1))).map (Sum.elim id Subtype.val) = none := by
        simpa only [ξ,lineagePrefix_succ] using h
      exact Option.map_eq_none_iff.mp hh
    have hh : t (lineagePrefix f k ++ [f k]) = none := by
      simpa only [lineagePrefix_succ] using he
    simp [hh] at hright
  have hw : realizedPotentialWeight realPotential (-1) ξ (f k) ≤
      ENNReal.ofReal (Real.exp (-L (k+1))) := by
    have hl := hlo k hkn
    obtain ⟨y,hy⟩ := hs
    have hv : ξ.potentialValue' realPotential (f k) = y := by
      simp [Step.potentialValue',Step.potentialAt?,hy]
    have hyl : L (k+1) ≤ y := by
      change L (k+1) ≤ ((t (lineagePrefix f (k+1))).map (Sum.elim id Subtype.val)).getD 0 at hl
      have hh : (t (lineagePrefix f (k+1))).map (Sum.elim id Subtype.val) = some y := by
        simpa only [ξ,lineagePrefix_succ] using hy
      simpa only [hh,Option.getD_some] using hl
    have hs' : survive ξ (f k) := ⟨y,hy⟩
    simp only [realizedPotentialWeight,ite_eq_left hs',neg_one_mul,hv]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hyl))
  have hb := siblingPotentialWeight_le_of_cutoff realPotential (ξ,f k) hs
    ((relativeSiblingWeight_cutoff_iff realPotential (ξ,f k) hs (hfin k hkn) R).mpr (hcut k hkn))
  calc
    _ ≤ ∑' i : ι, (ENNReal.ofReal (Real.exp U) * q (k+1)) *
        (if i = f k then 0 else realizedPotentialWeight realPotential (-1) ξ i) := by
      apply tsum_le_tsum
      intro i
      by_cases hi : i = f k
      · simp [hi]
      · simp only [hi,ite_false,ne_eq,not_false_eq_true,ite_true]
        have hlen : (lineagePrefix f k ++ [i]).length = k+1 := by simp
        rw [rootMean,ite_eq_left (by omega),hlen]
        cases he : t (lineagePrefix f k ++ [i]) with
        | none => simp [ξ,he,realizedPotentialWeight,survive]
        | some x =>
          cases x with
          | inr x => simp
          | inl y =>
            simp only [Option.bind_some,Sum.elim_inl,Option.elim_some]
            have hxi : ξ i = some y := by simp [ξ,he]
            simp only [realizedPotentialWeight,survive,hxi,Option.some.injEq,exists_eq',ite_true,
              Step.potentialValue',Step.potentialAt?,realPotential,Option.map_some,Option.getD_some,neg_one_mul]
            rw [show U-y = U+(-y) by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos U).le]
            exact le_of_eq (by ac_rfl)
    _ = (ENNReal.ofReal (Real.exp U) * q (k+1)) *
        (∑' i : ι, if i = f k then 0 else realizedPotentialWeight realPotential (-1) ξ i) :=
      ENNReal.tsum_mul_left
    _ ≤ (ENNReal.ofReal (Real.exp U) * q (k+1)) *
        (ENNReal.ofReal (Real.exp R) * ENNReal.ofReal (Real.exp (-L (k+1)))) :=
      mul_le_mul' le_rfl (by simpa only using hb.trans (mul_le_mul' le_rfl hw))
    _ = _ := by
      rw [show U-L (k+1)+R = U+(R+(-L (k+1))) by ring,
        Real.exp_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos U).le,
        ENNReal.ofReal_mul (Real.exp_pos R).le]
      ac_rfl

/-- The realized immigration-root exponential sum is controlled by exact
sibling cutoffs, without an additional family-finiteness hypothesis. -/
theorem ae_normalRoot_expWeight_sum_le
    {ι E : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    [MeasurableSpace E] (defaultChild : ι) (initial : ℝ)
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (U R : ℝ) (L : ℕ → ℝ) (q : ℕ → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨initial,weight_ne_zero initial,weight_ne_top initial⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      (∀ k < n, relativeSpinalWeight realPotential
        ((fun i : ι => (t (List.ofFn (spinePrefix defaultChild t k) ++ [i])).map
          (Sum.elim id Subtype.val)),spineRay defaultChild t k) ≤ Real.log (1+Real.exp R)) →
      (∀ k < n, L (k+1) ≤ ((t (List.ofFn (spinePrefix defaultChild t (k+1)))).map
        (Sum.elim id Subtype.val)).getD 0) →
      (∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then
          ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
            (fun y => ENNReal.ofReal (Real.exp (U-y)) * q u.1.2.length) else 0) ≤
        ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U-L (k+1)+R)) * q (k+1) := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨initial,weight_ne_zero initial,weight_ne_top initial⟩
  let := reproductionKernel_isMarkovKernel Q B hB
  filter_upwards [ae_treeKernel_spineRay Q B hB s defaultChild,
    State.ae_treeKernel_survive_prefix (reproductionKernel Q B) (some (Sum.inr s)),
    ae_spineFamilyWeight_ne_top Q B hB s defaultChild] with t hr hp hfinite hcut hlo
  let f := spineRay defaultChild t
  have hpre (k : ℕ) : List.ofFn (spinePrefix defaultChild t k) = lineagePrefix f k :=
    spinePrefix_eq_of_isRay defaultChild t f hr.1 hr.2 k
  have hfin (k : ℕ) : totalPotentialWeight realPotential (-1)
      (fun i : ι => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)) ≠ ∞ := by
    have hh := hr.1 k
    change (t (lineagePrefix f k)).any Sum.isRight = true at hh
    cases he : t (lineagePrefix f k) with
    | none => simp [he] at hh
    | some a =>
      cases a with
      | inl a => simp [he] at hh
      | inr a =>
        have hv : t (List.ofFn (spinePrefix defaultChild t k)) = some (Sum.inr a) := by rw [hpre]; exact he
        have hg := family_weight_ne_top defaultChild k t a hv (hfinite k)
        simpa only [hpre] using hg
  have h := normal_sum_bound B t f hr.2 hp n U R L q (fun k _ => hfin k)
    (fun k hk => by simpa only [hpre] using hcut k hk)
    (fun k hk => by simpa only [hpre] using hlo k hk)
  simpa only [rootMean] using h

/-- The realized immigration-root weighted sum bounds a payoff that depends on
the tree and is dominated, address by address, by the exponential endpoint
weight times the depth profile.

Unlike a payoff that does not see the tree, this form is not vacuous: the bound
is only required for the actual tree, so a payoff supported on present nodes of
the relevant tree is admissible.

This is the payoff-level form of `ae_normalRoot_expWeight_sum_le`: the realized
normal-root sum is controlled by the same exact sibling cutoffs and the same
position-dependent weight `exp (U - y) q (depth)`. No family-finiteness or
moment hypothesis is added. -/
theorem ae_normalRoot_payoff_sum_le
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (defaultChild : ι) (initial : ℝ)
    (φ : Potential ℝ) (μ : Measure (Step ι ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (U R : ℝ) (L : ℕ → ℝ) (q : ℕ → ℝ≥0∞)
    (g : (List ι → Option (ℝ ⊕ (LocalBias.ofWeight (ι := ι) weight).domain)) →
      List ι → ℝ≥0∞)
    (hg : ∀ (t : List ι → Option (ℝ ⊕ (LocalBias.ofWeight (ι := ι) weight).domain))
      (u : List ι), g t u ≤
        ((t u).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (U - y)) * q u.length)) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨initial,weight_ne_zero initial,weight_ne_top initial⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      (∀ k < n, relativeSpinalWeight realPotential
        ((fun i : ι => (t (List.ofFn (spinePrefix defaultChild t k) ++ [i])).map
          (Sum.elim id Subtype.val)),spineRay defaultChild t k) ≤ Real.log (1+Real.exp R)) →
      (∀ k < n, L (k+1) ≤ ((t (List.ofFn (spinePrefix defaultChild t (k+1)))).map
        (Sum.elim id Subtype.val)).getD 0) →
      (∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then g t u.1.2 else 0) ≤
        ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U-L (k+1)+R)) * q (k+1) := by
  dsimp only
  filter_upwards [ae_normalRoot_expWeight_sum_le defaultChild initial φ μ hb n U R L q]
    with t hbase hcut hlo
  refine le_trans (ENNReal.tsum_le_tsum (fun u => ?_)) (hbase hcut hlo)
  by_cases hlen : u.1.2.length ≤ n
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    exact hg t u.1.2
  · rw [ite_eq_right hlen, ite_eq_right hlen]

open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive in
/-- Coarse finiteness of the normal-root block sum: if the depth profile is at
most one and the lower corridor is nonnegative, the block sum is at most `n`
times `exp (U + R)`.

This is the `q ≤ 1` step that turns the exact sibling cutoff into a finite
number. The sharp version keeps `q ≤ Ψ` instead. -/
theorem sum_range_expWeight_le (n : ℕ) (U R : ℝ) (L : ℕ → ℝ) (q : ℕ → ℝ≥0∞)
    (hL : ∀ k, 0 ≤ L k) (hq : ∀ k, q k ≤ 1) :
    (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U - L (k+1) + R)) * q (k+1)) ≤
      ENNReal.ofReal (Real.exp (U + R)) * n := by
  calc (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U - L (k+1) + R)) * q (k+1))
      ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U + R)) * 1 := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        refine mul_le_mul' ?_ (hq (k+1))
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have := hL (k+1)
        linarith
    _ = ENNReal.ofReal (Real.exp (U + R)) * n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]

/-- Finite version of the block sum with the lower corridor replaced by the
minimum over the finitely many generations: with `q ≤ 1` the block sum is at most
`n · exp (U + R - Lmin)`, and the lower corridor need not be nonnegative. -/
theorem sum_range_expWeight_le_of_min (n : ℕ) (U R Lmin : ℝ) (L : ℕ → ℝ)
    (q : ℕ → ℝ≥0∞)
    (hmin : ∀ k ∈ Finset.range n, Lmin ≤ L (k+1)) (hq : ∀ k, q k ≤ 1) :
    (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U - L (k+1) + R)) * q (k+1)) ≤
      ENNReal.ofReal (Real.exp (U - Lmin + R)) * n := by
  calc (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U - L (k+1) + R)) * q (k+1))
      ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U - Lmin + R)) * 1 := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine mul_le_mul' ?_ (hq (k+1))
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have := hmin k hk
        linarith
    _ = ENNReal.ofReal (Real.exp (U - Lmin + R)) * n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]

/-- The realized first-normal-root payoff sum is finite, uniformly in the tree:
with depth profile at most one and a lower corridor bounded below by `Lmin` on the
`n` split generations, it is bounded by `n · exp (U - Lmin + R)`. The lower
corridor is not required to be nonnegative.

This is the coarse finite moment that the MRCA envelope needs, obtained from the
exact sibling cutoffs alone. -/
theorem ae_normalRoot_payoff_sum_le_coarse
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (defaultChild : ι) (initial : ℝ)
    (φ : Potential ℝ) (μ : Measure (Step ι ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (U R : ℝ) (L : ℕ → ℝ) (q : ℕ → ℝ≥0∞)
    (g : (List ι → Option (ℝ ⊕ (LocalBias.ofWeight (ι := ι) weight).domain)) →
      List ι → ℝ≥0∞)
    (hg : ∀ (t : List ι → Option (ℝ ⊕ (LocalBias.ofWeight (ι := ι) weight).domain))
      (u : List ι), g t u ≤
        ((t u).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (U - y)) * q u.length))
    (Lmin : ℝ) (hmin : ∀ k ∈ Finset.range n, Lmin ≤ L (k+1)) (hq : ∀ k, q k ≤ 1) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨initial,weight_ne_zero initial,weight_ne_top initial⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      (∀ k < n, relativeSpinalWeight realPotential
        ((fun i : ι => (t (List.ofFn (spinePrefix defaultChild t k) ++ [i])).map
          (Sum.elim id Subtype.val)),spineRay defaultChild t k) ≤ Real.log (1+Real.exp R)) →
      (∀ k < n, L (k+1) ≤ ((t (List.ofFn (spinePrefix defaultChild t (k+1)))).map
        (Sum.elim id Subtype.val)).getD 0) →
      (∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then g t u.1.2 else 0) ≤
        ENNReal.ofReal (Real.exp (U - Lmin + R)) * n := by
  dsimp only
  filter_upwards [ae_normalRoot_payoff_sum_le defaultChild initial φ μ hb n U R L q g hg]
    with t hbase hcut hlo
  exact (hbase hcut hlo).trans (sum_range_expWeight_le_of_min n U R Lmin L q hmin hq)

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive
end
