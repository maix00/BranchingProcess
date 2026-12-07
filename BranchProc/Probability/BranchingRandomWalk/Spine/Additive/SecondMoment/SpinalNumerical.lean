/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalEvent
public import BranchProc.Probability.BranchingProcess.State.Support
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Immigration

/-!
# Numerical integration of the actual first-normal-root weights

## Public declarations

* `ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalNumerical.normalRoot_expWeightIntegral_le`
  proves the actual integral of first-normal-root factors exp(U−y) q_(depth),
  on the full spinal corridor/cutoff event, is at most that event's probability
  times Σ_(k<n) exp(U−L_(k+1)+R) q_(k+1).
* `ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalNumerical.normalRoot_expWeightIntegral_ne_top`
  derives finiteness of that actual integral when the finite set of suffix
  coefficients q_(k+1), k<n, is finite.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.11, grouping the ordinary
continuation means by split generation. The reflected sign convention uses
exp(−position). This independent source reconstruction uses the shared
first-normal/ray-boundary reindexing, exact sibling-weight identity and
native nonnegative integration, but does not call Core's completed numerical
immigration bound. Finiteness of family weight follows from the existing actual biased
law; no finite family, cross moment or independent-event assumption is added.

The result evaluates the root-weight envelope from the fixed-root continuation
bound. It is not yet the integrated MRCA second moment or complete survival
lower bound: the remaining normal-subtree integral interchange and marked
entrance/final window are recorded in the source audit.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalNumerical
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

private theorem family_weight_ne_top (k : ℕ)
    (t : List ℕ → Option (ℝ ⊕ (LocalBias.ofWeight (ι := ℕ) weight).domain))
    (v : (LocalBias.ofWeight (ι := ℕ) weight).domain)
    (hv : t (List.ofFn (spinePrefix 0 t k)) = some (Sum.inr v))
    (hf : spineFamilyWeight (LocalBias.ofWeight weight) 0 k t ≠ ∞) :
    totalPotentialWeight realPotential (-1)
      (fun i : ℕ => (t (List.ofFn (spinePrefix 0 t k) ++ [i])).map (Sum.elim id Subtype.val)) ≠ ∞ := by
  have he : spineFamilyWeight (LocalBias.ofWeight weight) 0 k t =
      totalPotentialWeight realPotential (-1)
        (fun i : ℕ => (t (List.ofFn (spinePrefix 0 t k) ++ [i])).map (Sum.elim id Subtype.val)) / weight v.1 := by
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
    cases h : t (List.ofFn (spinePrefix 0 t k) ++ [i]) with
    | none => simp [h,realizedPotentialWeight,survive]
    | some e => simp [h,realizedPotentialWeight,survive,Step.potentialValue',Step.potentialAt?,weight,realPotential]
  rw [he] at hf
  intro htop
  exact hf (by rw [htop,div_eq_mul_inv,ENNReal.top_mul (ENNReal.inv_ne_zero.mpr (weight_ne_top v.1))])

private noncomputable def rootMean
    (B : LocalBias ℝ ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain))
    (n : ℕ) (U : ℝ) (q : ℕ → ℝ≥0∞) (u : List ℕ) : ℝ≥0∞ :=
  if u.length ≤ n then (t u).bind (Sum.elim some (fun _ => none)) |>.elim 0
    (fun y => ENNReal.ofReal (Real.exp (U-y)) * q u.length) else 0

private theorem normal_sum_bound (B : LocalBias ℝ ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) (f : ℕ → ℕ)
    (hc : distinguishedNodes t = Set.range (lineagePrefix f))
    (hp : ∀ u v : List ℕ, survive t (u++v) → survive t u)
    (n : ℕ) (U R : ℝ) (L : ℕ → ℝ) (q : ℕ → ℝ≥0∞)
    (hfin : ∀ k < n, totalPotentialWeight realPotential (-1)
      (fun i : ℕ => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)) ≠ ∞)
    (hcut : ∀ k < n, relativeSpinalWeight realPotential
      ((fun i : ℕ => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)),f k) ≤
        Real.log (1+Real.exp R))
    (hlo : ∀ k < n, L (k+1) ≤ ((t (lineagePrefix f (k+1))).map (Sum.elim id Subtype.val)).getD 0) :
    (∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, rootMean B t n U q u.1.2) ≤
    ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (U-L (k+1)+R)) * q (k+1) := by
  have hsupport (u : List ℕ) (hu : rootMean B t n U q u ≠ 0) :
      u.length ≤ n ∧ survive t u := by
    by_cases h : u.length ≤ n
    · refine ⟨h,?_⟩
      cases he : t u with
      | none => exact False.elim (hu (by simp [rootMean,h,he]))
      | some x => exact ⟨x,he⟩
    · exact False.elim (hu (by simp [rootMean,h]))
  have ha (u : List ℕ) (hu : rootMean B t n U q u ≠ 0) (k : ℕ) : survive t (u.take k) :=
    hp (u.take k) (u.drop k) ((List.take_append_drop k u).symm ▸ (hsupport u hu).2)
  rw [tsum_normalEntrance_eq_spineSiblings t f hc n (rootMean B t n U q) ha
    (fun u hu => (hsupport u hu).1)]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  let ξ : Step ℕ ℝ := fun i => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)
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
    _ ≤ ∑' i : ℕ, (ENNReal.ofReal (Real.exp U) * q (k+1)) *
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
        (∑' i : ℕ, if i = f k then 0 else realizedPotentialWeight realPotential (-1) ξ i) :=
      ENNReal.tsum_mul_left
    _ ≤ (ENNReal.ofReal (Real.exp U) * q (k+1)) *
        (ENNReal.ofReal (Real.exp R) * ENNReal.ofReal (Real.exp (-L (k+1)))) :=
      mul_le_mul' le_rfl (by simpa only using hb.trans (mul_le_mul' le_rfl hw))
    _ = _ := by
      rw [show U-L (k+1)+R = U+(R+(-L (k+1))) by ring,
        Real.exp_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos U).le,
        ENNReal.ofReal_mul (Real.exp_pos R).le]
      ac_rfl

private def treePath (B : LocalBias ℝ ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) :=
  fun (n : ℕ) (p : Unit × (Fin n → ℕ)) => t (List.ofFn p.2)

private theorem root_bound_ae {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℕ → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      treePath B t ∈ ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalEvent.spinalCorridorEvent B n L V R →
      (∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, rootMean B t n (V n) q u.1.2) ≤
        ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1) := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let := reproductionKernel_isMarkovKernel Q B hB
  filter_upwards [ae_treeKernel_spineRay Q B hB s 0,
    State.ae_treeKernel_survive_prefix (reproductionKernel Q B) (some (Sum.inr s)),
    ae_spineFamilyWeight_ne_top Q B hB s 0] with t hr hp hfinite hA
  let f := spineRay 0 t
  have hpre (k : ℕ) : List.ofFn (spinePrefix 0 t k) = lineagePrefix f k :=
    spinePrefix_eq_of_isRay 0 t f hr.1 hr.2 k
  have htr : (fun v => State.stateAt ((),v) (treePath B t)) = t := by
    funext v
    simp [State.stateAt,treePath]
  have hstate (u : List ℕ) : State.stateAt ((),u) (treePath B t) = t u := congrFun htr u
  have hfamily (u : List ℕ) : State.offspringStates ((),u) (treePath B t) =
      fun i => t (u ++ [i]) := by
    funext i
    change State.stateAt ((),u ++ [i]) (treePath B t) = _
    exact hstate _
  have hc := (ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalEvent.spinalCorridorEvent_iff_on_ray B
    (treePath B t) f (by rw [htr]; exact hr.2) n L V R).mp hA
  simp only [ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalEvent.spinalCorridorCondition,
    hstate,hfamily] at hc
  have htake (k : ℕ) (hk : k ≤ n) : (lineagePrefix f n).take k = lineagePrefix f k := by
    simpa only [length_lineagePrefix] using
      (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f hk)).symm
  have hfin (k : ℕ) : totalPotentialWeight realPotential (-1)
      (fun i : ℕ => (t (lineagePrefix f k ++ [i])).map (Sum.elim id Subtype.val)) ≠ ∞ := by
    have hh := hr.1 k
    change (t (lineagePrefix f k)).any Sum.isRight = true at hh
    cases he : t (lineagePrefix f k) with
    | none => simp [he] at hh
    | some a =>
      cases a with
      | inl a => simp [he] at hh
      | inr a =>
        have hv : t (List.ofFn (spinePrefix 0 t k)) = some (Sum.inr a) := by rw [hpre]; exact he
        have hg := family_weight_ne_top k t a hv (hfinite k)
        simpa only [hpre] using hg
  apply normal_sum_bound B t f hr.2 hp n (V n) R L q (fun k _ => hfin k)
  · intro k hk
    have hj : k < (lineagePrefix f n).length := by simpa using hk
    have h := hc.2 (⟨k,hj⟩ : Fin (lineagePrefix f n).length)
    have hget : (lineagePrefix f n).get ⟨k,hj⟩ = f k := by
      simp [lineagePrefix_eq_ofFn]
    simp only [htake k hk.le,hget] at h
    convert h using 1; rfl
  · intro k hk
    have hj : k+1 < (lineagePrefix f n).length+1 := by simp; omega
    have h := (hc.1 (⟨k+1,hj⟩ : Fin ((lineagePrefix f n).length+1))).1
    simpa only [htake (k+1) (by omega)] using h

/-- Exact sibling cutoffs retain the full-event probability when the actual
normal-root exponential weights are integrated. -/
theorem normalRoot_expWeightIntegral_le
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℕ → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ℕ)) => t (List.ofFn p.2)) ∈
      SpinalEvent.spinalCorridorEvent B n L V R}
    (∫⁻ t, A.indicator (fun t =>
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then
          ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
            (fun y => ENNReal.ofReal (Real.exp (V n-y)) * q u.1.2.length) else 0) t ∂P) ≤
      (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1)) * P A := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | treePath B t ∈ SpinalEvent.spinalCorridorEvent B n L V R}
  let C := ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1)
  have hA : MeasurableSet A :=
    (SpinalEvent.measurableSet_spinalCorridorEvent B n L V R).1.preimage
      (show Measurable (treePath B) from by fun_prop [treePath])
  calc
    _ ≤ ∫⁻ t, A.indicator (fun _ => C) t ∂P := by
      apply lintegral_mono_ae
      filter_upwards [root_bound_ae φ μ hb n L V R q] with t ht
      change A.indicator (fun t => ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)},
        rootMean B t n (V n) q u.1.2) t ≤ A.indicator (fun _ => C) t
      by_cases ha : t ∈ A
      · simp only [Set.indicator_of_mem ha]
        exact ht ha
      · simp only [Set.indicator_of_notMem ha,le_refl]
    _ = C * P A := by
      rw [lintegral_indicator_const hA]


/-- Finite uniform suffix envelopes give a finite actual root-weight integral,
without assuming a reproductive second moment. -/
theorem normalRoot_expWeightIntegral_ne_top
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℕ → ℝ≥0∞)
    (hq : ∀ k < n, q (k+1) ≠ ∞) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ℕ)) => t (List.ofFn p.2)) ∈
      SpinalEvent.spinalCorridorEvent B n L V R}
    (∫⁻ t, A.indicator (fun t =>
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then
          ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
            (fun y => ENNReal.ofReal (Real.exp (V n-y)) * q u.1.2.length) else 0) t ∂P) ≠ ∞ := by
  dsimp only
  have h := normalRoot_expWeightIntegral_le φ μ hb n L V R q
  dsimp only at h
  apply ne_top_of_le_ne_top _ h
  apply ENNReal.mul_ne_top
  · apply ENNReal.sum_ne_top.mpr
    intro k hk
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq k (Finset.mem_range.mp hk))
  · exact measure_ne_top _ _


end ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SecondMoment.SpinalNumerical

end BranchProc
