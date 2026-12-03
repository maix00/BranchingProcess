/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.PathLaw
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Immigration

namespace BranchProc

/-!
# Actual homogeneous spinal weights as family/index scores

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `treeKernel_spineLogIncrementPath` gives the marginal iid log-increment law.
* `treeKernel_spineWeightPath` identifies the complete joint path of actual
  log-prefix increments and family amplitudes with its native iid score law.
* `ae_homogeneous_spineScores` identifies the actual full-family weight and
  actual log-prefix increment with `∑ᵢr(ξ,i)` and `log r(ξ,I)` read from the
  same observed spinal family/index, simultaneously at every generation.

This is the observation bridge in Russell Lyons, *A Simple Path to Biggins'
Martingale Convergence for Branching Random Walk* (1997), (3)–(4) and proof
of (iv) ⇒ (iii), pp. 4–5, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. Positivity and finiteness of
actual prefix weights come from the existing local-density support theorem.
No moment or additional distributional premise is used here.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- The actual increment and family amplitude are scores of the same iid
observed family/index pair, rather than separately posited random variables. -/
theorem ae_homogeneous_spineScores (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (s : S) (d : ι) :
    ∀ᵐ t ∂treeKernel (Kernel.const S μ) (ofFamilyDensity r)
      (ofFamilyDensity_isAdmissible μ r hr hmass hs) (some (Sum.inr ⟨s, Set.mem_univ s⟩)),
      ∀ n, let p := generationFamilyChild Subtype.val d n (fun p => t (List.ofFn p.2))
        spineFamilyWeight (ofFamilyDensity r) d n t = ∑' i, r p.1 i ∧
        spineLogIncrement (ofFamilyDensity r) d n t = Real.log (r p.1 p.2).toReal := by
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  filter_upwards [ae_treeKernel_spineRay Q B hB v d,
    ae_spineLogIncrement_eq_log_stepWeight Q B hB v d] with t ht hlog n
  obtain ⟨hf, hc⟩ := ht
  let f := spineRay d t
  have hpref : List.ofFn (spinePrefix d t n) = lineagePrefix f n :=
    spinePrefix_eq_of_isRay d t f hf hc n
  have hread := generationFamilyChild_eq_of_isRay Subtype.val d t f hf hc n
  have hstate : ∃ w, t (lineagePrefix f n) = some (Sum.inr w) := by
    have hn := hf n
    change (t (lineagePrefix f n)).any Sum.isRight = true at hn
    cases he : t (lineagePrefix f n) with
    | none => rw [he] at hn; contradiction
    | some a => cases a with
      | inl a => rw [he] at hn; contradiction
      | inr w => exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := hstate
  dsimp only
  rw [hread]
  constructor
  · unfold spineFamilyWeight
    rw [hpref, hw]
    simp only [stepWeight, comap, ofFamilyDensity, Option.elim_some,
      Set.preimage_univ, Set.mem_univ, ite_true]
    rfl
  · rw [hlog n, hpref, hw]
    simp only [B, stepWeight, comap, ofFamilyDensity, Option.elim_some,
      Set.preimage_univ, Set.mem_univ, ite_true]
    rfl

/-- Actual log-prefix increments and actual family weights are jointly iid,
with exactly the raw-law family/index score distribution. -/
theorem treeKernel_spineWeightPath (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (s : S) (d : ι) :
    (treeKernel (Kernel.const S μ) (ofFamilyDensity r)
      (ofFamilyDensity_isAdmissible μ r hr hmass hs) (some (Sum.inr ⟨s, Set.mem_univ s⟩))).map
      (fun t n => (spineLogIncrement (ofFamilyDensity r) d n t,
        spineFamilyWeight (ofFamilyDensity r) d n t)) =
      iidSequenceLaw ((familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s).map
        (fun p => (Real.log (r p.1 p.2).toReal, ∑' i, r p.1 i))) := by
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  let g := fun p : Step ι S × ι => (Real.log (r p.1 p.2).toReal, ∑' i, r p.1 i)
  have hm : Measurable (fun p : Step ι S × ι => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  have hg : Measurable g := by
    have hsum : Measurable (fun p : Step ι S × ι => ∑' i, r p.1 i) :=
      (Measurable.tsum hr).comp measurable_fst
    fun_prop
  rw [← iidSequenceLaw_map_coordinatewise (familyChildKernel Q B s) g hg,
    ← treeKernel_spineFamilyPath μ r hr hmass hs s d,
    Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [ae_homogeneous_spineScores μ r hr hmass hs s d] with t ht
  funext n
  exact Prod.ext (ht n).2 (ht n).1

/-- The actual log-prefix increment sequence has the raw-law iid score law. -/
theorem treeKernel_spineLogIncrementPath
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (s : S) (d : ι) :
    (treeKernel (Kernel.const S μ) (ofFamilyDensity r)
      (ofFamilyDensity_isAdmissible μ r hr hmass hs) (some (Sum.inr ⟨s, Set.mem_univ s⟩))).map
      (fun t n => spineLogIncrement (ofFamilyDensity r) d n t) =
      iidSequenceLaw ((familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s).map
        (fun p => Real.log (r p.1 p.2).toReal)) := by
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  have hm : Measurable (fun p : Step ι S × ι => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  have hg : Measurable (fun p : Step ι S × ι =>
      (Real.log (r p.1 p.2).toReal, ∑' i, r p.1 i)) := by
    have hsum : Measurable (fun p : Step ι S × ι => ∑' i, r p.1 i) :=
      (Measurable.tsum hr).comp measurable_fst
    fun_prop
  have hpair : Measurable (fun t n => (spineLogIncrement B d n t,
      spineFamilyWeight B d n t)) := measurable_pi_iff.mpr fun n =>
    (measurable_spineLogIncrement B hB.measurableSet_domain hB.measurable_density d n).prodMk
      (measurable_spineFamilyWeight B hB.measurableSet_domain hB.measurable_density d n)
  have he := congrArg (Measure.map (fun x : ℕ → ℝ × ℝ≥0∞ => fun n => (x n).1))
    (treeKernel_spineWeightPath μ r hr hmass hs s d)
  rw [Measure.map_map (by fun_prop) hpair,
    iidSequenceLaw_map_coordinatewise _ Prod.fst measurable_fst,
    Measure.map_map measurable_fst hg] at he
  exact he

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
