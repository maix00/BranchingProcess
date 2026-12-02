import Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory ProbabilityTheory Combinatorics.Branching
open ProbabilityTheory.BranchingProcess.Spine
open scoped ENNReal

namespace HomogeneousSpineExamples

-- The inverse observation keeps the chosen index, even when all children
-- have the same state; erasing roles alone cannot recover this information.
example (i : Bool) : familyChild Subtype.val false
    (Step.distinguishChild (fun _ : Unit => True) (fun _ : Bool => some ()) i) =
      ((fun _ : Bool => some ()), i) :=
  familyChild_distinguishChild (fun _ : Unit => True) false _ i rfl trivial

-- Admissibility for ordinary child weights uses normalization, not a finite
-- offspring-count, positive weight at every child, or logarithmic moment.
example {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]
    (μ : Measure (Step ι S)) (w : S → ℝ≥0∞) (hw : Measurable w)
    (hmass : (∫⁻ ξ, ∑' i, (ξ i).elim 0 w ∂μ) = 1) :
    (LocalBias.ofFamilyDensity (fun ξ i => (ξ i).elim 0 w)).IsAdmissible
      (Kernel.const S μ) := by
  apply LocalBias.ofFamilyDensity_isAdmissible μ _
    (fun i => (measurable_option_elim 0 hw).comp (measurable_pi_apply i)) hmass
  apply ae_of_all
  intro ξ i hi
  cases he : ξ i with
  | none => simp [he] at hi
  | some t => exact ⟨t, rfl⟩

section Scores
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]
  (μ : Measure (Step ι S)) [SFinite μ]
  (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i)) (s : S) [MeasurableSingletonClass ι]

-- This is the original-law absolute log-factor moment, not an assumed
-- integrability premise on a separately constructed spinal random walk.
example : Integrable (fun p : Step ι S × ι => Real.log (r p.1 p.2).toReal)
      (LocalBias.familyChildKernel (Kernel.const S μ) (LocalBias.ofFamilyDensity r) s) ↔
    (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) < ∞ := by
  apply LocalBias.integrable_familyChildKernel_iff μ r hr s
  have hm : Measurable (fun p : Step ι S × ι => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  fun_prop

-- The logarithmic family moment is precisely an original-law Y log⁺Y
-- condition. No biased first moment of Y is requested.
example : Integrable (fun p : Step ι S × ι =>
      max (Real.log (∑' i, r p.1 i).toReal) 0)
      (LocalBias.familyChildKernel (Kernel.const S μ) (LocalBias.ofFamilyDensity r) s) ↔
    (∫⁻ ξ, (∑' i, r ξ i) *
      ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ := by
  have hm : Measurable (fun ξ => max (Real.log (∑' i, r ξ i).toReal) 0) := by
    have hsum : Measurable (fun ξ => ∑' i, r ξ i) := Measurable.tsum hr
    fun_prop
  simpa only [abs_of_nonneg (le_max_right (α := ℝ) _ 0)] using
    LocalBias.integrable_familyChildKernel_family_iff μ r hr s hm

end Scores
end HomogeneousSpineExamples

#print axioms ProbabilityTheory.BranchingProcess.Spine.distinguishedIndex
#print axioms ProbabilityTheory.BranchingProcess.Spine.distinguishedIndex_eq
#print axioms ProbabilityTheory.BranchingProcess.Spine.measurable_distinguishedIndex
#print axioms ProbabilityTheory.BranchingProcess.Spine.familyChild
#print axioms ProbabilityTheory.BranchingProcess.Spine.measurable_familyChild
#print axioms ProbabilityTheory.BranchingProcess.Spine.familyChild_distinguishChild
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.reproductionKernel_familyChild
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_familyChild
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.ofFamilyDensity
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.ofFamilyDensity_isAdmissible
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.familyChildKernel_const
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_familyChild_const
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_familyChildKernel_family
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.integrable_familyChildKernel_iff
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.integrable_familyChildKernel_family_iff
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_familyDensity_lt_top
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.integral_familyChildKernel
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.integral_familyChildKernel_normalized
