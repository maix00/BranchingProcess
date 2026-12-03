module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Survival
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Examples
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.Criterion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open scoped _root_.ENNReal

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

section OriginalLaw
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias _root_.Filter
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

-- Source sufficiency reaches mean-one terminal density from the raw original
-- law alone. No spinal iid, actual-increment moment or assumed UI is supplied.
lemma mean_one_terminal_density
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hlogFactor : (∑' i, ∫⁻ ξ, r ξ i *
      ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hdrift : (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0)
    (hlogFamily : (∫⁻ ξ, (∑' i, r ξ i) *
      ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞)
    (s : S) :
    (∫⁻ t, limsup (fun n => totalWeight (ofFamilyDensity r) n
      (BranchingProcess.State.treeHistory n t)) atTop
      ∂BranchingProcess.State.treeKernel (Kernel.const S μ) (some s)) = 1 := by
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  apply (absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one (Kernel.const S μ) B hB v).mp
  apply (uniformIntegrable_totalWeight_iff (Kernel.const S μ) B hB v).mp
  exact uniformIntegrable_totalWeight_of_homogeneous_moments μ r hr hmass hs
    hlogFactor hdrift hlogFamily s

-- An arbitrary underlying measure needs no probability instance supplied
-- separately when the complete observed law is a probability product.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (iidSequenceLaw ν) P) (hint : Integrable id ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ k ∈ Finset.range n, X ω k) / (n : ℝ))
      atTop (nhds (∫ x, x ∂ν)) := by
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using BranchProc.ProbabilityTheory.HasLaw.ae_tendsto_average (hX := hX) hint

end OriginalLaw
end HomogeneousSpineExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.distinguishedIndex
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.distinguishedIndex_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.measurable_distinguishedIndex
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.familyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.measurable_familyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.familyChild_distinguishChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.reproductionKernel_familyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_familyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ofFamilyDensity
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ofFamilyDensity_isAdmissible
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.familyChildKernel_const
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_familyChild_const
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_familyChildKernel_family
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.integrable_familyChildKernel_iff
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.integrable_familyChildKernel_family_iff
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_familyDensity_lt_top
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.integral_familyChildKernel
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.integral_familyChildKernel_normalized

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.generationFamilyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.measurable_generationFamilyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.generationFamilyChild_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.generationFamilyChild_eq_of_isRay
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_generationKernel_distinguishedChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_generationFamilyChild
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_spineFamilyPath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_homogeneous_spineScores
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_spineWeightPath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_spineLogIncrementPath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_spineLogIncrement
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_homogeneous_spineLog_slope
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.uniformIntegrable_totalWeight_of_homogeneous_moments
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_positive_homogeneous_logMean
#print axioms BranchProc.ProbabilityTheory.Kernel.trajMeasure_const
#print axioms BranchProc.ProbabilityTheory.HasLaw.ae_tendsto_average
#print axioms HomogeneousSpineExamples.mean_one_terminal_density

namespace HomogeneousSpineExamples
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias

-- A zero spinal logarithmic increment alone cannot imply degeneracy.
-- This unary deterministic tree conserves its entire density at every generation.
lemma unary_unitWeight_conservation (n : ℕ) :
    totalWeight (ofFamilyDensity (fun _ξ : Step Unit Unit => fun _i : Unit => 1)) n
      (fun _k _node => some ()) = 1 := by
  have ha (m : ℕ) (z : Fin m → Unit) :
      addressWeight (ofFamilyDensity (fun _ξ : Step Unit Unit => fun _i : Unit => 1)) m z
        (fun _k _node => some ()) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [addressWeight]
      rw [ih]
      simp [stepWeight, ofFamilyDensity]
  simp [totalWeight, ha]

-- The general iid-law entry needs only one absolute moment, and does not
-- ask for any variance or extra independence premise on this realization.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (iidSequenceLaw ν) P) (hint : Integrable id ν)
    (hmean : (∫ x, x ∂ν) = 0) (hne : ¬(id : ℝ → ℝ) =ᵐ[ν] 0) :
    ∀ᵐ ω ∂P, ¬BddAbove (Set.range (fun n => AdditivePath.displacement n (X ω))) :=
  BranchProc.ProbabilityTheory.HasLaw.ae_not_bddAbove_displacement_of_zeroMean (hX := hX) hint hmean hne

end HomogeneousSpineExamples

#print axioms BranchProc.ProbabilityTheory.IdentDistrib.integral_sub_eq_zero_of_integrable_sub
#print axioms BranchProc.ProbabilityTheory.RandomWalk.ae_eq_zero_of_stationary_reflection
#print axioms BranchProc.ProbabilityTheory.HasLaw.ae_not_bddAbove_displacement_of_zeroMean
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_zero_homogeneous_logMean
#print axioms HomogeneousSpineExamples.unary_unitWeight_conservation

-- An infinite positive moment is permitted: this lower bound uses only the
-- negative part of the increment law, with no sign assumption on a mean.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (iidSequenceLaw ν) P)
    (hneg : Integrable (fun x : ℝ => min x 0) ν) :
    ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop,
      ((∫ x : ℝ, min x 0 ∂ν)-1) * (n : ℝ) ≤ ∑ k ∈ Finset.range n, X ω k :=
  BranchProc.ProbabilityTheory.HasLaw.ae_eventually_sum_ge_mul_nat_of_integrable_negativePart (hX := hX) hneg

#print axioms BranchProc.MeasureTheory.lintegral_ofReal_le_mul_tsum_tail
#print axioms BranchProc.MeasureTheory.tsum_tail_eq_top_of_lintegral_eq_top
#print axioms BranchProc.ProbabilityTheory.HasLaw.ae_frequently_mul_nat_lt_of_infinite_positiveMoment
#print axioms BranchProc.ProbabilityTheory.HasLaw.ae_eventually_sum_ge_mul_nat_of_integrable_negativePart
#print axioms BranchProc.Asymptotics.limsup_mul_eq_top_of_log_rate_gap
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_infinite_homogeneous_logMoment

namespace HomogeneousSpineExamples
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias

-- Source supercriticality excludes the critical exception when every present
-- child has positive weight. Physical child count alone would not suffice.
example {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]
    (μ : Measure (Step ι S)) (r : Step ι S → ι → ℝ≥0∞)
    (hr : ∀ i, Measurable (r · i)) (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hp : ∀ᵐ ξ ∂μ, ∀ i, r ξ i = 0 ↔ ξ i = none)
    (hcount : 1 < ∫⁻ ξ, ∑' i, if ξ i = none then (0 : ℝ≥0∞) else 1 ∂μ) :
    (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0 := by
  apply logMoment_ne_zero_of_supercritical_positiveWeightCount μ r hr hmass
  have he : (fun ξ => ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1) =ᵐ[μ]
      (fun ξ => ∑' i, if ξ i = none then (0 : ℝ≥0∞) else 1) := by
    filter_upwards [hp] with ξ hξ
    exact tsum_congr fun i => by simp only [hξ i]
  rwa [lintegral_congr_ae he]

end HomogeneousSpineExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.weighted_logMoment_lt_top_of_negativePart_and_family

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.logMoment_ne_zero_of_supercritical_positiveWeightCount

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.not_ae_limsup_totalWeight_eq_zero_iff_homogeneous_moments

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.uniformIntegrable_totalWeight_iff_homogeneous_moments

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_limsup_totalWeight_eq_one_iff_homogeneous_moments

-- Two physical children can still carry just one positive unit weight.
-- Thus physical supercriticality alone cannot replace the criterion's
-- nonzero-log condition when zero weights are permitted.
example : (∑' i : Bool, ∫⁻ _ξ : Step Bool Unit,
    (if i then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal |Real.log (if i then (1 : ℝ≥0∞) else 0).toReal|
    ∂Measure.dirac (fun _ => some ())) = 0 := by
  simp [tsum_fintype]

namespace HomogeneousSpineExamples
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias _root_.Filter

-- The original physical supercriticality hypothesis is sufficient when all
-- present children, and only those children, have nonzero weights. No finite
-- family, normalization or logarithmic moment is supplied to this bridge.
lemma weightedRay_of_physical_supercriticality
    {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hp : ∀ᵐ ξ ∂μ, ∀ i, r ξ i = 0 ↔ ξ i = none)
    (hcount : 1 < ∫⁻ ξ, ∑' i, if ξ i = none then (0 : ℝ≥0∞) else 1 ∂μ) (s : S) :
    ¬ ∀ᵐ x ∂BranchingProcess.State.pathKernel (Kernel.const S μ) (some s),
      ∀ f : ℕ → ι, ∃ n, addressWeight (ofFamilyDensity r)
        (Combinatorics.UlamHarris.lineagePrefix f n).length
        (Combinatorics.UlamHarris.lineagePrefix f n).get
        (BranchingProcess.State.treeHistory
          (Combinatorics.UlamHarris.lineagePrefix f n).length
          (fun u => BranchingProcess.State.stateAt ((), u) x)) = 0 := by
  have hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t := by
    filter_upwards [hp] with ξ hξ i hi
    cases he : ξ i with
    | none => exact False.elim (hi ((hξ i).mpr he))
    | some t => exact ⟨t, rfl⟩
  apply not_ae_no_weightedRay_of_supercritical_positiveWeightCount μ r hr hs _ s
  have he : (fun ξ => ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1) =ᵐ[μ]
      (fun ξ => ∑' i, if ξ i = none then (0 : ℝ≥0∞) else 1) := by
    filter_upwards [hp] with ξ hξ
    exact tsum_congr fun i => by simp only [hξ i]
  rwa [lintegral_congr_ae he]

end HomogeneousSpineExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_ne_zero_of_density
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.not_ae_no_weightedRay_of_supercritical_positiveWeightCount
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.exists_supercritical_normalized_no_weightedRay
#print axioms HomogeneousSpineExamples.weightedRay_of_physical_supercriticality

namespace HomogeneousSpineExamples
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias _root_.Filter

-- A genuinely infinite deterministic family with infinite expected total
-- weight is admitted: survival needs no weight normalization or moment.
example :
    ¬ ∀ᵐ x ∂BranchingProcess.State.pathKernel
        (Kernel.const Unit (Measure.dirac (fun _ : ℕ => some ()))) (some ()),
      ∀ f : ℕ → ℕ, ∃ n, addressWeight
        (ofFamilyDensity (fun _ξ : Step ℕ Unit => fun _i : ℕ => (1 : ℝ≥0∞)))
        (Combinatorics.UlamHarris.lineagePrefix f n).length
        (Combinatorics.UlamHarris.lineagePrefix f n).get
        (BranchingProcess.State.treeHistory
          (Combinatorics.UlamHarris.lineagePrefix f n).length
          (fun u => BranchingProcess.State.stateAt ((), u) x)) = 0 := by
  apply not_ae_no_weightedRay_of_supercritical_positiveWeightCount
    (Measure.dirac (fun _ : ℕ => some ())) (fun _ _ => 1) (fun _ => measurable_const) ?_ ?_ ()
  · filter_upwards [ae_eq_dirac (id : Step ℕ Unit → Step ℕ Unit)] with ξ hξ
    change ξ = (fun _ : ℕ => some ()) at hξ
    subst ξ
    exact fun _ _ => ⟨(), rfl⟩
  · simp only [ite_false, one_ne_zero, lintegral_dirac]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    exact ENNReal.one_lt_top

end HomogeneousSpineExamples
