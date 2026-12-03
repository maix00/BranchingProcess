/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Limit
public import BranchProc.MeasureTheory.Function.ConditionalExpectation.NonnegativeLimit
public import BranchProc.MeasureTheory.Function.ConditionalExpectation.Map
public import BranchProc.Probability.Sequence.ExponentialSeries

namespace BranchProc

/-!
# Uniform integrability from actual spinal immigration

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `uniformIntegrable_totalWeight_of_spineSeries` proves UI of the original
  density martingale from almost-sure finiteness of the actual spinal prefix
  supremum and weighted full-family immigration series under the biased law.
  No finite expectation of the dominating series is assumed.
* `uniformIntegrable_totalWeight_of_negative_spineSlope` derives those
  summability premises from strict negative a.s. log-prefix slope, identical
  full-family marginal laws and a finite biased logarithmic moment, without
  requiring independence or higher moments.
* `uniformIntegrable_totalWeight_of_negative_spineMean` obtains that slope
  from native SLLN under integrable identically distributed pairwise independent
  actual log-prefix increments of negative mean. Family amplitudes need only
  identical marginal laws and a finite logarithmic moment.

This assembles the actual immigration cut, conditional Fatou and the existing
native RN/UI criterion, following Russell Lyons, *A Simple Path to Biggins'
Martingale Convergence for Branching Random Walk* (1997), proof of (iv) ⇒ (iii),
p. 5 of the corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. No new probability law is defined.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris _root_.Finset _root_.Filter
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]

set_option backward.isDefEq.respectTransparency false

/-- Actual spinal immigration, not an assumed global UI bound, controls the
whole-tree density. The random bound need not be integrable. -/
theorem uniformIntegrable_totalWeight_of_spineSeries
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α)
    (hprefix : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      (⨆ n, spineWeight B defaultChild n t) ≠ ∞)
    (hseries : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      (∑' n, spineWeight B defaultChild n t * spineFamilyWeight B defaultChild n t) ≠ ∞) :
    UniformIntegrable (fun n t => (totalWeight B n (State.treeHistory n t)).toReal)
      1 (State.treeKernel Q (some s.1)) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let P := treeKernel Q B hB (some (Sum.inr s))
  let G := fun t : List α → Option (S ⊕ B.domain) =>
    fun n (p : Unit × (Fin n → α)) => t (List.ofFn p.2)
  have hG : Measurable G := by fun_prop
  let K := reproductionKernel Q B
  let root : Option (S ⊕ B.domain) := some (Sum.inr s)
  have hmap : P.map G = State.pathKernel K root := State.treeKernel_generations K root
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  let ambient := (inferInstance : MeasurableSpace (List α → Option (S ⊕ B.domain)))
  let info := hL.measurableSpace.comap G
  let : MeasurableSpace (List α → Option (S ⊕ B.domain)) := ambient
  have hinfo : info ≤ ambient :=
    (MeasurableSpace.comap_mono hL.measurableSpace_le).trans hG.comap_le
  let erase := fun t : List α → Option (S ⊕ B.domain) =>
    fun u => (t u).map (Sum.elim id Subtype.val)
  have hErase : Measurable erase := Step.map_measurable
    (measurable_id.sumElim measurable_subtype_coe)
  let W := fun n (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) =>
    totalWeight B n (fun k p => (x k.1 p).map (Sum.elim id Subtype.val))
  have hW (n : ℕ) : Measurable (W n) := by
    apply (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
    have ho : Measurable (fun o : Option (S ⊕ B.domain) =>
        o.map (Sum.elim id Subtype.val)) :=
      measurable_option_map (measurable_id.sumElim measurable_subtype_coe)
    fun_prop
  let bound := fun t => (⨆ n, spineWeight B defaultChild n t) +
    ∑' n, spineWeight B defaultChild n t * spineFamilyWeight B defaultChild n t
  have hb : ∀ᵐ t ∂P, bound t ≠ ∞ := by
    filter_upwards [hprefix,hseries] with t hp hs
    exact ENNReal.add_ne_top.mpr ⟨hp,hs⟩
  have hc (n : ℕ) : P⁻[(fun t => W n (G t)) | info] ≤ᵐ[P] bound := by
    have hi := condLExp_totalWeight_le_immigrationMass Q B hB
      (Measure.dirac (fun _ : Unit => root)) n
    rw [← State.pathKernel_eq_generationPathLaw K root] at hi
    rw [← hmap] at hi
    have hm := condLExp_map_comp (μ := P) hG hL.measurableSpace_le (hW n)
    have hread (t : List α → Option (S ⊕ B.domain)) :
        (fun u => State.stateAt ((),u) (G t)) = t := by
      funext u
      simp only [State.stateAt,G,List.ofFn_get]
    filter_upwards [ae_of_ae_map hG.aemeasurable hi,hm,
      ae_immigrationMass_le_spineFamilySum Q B hB s defaultChild] with t hi hm hmass
    rw [hm] at hi
    rw [hread] at hi
    calc
      _ ≤ _ := hi
      _ ≤ spineWeight B defaultChild n t +
          ∑ k ∈ range n, spineWeight B defaultChild k t * spineFamilyWeight B defaultChild k t :=
        hmass n
      _ ≤ bound t := add_le_add (le_iSup (fun n => spineWeight B defaultChild n t) n)
        (sum_le_tsum (range n))
  have hlim : ∀ᵐ t ∂P, liminf (fun n => W n (G t)) atTop ≠ ∞ :=
    ae_liminf_ne_top_of_condLExp_le hinfo (fun n => ((hW n).comp hG).aemeasurable) hb hc
  let ν := P.map erase
  have hWeight (n : ℕ) : Measurable (fun t : List α → Option S =>
      totalWeight B n (State.treeHistory n t)) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hfinite : ∀ᵐ t ∂ν, limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop ≠ ∞ := by
    apply (ae_map_iff hErase.aemeasurable
      ((Measurable.limsup hWeight) (measurableSet_singleton ∞)).compl).mpr
    have ht := (ae_add_measure_iff.mp (ae_tendsto_totalWeight Q B hB s)).1
    have ht' := ae_of_ae_map hErase.aemeasurable ht
    filter_upwards [hlim,ht'] with t hl ht
    have he : limsup (fun n => totalWeight B n (State.treeHistory n (erase t))) atTop =
        liminf (fun n => W n (G t)) atTop := ht.limsup_eq.trans ht.liminf_eq.symm
    change limsup (fun n => totalWeight B n (State.treeHistory n (erase t))) atTop ≠ ∞
    rw [he]
    exact hl
  apply (uniformIntegrable_totalWeight_iff Q B hB s).mpr
  have hd := withDensity_limsup_totalWeight_add_restrict Q B hB s
  have hz : ν.restrict {t | limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop = ∞} = 0 := by
    rw [Measure.restrict_eq_zero]
    simpa only [not_not] using (ae_iff).mp hfinite
  change (State.treeKernel Q (some s.1)).withDensity
    (fun t => limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop) +
    ν.restrict {t | limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop = ∞} = ν at hd
  rw [hz,add_zero] at hd
  change ν ≪ State.treeKernel Q (some s.1)
  rw [← hd]
  exact withDensity_absolutelyContinuous _ _


/-- Strict negative a.s. slope of actual log-prefix weights, together with
identically distributed logarithmically integrable full-family observations,
implies UI. No independence of the family observations or between them and
the prefixes is required. No biased first moment of the full family is assumed. -/
theorem uniformIntegrable_totalWeight_of_negative_spineSlope
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α)
    {a : ℝ} (ha : a < 0)
    (hslope : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      Tendsto (fun n => Real.log (spineWeight B defaultChild n t).toReal / (n : ℝ))
        atTop (𝓝 a))
    (hfamily : ∀ n, IdentDistrib (fun t => (spineFamilyWeight B defaultChild n t).toReal)
      (fun t => (spineFamilyWeight B defaultChild 0 t).toReal)
      (treeKernel Q B hB (some (Sum.inr s))) (treeKernel Q B hB (some (Sum.inr s))))
    (hlog : Integrable (fun t => max (Real.log (spineFamilyWeight B defaultChild 0 t).toReal) 0)
      (treeKernel Q B hB (some (Sum.inr s)))) :
    UniformIntegrable (fun n t => (totalWeight B n (State.treeHistory n t)).toReal)
      1 (State.treeKernel Q (some s.1)) := by
  let P := treeKernel Q B hB (some (Sum.inr s))
  let R := spineWeight B defaultChild
  let Y := spineFamilyWeight B defaultChild
  have hdiscount : ∀ᵐ t ∂P, Summable (fun n => Real.exp (Real.log (R n t).toReal) * (Y n t).toReal) := by
    apply ae_summable_exp_mul_of_negative_slope_of_integrable_logPlus ha hslope hfamily
    simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using hlog
  have hsum : ∀ᵐ t ∂P,
      (∑' n, R n t) ≠ ∞ ∧ (∑' n, R n t * Y n t) ≠ ∞ := by
    filter_upwards [ae_spineWeights_finite Q B hB s defaultChild,hslope,hdiscount]
      with t hfinite ht hd
    have he : Summable (fun n => Real.exp (Real.log (R n t).toReal)) := by
      have hi := Asymptotics.summable_exp_mul_of_slope_gap
        (s := fun n => Real.log (R n t).toReal) (y := fun _ => (1 : ℝ)) (b := 0)
        (by simpa using ha) ht (Eventually.of_forall fun n => by simp)
      simpa only [mul_one] using hi
    have hR : Summable (fun n => (R n t).toReal) :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
        (fun _ => Real.le_exp_of_log_le le_rfl) he
    have hY : Summable (fun n => (R n t * Y n t).toReal) := by
      apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) _ hd
      intro n
      rw [ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_right (Real.le_exp_of_log_le le_rfl) ENNReal.toReal_nonneg
    have hr := hR.tsum_ofReal_ne_top
    have hy := hY.tsum_ofReal_ne_top
    have her : (∑' n, ENNReal.ofReal (R n t).toReal) = ∑' n, R n t :=
      tsum_congr fun n => ENNReal.ofReal_toReal (hfinite n).1
    have hey : (∑' n, ENNReal.ofReal (R n t * Y n t).toReal) = ∑' n, R n t * Y n t :=
      tsum_congr fun n => ENNReal.ofReal_toReal (hfinite n).2
    rw [her] at hr
    rw [hey] at hy
    exact ⟨hr,hy⟩
  apply uniformIntegrable_totalWeight_of_spineSeries Q B hB s defaultChild
  · filter_upwards [hsum] with t ht
    exact ne_top_of_le_ne_top ht.1 (iSup_le fun n => le_tsum (fun n => R n t) n)
  · exact hsum.mono fun _ ht => ht.2


/-- A moment-and-drift sufficient criterion on the actual biased tree.
Pairwise independence of the log-prefix increments suffices; amplitudes may
be dependent, and no independence between amplitudes and increments is needed.
All laws and moments are those of the existing biased tree. -/
theorem uniformIntegrable_totalWeight_of_negative_spineMean
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α)
    (hintegrable : Integrable (spineLogIncrement B defaultChild 0)
      (treeKernel Q B hB (some (Sum.inr s))))
    (hindep : Pairwise (fun i j => IndepFun (spineLogIncrement B defaultChild i)
      (spineLogIncrement B defaultChild j) (treeKernel Q B hB (some (Sum.inr s)))))
    (hident : ∀ n, IdentDistrib (spineLogIncrement B defaultChild n)
      (spineLogIncrement B defaultChild 0)
      (treeKernel Q B hB (some (Sum.inr s))) (treeKernel Q B hB (some (Sum.inr s))))
    (hmean : (∫ t, spineLogIncrement B defaultChild 0 t
      ∂treeKernel Q B hB (some (Sum.inr s))) < 0)
    (hfamily : ∀ n, IdentDistrib (fun t => (spineFamilyWeight B defaultChild n t).toReal)
      (fun t => (spineFamilyWeight B defaultChild 0 t).toReal)
      (treeKernel Q B hB (some (Sum.inr s))) (treeKernel Q B hB (some (Sum.inr s))))
    (hlog : Integrable (fun t => max (Real.log (spineFamilyWeight B defaultChild 0 t).toReal) 0)
      (treeKernel Q B hB (some (Sum.inr s)))) :
    UniformIntegrable (fun n t => (totalWeight B n (State.treeHistory n t)).toReal)
      1 (State.treeKernel Q (some s.1)) := by
  apply uniformIntegrable_totalWeight_of_negative_spineSlope Q B hB s defaultChild
    hmean _ hfamily hlog
  have hi := strong_law_ae (spineLogIncrement B defaultChild) hintegrable hindep hident
  simpa only [sum_spineLogIncrement,smul_eq_mul,div_eq_mul_inv,mul_comm] using hi

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
