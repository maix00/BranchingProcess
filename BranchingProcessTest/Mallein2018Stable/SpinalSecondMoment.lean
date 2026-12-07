/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.BranchingProcess.State.Support
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.ManyToOne
public import BranchProc.Combinatorics.UlamHarris.Line.RayBoundary
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.PathCount
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.PathLaw
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.Weight
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.MeasureTheory.Moments.PaleyZygmund
public import BranchingProcessTest.Mallein2018Stable.SpinalEvent
public import BranchingProcessTest.Mallein2018Stable.SpinalNumerical

/-!
# Actual marked-count MRCA integration and its second-moment probability ratio

## Public declarations

* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.markedCount_mrca_secondMoment`
  independently proves E[C²]≤exp(U)(E_hat[A]+Σ_(k<n)E_hat[A Σ_siblings Λ(u)])
  for the existing markedPathCount under the original additive tree law.
* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.ae_mrcaSum_eq_normalRootSum`
  identifies the actual finite MRCA descendant sum with the first-normal-root
  descendant sum almost surely under the same biased additive tree law.
  Ancestral presence is derived from canonical reproduction, not assumed.
* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.descendantIntegral_le_originalTubeMean`
  bounds the actual Λ(u) integral on the first-normal line by its original-law
  suffix tube mean, retaining the already measurable full-spine event.
* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.descendantIntegral_le_uniformTubeProbability`
  inserts the uniform suffix tube probability into that same actual integral,
  giving the factor exp(upper(n)−y) q at the inherited normal-root state y.

* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.normalDescendantIntegral_le_uniformTubeBounds`
  transports complete measurable count/event integrals through the existing
  tree/generation law identity and sums the actual normal-descendant estimates.
* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.markedCount_secondMoment_le_uniformTubeBounds`
  proves E[C²]≤exp(V_n) P_hat(A)(1+Σ_(k<n)exp(V_n−L_(k+1)+R) q_(k+1)).
* `BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.markedCount_probability_ratio_of_exponentialTubeBounds`
  derives a finite positive explicit denominator and the actual Cauchy–Schwarz
  probability ratio from exponential tube envelopes, without assuming a moment bound.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.11: fixed-generation spinal
compensation, actual MRCA descendant counts, finite sum over the split
parent generation k=0,...,n−1, and the second-moment ratio of p.10.
The reflected convention uses exp(−position), so counted endpoints≤U supply
exp(U). The density bound is proved from the raw-field/tree law and the
existing endpoint/root ratio telescope; it is not assumed.

No second count or tree model is constructed. `term` below is private support
for reindexing the existing markedPathCount by Mathlib's list/tuple equivalence.
The test reconstructs the compensation/integration proof directly and does not
import/call either completed Core spinal second-moment theorem. Shared inputs
are the existing general many-to-one theorem, the identified spinal path law,
the deterministic ray-boundary partition and native nonnegative integration. Recovery baseline:
396f36b690fd570b03fc2d04de298bebff31a11d.

The source reproductive cutoff is retained in the arbitrary measurable marked
payoff F. All actual descendant sums, correlated full-spine factors and endpoint
generations remain visible. No cross moment, finite offspring, original variance
or additional tail assumption is imposed. The actual Λ(u) is dominated by its suffix tube count, and the existing
first-normal conditional law gives the integrated original-law tube mean.
The shared general path many-to-one endpoint-weight bound turns the original
suffix mean into exp(upper(n)−y) q for any uniform suffix probability envelope.
This is still integrated with the same full-spine event; no independence is
used to remove that event.
The normal-root/generation reindexing, complete integral-law transfer and
numerical second-moment summation are proved on this same actual tree.
The whole spinal event is bounded through the already identified scalar
spinal path law; it is not a new probability measure. Exponential tube
envelopes give denominator positivity and finiteness, so the old conditional
quotient wrapper has been removed rather than retained as a parallel entry.
SpinalFirstMoment proves the actual finite marked entrance/first-moment
product with floor error and final window. Its uniform marked suffix lower
rate, the common suffix-upper mesh and the full stable survival lower
asymptotic are still open.
-/
@[expose] public section
namespace BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment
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

private theorem finite_mrca_bound {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (s : B.domain)
    (defaultChild : ι) (n : ℕ)
    (g : List ι → (List ι → Option S) → ℝ≥0∞)
    (hg : ∀ u, Measurable[State.treeFiltration u.length] (g u))
    (hdepth : ∀ t u, g u t ≠ 0 → u.length = n)
    (hunit : ∀ u t, g u t ≤ 1) (D : ℝ≥0∞)
    (hbudget : ∀ᵐ t ∂State.treeKernel Q (some s.1), ∀ u, g u t ≠ 0 →
      1 ≤ D * addressWeight B u.length u.get (State.treeHistory u.length t)) :
    (∫⁻ t, (∑' u, g u t) ^ 2 ∂State.treeKernel Q (some s.1)) ≤
      D * ((∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∂treeKernel Q B hB (some (Sum.inr s))) +
        ∑ k ∈ Finset.range n, ∫⁻ t,
          g (List.ofFn (spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : ι, if i ≠ spineRay defaultChild t k then
            ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂treeKernel Q B hB (some (Sum.inr s))) := by
  let : MeasurableSpace (List ι) := ⊤
  let : MeasurableSingletonClass (List ι) := by infer_instance
  let C (t : List ι → Option S) := ∑' u, g u t
  have hC : Measurable[State.treeFiltration n] C := by
    let : MeasurableSpace (List ι → Option S) := State.treeFiltration n
    change Measurable (fun t => ∑' u, g u t)
    apply Measurable.tsum
    intro u
    by_cases hu : u.length = n
    · change @Measurable _ _ (State.treeFiltration n) _ (g u)
      rw [← hu]
      exact hg u
    · have hz : g u = fun _ => 0 := by
        funext t
        by_contra h
        exact hu (hdepth t u h)
      rw [hz]
      exact measurable_const
  have hCg := hC.mono (State.treeFiltration.le n) le_rfl
  have hG (u : List ι) (hu : u.length = n) :
      Measurable[State.treeFiltration u.length] (fun t => g u t * C t) := by
    have hh : Measurable[State.treeFiltration u.length] C := by
      rw [hu]
      exact hC
    exact (hg u).mul hh
  have hi := lintegral_generationPayoff_eq Q B hB s defaultChild n
    (fun u t => g u t * C t) hG
  let W (t : List ι → Option S) := ∑' u : List ι, if u.length = n then
    addressWeight B u.length u.get (State.treeHistory u.length t) * (g u t * C t) else 0
  have hW : Measurable W := by
    apply Measurable.tsum
    intro u
    by_cases hu : u.length = n
    · simp only [hu,ite_true]
      exact ((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density _ _).comp
        (State.measurable_treeHistory _)).mul
        (((hg u).mono (State.treeFiltration.le _) le_rfl).mul hCg)
    · simp only [hu,ite_false]
      exact measurable_const
  have hp : ∀ᵐ t ∂State.treeKernel Q (some s.1), C t ^ 2 ≤ D * W t := by
    filter_upwards [hbudget] with t ht
    dsimp only [C,W]
    rw [pow_two, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro u
    by_cases hz : g u t = 0
    · simp only [hz,zero_mul,mul_zero,ite_self,le_refl]
    · have hu := hdepth t u hz
      simp only [hu,ite_true]
      calc
        _ = 1 * (g u t * ∑' v, g v t) := (one_mul _).symm
        _ ≤ (D * addressWeight B u.length u.get (State.treeHistory u.length t)) *
            (g u t * ∑' v, g v t) := mul_le_mul' (ht u hz) le_rfl
        _ = _ := mul_assoc _ _ _
  let erase (t : List ι → Option (S ⊕ B.domain)) :=
    fun u => (t u).map (Sum.elim id Subtype.val)
  let A (t : List ι → Option (S ⊕ B.domain)) :=
    g (List.ofFn (spinePrefix defaultChild t n)) (erase t)
  let G (k : ℕ) (t : List ι → Option (S ⊕ B.domain)) :=
    ∑' i : ι, if i ≠ spineRay defaultChild t k then
      ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v) (erase t) else 0
  have he : Measurable erase := Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hj : Measurable (fun p : (List ι → Option S) × List ι => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun u => (hg u).mono (State.treeFiltration.le _) le_rfl)
  have hn (k : ℕ) : Measurable (fun t : List ι → Option (S ⊕ B.domain) =>
      List.ofFn (spinePrefix defaultChild t k)) :=
    (measurable_of_countable List.ofFn).comp (measurable_spinePrefix defaultChild k)
  have hA : Measurable A := hj.comp (he.prodMk (hn n))
  have hGG (k : ℕ) : Measurable (G k) := by
    apply Measurable.tsum
    intro i
    apply Measurable.ite
    · exact (measurableSet_eq_fun measurable_const
        ((measurable_pi_apply k).comp (measurable_spineRay defaultChild))).compl
    · apply Measurable.tsum
      intro v
      exact hj.comp (he.prodMk ((measurable_of_countable
        (fun u : List ι => (u ++ [i]) ++ v)).comp (hn k)))
    · exact measurable_const
  have hs : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      A t * C (erase t) ≤ A t + ∑ k ∈ Finset.range n, A t * G k t := by
    filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
    obtain ⟨f,⟨hf,hcarrier⟩,_⟩ := ht
    have hfn (k : ℕ) := spinePrefix_eq_of_isRay defaultChild t f hf hcarrier k
    have hfr := spineRay_eq_of_isRay defaultChild t f hf hcarrier
    have hc := tsum_generation_eq_ray_add_siblings f n (fun u => g u (erase t))
      (hdepth (erase t))
    have hscalar : g (lineagePrefix f n) (erase t) * C (erase t) ≤
        g (lineagePrefix f n) (erase t) +
          ∑ k ∈ Finset.range n, g (lineagePrefix f n) (erase t) *
            (∑' i : ι, if i ≠ f k then ∑' v : List ι,
              g ((lineagePrefix f k ++ [i]) ++ v) (erase t) else 0) := by
      change g (lineagePrefix f n) (erase t) * (∑' u, g u (erase t)) ≤ _
      rw [hc, mul_add, Finset.mul_sum]
      apply add_le_add _ le_rfl
      exact (mul_le_mul' le_rfl (hunit _ _)).trans_eq (mul_one _)
    simpa only [A,G,hfn,hfr] using hscalar
  calc
    _ ≤ ∫⁻ t, D * W t ∂State.treeKernel Q (some s.1) := lintegral_mono_ae hp
    _ = D * ∫⁻ t, W t ∂State.treeKernel Q (some s.1) := lintegral_const_mul _ hW
    _ = D * ∫⁻ t, A t * C (erase t) ∂treeKernel Q B hB (some (Sum.inr s)) := by
      rw [show (∫⁻ t, W t ∂State.treeKernel Q (some s.1)) = _ from hi]
    _ ≤ D * ∫⁻ t, A t + ∑ k ∈ Finset.range n, A t * G k t
        ∂treeKernel Q B hB (some (Sum.inr s)) := mul_le_mul' le_rfl (lintegral_mono_ae hs)
    _ = _ := by
      rw [lintegral_add_left hA]
      have hsum := lintegral_finsetSum (μ := treeKernel Q B hB (some (Sum.inr s)))
        (Finset.range n) (f := fun k t => A t * G k t) (fun k _ => hA.mul (hGG k))
      exact congrArg (fun z => D * ((∫⁻ t, A t
        ∂treeKernel Q B hB (some (Sum.inr s))) + z)) hsum
private theorem endpoint_density_budget {ι E : Type*} [MeasurableSpace E] (φ : Potential E)
    (field : StepField ι E) (u : List ι) (y U : ℝ)
    (hy : stateTree (fun (x : ℝ) e => x + φ e) 0 field u = some y) (hU : y ≤ U) :
    1 ≤ ENNReal.ofReal (Real.exp U) *
      BranchingProcess.Spine.LocalBias.addressWeight (BranchingProcess.Spine.LocalBias.ofWeight weight) u.length u.get
        (State.treeHistory u.length (stateTree (fun (x : ℝ) e => x + φ e) 0 field)) := by
  let t := stateTree (fun (x : ℝ) e => x + φ e) 0 field
  have hs : surviveAlong field [] u := by
    by_contra h
    simp only [stateTree,stateAlong?,h,ite_false] at hy
    simp at hy
  have hr : (State.treeHistory u.length t ⟨0,by simp⟩ ((),fun j : Fin 0 => j.elim0)).elim 0 weight = 1 := by
    simp [State.treeHistory,t,weight]
  have hroot : (State.treeHistory u.length t ⟨0,by simp⟩ ((),fun j : Fin 0 => j.elim0)).elim 0 weight ≠ 0 ∧
      (State.treeHistory u.length t ⟨0,by simp⟩ ((),fun j : Fin 0 => j.elim0)).elim 0 weight ≠ ∞ := by
    rw [hr]
    norm_num
  have ht := BranchingProcess.Spine.addressWeight_eq_endpointRatio weight u.length u.get (State.treeHistory u.length t) hroot
  have hall : ∀ k : Fin u.length,
      (State.treeHistory u.length t ⟨k.1,by simp⟩ ((),Fin.take k.1 (Nat.le_of_lt k.isLt) u.get)).elim 0 weight ≠ 0 ∧
      (State.treeHistory u.length t ⟨k.1,by simp⟩ ((),Fin.take k.1 (Nat.le_of_lt k.isLt) u.get)).elim 0 weight ≠ ∞ := by
    intro k
    rw [State.treeHistory,Fin.ofFn_take_get]
    have hp : surviveAlong field [] (u.take k) := by
      apply surviveAlong_prefix field (u.take k) (u.drop k)
      simpa only [List.take_append_drop] using hs
    simp [t,stateTree,stateAlong?,hp,weight_ne_zero,weight_ne_top]
  rw [ite_eq_left hall,hr] at ht
  simp only [State.treeHistory,List.ofFn_get,div_one] at ht
  change 1 ≤ ENNReal.ofReal (Real.exp U) * BranchingProcess.Spine.addressWeight weight u.length u.get (State.treeHistory u.length t)
  rw [ht,show t u = some y from hy]
  simp only [Option.elim_some,weight]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  calc
    1 = ENNReal.ofReal (Real.exp 0) := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

private theorem ae_endpoint_density_budget {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (U : ℝ) (g : List ι → (List ι → Option ℝ) → ℝ≥0∞)
    (hg : ∀ u, Measurable (g u))
    (hend : ∀ t u, g u t ≠ 0 → ∃ y, t u = some y ∧ y ≤ U) :
    ∀ᵐ t ∂State.treeKernel (offspringKernel φ μ) (some 0), ∀ u, g u t ≠ 0 →
      1 ≤ ENNReal.ofReal (Real.exp U) *
        BranchingProcess.Spine.LocalBias.addressWeight (BranchingProcess.Spine.LocalBias.ofWeight weight)
          u.length u.get (State.treeHistory u.length t) := by
  have hR (u : List ι) : Measurable (fun t : List ι → Option ℝ =>
      ENNReal.ofReal (Real.exp U) * BranchingProcess.Spine.LocalBias.addressWeight (BranchingProcess.Spine.LocalBias.ofWeight weight)
        u.length u.get (State.treeHistory u.length t)) :=
    measurable_const.mul ((BranchingProcess.Spine.measurable_addressWeight measurable_weight _ _).comp
      (State.measurable_treeHistory _))
  have hA : MeasurableSet {t : List ι → Option ℝ | ∀ u, g u t ≠ 0 →
      1 ≤ ENNReal.ofReal (Real.exp U) * BranchingProcess.Spine.LocalBias.addressWeight (BranchingProcess.Spine.LocalBias.ofWeight weight)
        u.length u.get (State.treeHistory u.length t)} := by
    convert MeasurableSet.iInter (fun u : List ι =>
      (measurableSet_eq_fun (hg u) (measurable_const (a := (0 : ℝ≥0∞)))).union
        (measurableSet_le (measurable_const (a := (1 : ℝ≥0∞))) (hR u))) using 1
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_union,or_iff_not_imp_left]
  rw [← map_stateTree_law φ μ 0]
  have hm : Measurable (stateTree (fun (x : ℝ) e => x + φ e) 0 : StepField ι E → List ι → Option ℝ) :=
    (stateTree_measurable (fun (x : ℝ) e => x + φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  apply (ae_map_iff hm.aemeasurable hA).mpr
  exact Filter.Eventually.of_forall (fun field u hu => by
    obtain ⟨y,hy,hU⟩ := hend _ u hu
    exact endpoint_density_budget φ field u y U hy hU)

/-- The finite MRCA integral bound under the actual original additive BRW law,
with the inverse density controlled by its endpoint position as in Mallein
arXiv:1503.03762v2, proof of Lemma 3.4, p.11. -/
private theorem additive_mrca_bound
    {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (g : List ι → (List ι → Option ℝ) → ℝ≥0∞)
    (hg : ∀ u, Measurable[State.treeFiltration u.length] (g u))
    (hdepth : ∀ t u, g u t ≠ 0 → u.length = n)
    (hunit : ∀ u t, g u t ≤ 1) (U : ℝ)
    (hend : ∀ t u, g u t ≠ 0 → ∃ y, t u = some y ∧ y ≤ U) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    (∫⁻ t, (∑' u, g u t) ^ 2 ∂State.treeKernel Q (some s.1)) ≤
      ENNReal.ofReal (Real.exp U) * ((∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) +
        ∑ k ∈ Finset.range n, ∫⁻ t,
          g (List.ofFn (spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : ι, if i ≠ spineRay defaultChild t k then
            ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) := by
  dsimp only
  exact finite_mrca_bound
    (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight weight)
    (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ) measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y))
    ⟨0, weight_ne_zero 0, weight_ne_top 0⟩ defaultChild n g hg hdepth hunit
    (ENNReal.ofReal (Real.exp U))
    (ae_endpoint_density_budget φ μ U g
      (fun u => (hg u).mono (State.treeFiltration.le _) le_rfl) hend)

private noncomputable def term (n : ℕ) (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (u : List ℕ) (t : List ℕ → Option ℝ) :=
  if u.length = n ∧ survive t u then
    F (State.ancestralHistory 0 n u t,
      fun j : Fin n => relativeSpinalWeight realPotential
        ((fun i => t (u.take j ++ [i])), u.getD j 0)) else 0
private theorem count_eq_tsum (n : ℕ) (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (t : List ℕ → Option ℝ) :
    State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F t =
      ∑' u, term n F u t := by
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change State.markedPathCount _ _ _ _ _ = ∑' p : Σ k, Fin k → ℕ, term n F (List.ofFn p.2) t
  rw [tsum_sigma',tsum_eq_single n]
  · unfold State.markedPathCount
    apply tsum_congr
    intro z
    have hz (j : Fin n) : (List.ofFn z).getD j 0 = z j := by simp
    simp only [term,List.length_ofFn, true_and,hz]
  · intro k hk
    simp [term,hk]

private theorem measurable_term (n : ℕ) {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (u : List ℕ) : Measurable[State.treeFiltration u.length] (term n F u) := by
  by_cases hu : u.length = n
  · let : MeasurableSpace (List ℕ → Option ℝ) := State.treeFiltration u.length
    apply Measurable.ite
    · convert (State.measurable_tree_apply (S := ℝ) u (le_refl _)) measurableSet_option_none.compl using 1
      ext t
      simp [survive_iff_ne_none,hu]
    · apply hF.comp
      apply Measurable.prodMk
      · exact State.measurable_ancestralHistory 0 n u
      · apply measurable_pi_iff.mpr
        intro j
        apply (relativeSpinalWeight_measurable_fixedSlot realPotential (u.getD j 0)).comp
        apply measurable_pi_iff.mpr
        intro i
        exact State.measurable_tree_apply (u.take j ++ [i]) (by
          simp only [List.length_append,List.length_take,List.length_singleton]
          omega)
    · exact measurable_const
  · have hz : term n F u = fun _ => 0 := by funext t; simp [term,hu]
    rw [hz]
    exact measurable_const

private theorem descendant_count_le_suffix_count (n : ℕ) (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hunit : ∀ p, F p ≤ 1) (lower upper : ℕ → ℝ)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), lower j ≤ p.1 j ∧ p.1 j ≤ upper j)
    (u : List ℕ) (hu : u.length ≤ n) (t : List ℕ → Option ℝ) :
    (∑' v : List ℕ, term n F (u ++ v) t) ≤
      State.markedPathCount 0 (fun _ : Step ℕ ℝ × ℕ => ()) (n-u.length)
        (fun p => if ∀ j : Fin (n-u.length+1),
          lower (u.length+j) ≤ p.1 j ∧ p.1 j ≤ upper (u.length+j) then 1 else 0)
        (fun v => t (u ++ v)) := by
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ k, Fin k → ℕ, term n F (u ++ List.ofFn p.2) t) ≤ _
  rw [tsum_sigma',tsum_eq_single (n-u.length)]
  · unfold State.markedPathCount
    apply tsum_le_tsum
    intro z
    dsimp only
    by_cases ht : term n F (u ++ List.ofFn z) t = 0
    · rw [ht]
      exact zero_le
    · have hcond : (u ++ List.ofFn z).length = n ∧ survive t (u ++ List.ofFn z) := by
        by_contra h
        exact ht (by rw [term,ite_eq_right h])
      have hs : survive (fun v => t (u ++ v)) (List.ofFn z) := hcond.2
      rw [ite_eq_left hs]
      have hf : F (State.ancestralHistory 0 n (u ++ List.ofFn z) t,
          fun j : Fin n => relativeSpinalWeight realPotential
            ((fun i => t ((u ++ List.ofFn z).take j ++ [i])), (u ++ List.ofFn z).getD j 0)) ≠ 0 := by
        simpa only [term,ite_eq_left hcond] using ht
      have hp := hpath _ hf
      have hgood : ∀ j : Fin (n-u.length+1),
          lower (u.length+j) ≤ State.ancestralHistory 0 (n-u.length) (List.ofFn z)
            (fun v => t (u ++ v)) j ∧
          State.ancestralHistory 0 (n-u.length) (List.ofFn z)
            (fun v => t (u ++ v)) j ≤ upper (u.length+j) := by
        intro j
        have hj : u.length + j < n+1 := by omega
        have h := hp ⟨u.length+j,hj⟩
        have he : (u ++ List.ofFn z).take (u.length+j) = u ++ (List.ofFn z).take j := by
          rw [List.take_append,List.take_of_length_le (by omega)]
          simp
        simpa only [State.ancestralHistory,he] using h
      rw [ite_eq_left hgood,term,ite_eq_left hcond]
      exact hunit _
  · intro k hk
    apply _root_.tsum_eq_zero_iff.mpr
    intro z
    have hh : (u ++ List.ofFn z).length ≠ n := by simp; omega
    rw [term,ite_eq_right (fun h => hh h.1)]

/-- Mallein v2 Lemma 3.4, p.11, actual marked-count second moment, before
 estimating the retained descendant integrals by stable tube probabilities. -/
theorem markedCount_mrca_secondMoment
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1) (U : ℝ)
    (hterminal : ∀ p, F p ≠ 0 → p.1 ⟨n,by omega⟩ ≤ U) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ℕ) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    let g (u : List ℕ) (t : List ℕ → Option ℝ) :=
      if u.length = n ∧ survive t u then
        F (State.ancestralHistory 0 n u t, fun j : Fin n =>
          relativeSpinalWeight realPotential ((fun i => t (u.take j ++ [i])), u.getD j 0)) else 0
    (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F t) ^ 2
      ∂State.treeKernel Q (some s.1)) ≤
      ENNReal.ofReal (Real.exp U) * ((∫⁻ t, g (List.ofFn (spinePrefix 0 t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) +
        ∑ k ∈ Finset.range n, ∫⁻ t,
          g (List.ofFn (spinePrefix 0 t n))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : ℕ, if i ≠ spineRay 0 t k then
            ∑' v : List ℕ, g ((List.ofFn (spinePrefix 0 t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) := by
  dsimp only
  have hd : ∀ t u, term n F u t ≠ 0 → u.length = n := by
    intro t u h
    by_cases hu : u.length = n
    · exact hu
    · exact False.elim (h (by simp [term,hu]))
  have hu : ∀ u t, term n F u t ≤ 1 := by
    intro u t
    unfold term
    split_ifs
    · exact hunit _
    · exact zero_le_one
  have hend : ∀ t u, term n F u t ≠ 0 → ∃ y, t u = some y ∧ y ≤ U := by
    intro t u h
    have hh : u.length = n ∧ survive t u := by
      by_contra hh
      exact h (by simp [term,hh])
    obtain ⟨y,hy⟩ := hh.2
    refine ⟨y,hy,?_⟩
    have hf : F (State.ancestralHistory 0 n u t,
        fun j : Fin n => relativeSpinalWeight realPotential
          ((fun i => t (u.take j ++ [i])),u.getD j 0)) ≠ 0 := by
      simpa only [term,ite_eq_left hh] using h
    have hp := hterminal _ hf
    simpa only [State.ancestralHistory,← hh.1,List.take_length,hy,Option.getD_some] using hp
  have h := additive_mrca_bound φ μ hboundary 0 n (term n F)
    (measurable_term n hF) hd hu U hend
  simp_rw [← count_eq_tsum] at h
  simpa only [term] using h

/-- The actual MRCA descendant sum is the same first-normal-root sum used
by the ordinary conditional subtree law. Present ancestors are explicit here;
the canonical tree law supplies them almost surely without a moment condition. -/
private theorem mrcaSum_eq_normalRootSum
    (B : BranchingProcess.Spine.LocalBias ℝ ℕ)
    (t : List ℕ → Option (ℝ ⊕ B.domain)) (f : ℕ → ℕ)
    (hcarrier : distinguishedNodes t = Set.range (lineagePrefix f))
    (hprefix : ∀ u v : List ℕ, survive t (u ++ v) → survive t u)
    (n : ℕ) (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    let g (u : List ℕ) := ∑' v : List ℕ,
      if (u ++ v).length = n ∧ survive (fun w => (t w).map (Sum.elim id Subtype.val)) (u ++ v) then
        F (State.ancestralHistory 0 n (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)),
          fun j : Fin n => relativeSpinalWeight realPotential
            ((fun i => (t ((u ++ v).take j ++ [i])).map (Sum.elim id Subtype.val)),
              (u ++ v).getD j 0)) else 0
    (∑ k ∈ Finset.range n, ∑' i : ℕ,
      if i ≠ f k then g (lineagePrefix f k ++ [i]) else 0) =
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, g u.1.2 := by
  dsimp only
  let erase (w : List ℕ) := (t w).map (Sum.elim id Subtype.val)
  let g (u : List ℕ) := ∑' v : List ℕ, term n F (u ++ v) erase
  have hw (u : List ℕ) (hu : g u ≠ 0) :
      ∃ v : List ℕ, term n F (u ++ v) erase ≠ 0 := by
    by_contra h
    apply hu
    exact tsum_eq_zero_iff.mpr (fun v => by simpa using not_exists.mp h v)
  have hterm (u v : List ℕ) (hv : term n F (u ++ v) erase ≠ 0) :
      (u ++ v).length = n ∧ survive t (u ++ v) := by
    have hh : (u ++ v).length = n ∧ survive erase (u ++ v) := by
      by_contra h
      exact hv (by rw [term,ite_eq_right h])
    refine ⟨hh.1,?_⟩
    rw [survive_iff_ne_none] at hh ⊢
    intro hnone
    exact hh.2 (by simp [erase,hnone])
  have hs (u : List ℕ) (hu : g u ≠ 0) (k : ℕ) : survive t (u.take k) := by
    obtain ⟨v,hv⟩ := hw u hu
    have h := hterm u v hv
    have h' := hprefix u v h.2
    have he : u.take k ++ u.drop k = u := List.take_append_drop k u
    exact hprefix (u.take k) (u.drop k) (he.symm ▸ h')
  have hd (u : List ℕ) (hu : g u ≠ 0) : u.length ≤ n := by
    obtain ⟨v,hv⟩ := hw u hu
    have h := (hterm u v hv).1
    simp only [List.length_append] at h
    omega
  have h := tsum_normalEntrance_eq_spineSiblings t f hcarrier n g hs hd
  simpa only [g,term,erase] using h.symm

/-- On the actual biased additive tree, no extra ancestral-support premise is
needed: the canonical reproduction law and its unique spine give the exact
MRCA/first-normal-root identification almost surely. -/
theorem ae_mrcaSum_eq_normalRootSum
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ℕ) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      let g (u : List ℕ) := ∑' v : List ℕ,
        if (u ++ v).length = n ∧ survive (fun w => (t w).map (Sum.elim id Subtype.val)) (u ++ v) then
          F (State.ancestralHistory 0 n (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)),
            fun j : Fin n => relativeSpinalWeight realPotential
              ((fun i => (t ((u ++ v).take j ++ [i])).map (Sum.elim id Subtype.val)),
                (u ++ v).getD j 0)) else 0
      (∑ k ∈ Finset.range n, ∑' i : ℕ,
        if i ≠ spineRay 0 t k then g (List.ofFn (spinePrefix 0 t k) ++ [i]) else 0) =
        ∑' u : RootIndexed.Line.firstEntrance
          {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, g u.1.2 := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ℕ) weight
  let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hboundary y)
  let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
  let := reproductionKernel_isMarkovKernel Q B hB
  filter_upwards [State.ae_treeKernel_survive_prefix (reproductionKernel Q B)
    (some (Sum.inr s)), ae_treeKernel_spineRay Q B hB s 0] with t ht hf
  obtain ⟨hray,hcarrier⟩ := hf
  have hp (k : ℕ) : List.ofFn (spinePrefix 0 t k) = lineagePrefix (spineRay 0 t) k :=
    spinePrefix_eq_of_isRay 0 t (spineRay 0 t) hray hcarrier k
  simp_rw [hp]
  exact mrcaSum_eq_normalRootSum B t (spineRay 0 t) hcarrier ht n F

/-- The actual source descendant count under its full ancestral constraints is
controlled by the ordinary-law suffix tube mean at a first normal root.
This is Mallein v2 Lemma 3.4, p.11, the conditional Λ(u) estimate, integrated
against the already observable full-spine event. -/
theorem descendantIntegral_le_originalTubeMean
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (B : BranchingProcess.Spine.LocalBias ℝ ℕ)
    (hB : B.IsAdmissible (offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (n : ℕ) (lower upper : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), lower j ≤ p.1 j ∧ p.1 j ≤ upper j)
    (u : RootIndexed.TreeNode Unit ℕ) (hu : u.2.length ≤ n) :
    let Q := offspringKernel φ μ
    let := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    let P := State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial
    let G (h : Fin (n-u.2.length+1) → ℝ) : ℝ≥0∞ :=
      if ∀ j : Fin (n-u.2.length+1), lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j) then 1 else 0
    let g (v : List ℕ) (t : List ℕ → Option ℝ) :=
      if v.length = n ∧ survive t v then
        F (State.ancestralHistory 0 n v t, fun j : Fin n =>
          relativeSpinalWeight realPotential ((fun i => t (v.take j ++ [i])),v.getD j 0)) else 0
    (∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalEvent.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ∑' v : List ℕ, g (u.2 ++ v)
          (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) x ∂P) ≤
    ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalEvent.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ((State.stateAt u x).bind (Sum.elim some (fun _ => none))).elim 0 (fun y =>
          ∫⁻ field, BranchingRandomWalk.Spine.pathGeneration φ (n-u.2.length) G y field
            ∂offspringFieldLaw μ)) x ∂P := by
  dsimp only
  let Q := offspringKernel φ μ
  let := reproductionKernel_isMarkovKernel Q B hB
  let P := State.generationPathLaw (reproductionKernel Q B) initial
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  let G (h : Fin (n-u.2.length+1) → ℝ) : ℝ≥0∞ :=
    if ∀ j : Fin (n-u.2.length+1), lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j) then 1 else 0
  have hG : Measurable G := by
    apply Measurable.ite
    · convert MeasurableSet.iInter (fun j : Fin (n-u.2.length+1) =>
        (measurableSet_le (measurable_const (a := lower (u.2.length+j)))
          (measurable_pi_apply j)).inter
        (measurableSet_le (measurable_pi_apply j)
          (measurable_const (a := upper (u.2.length+j))))) using 1
      ext h
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
    · exact measurable_const
    · exact measurable_const
  let W := fun x => {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
    (SpinalEvent.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
      State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential)
        (n-u.2.length) (fun p => G p.1) (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
  have hi := SpinalEvent.immigration_count_on_spinalCorridor_condLExp_le
    φ μ B hB initial u 0 (n-u.2.length) n lower upper R
    (hG.comp measurable_fst) hG (fun _ _ => le_rfl)
  calc
    _ ≤ ∫⁻ x, W x ∂P := by
      apply lintegral_mono
      intro x
      by_cases hx : u ∈ normalEntranceLine B x
      · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hx)]
        dsimp only [W]
        rw [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hx)]
        apply mul_le_mul' le_rfl
        have hd := descendant_count_le_suffix_count n F hunit lower upper hpath u.2 hu
          (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))
        exact hd
      · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ normalEntranceLine B x} from hx)]
        simp [W,hx]
    _ = ∫⁻ x, P⁻[W | hL.measurableSpace] x ∂P :=
      (lintegral_condLExp hL.measurableSpace_le P W).symm
    _ ≤ _ := lintegral_mono_ae hi

/-- The fixed normal-root Λ(u) integral has the source's numerical suffix
probability factor. The full-spine event remains inside the same integral;
no independence between this event and the offspring family is used. -/
theorem descendantIntegral_le_uniformTubeProbability
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (B : BranchingProcess.Spine.LocalBias ℝ ℕ)
    (hB : B.IsAdmissible (offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (n : ℕ) (lower upper : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), lower j ≤ p.1 j ∧ p.1 j ≤ upper j)
    (u : RootIndexed.TreeNode Unit ℕ) (hu : u.2.length ≤ n)
    (q : ℝ≥0∞)
    (hprob : ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-u.2.length+1),
        lower (u.2.length+j) ≤ ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ≤ upper (u.2.length+j)} ≤ q) :
    let Q := offspringKernel φ μ
    let := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    let P := State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial
    let g (v : List ℕ) (t : List ℕ → Option ℝ) :=
      if v.length = n ∧ survive t v then
        F (State.ancestralHistory 0 n v t, fun j : Fin n =>
          relativeSpinalWeight realPotential ((fun i => t (v.take j ++ [i])),v.getD j 0)) else 0
    (∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalEvent.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ∑' v : List ℕ, g (u.2 ++ v)
          (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) x ∂P) ≤
    ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalEvent.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ((State.stateAt u x).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (upper n-y)) * q)) x ∂P := by
  dsimp only
  have hi := descendantIntegral_le_originalTubeMean φ μ B hB initial n lower upper R
    hunit hpath u hu
  dsimp only at hi
  apply hi.trans
  apply lintegral_mono
  intro x
  by_cases hx : u ∈ normalEntranceLine B x
  · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hx)]
    apply mul_le_mul' le_rfl
    cases he : ((State.stateAt u x).bind (Sum.elim some (fun _ => none))) with
    | none => simp only [Option.elim_none,le_refl]
    | some y =>
      simp only [Option.elim_some]
      let C : Set (Fin (n-u.2.length+1) → ℝ) :=
        {h | ∀ j : Fin (n-u.2.length+1), lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j)}
      have hC : MeasurableSet C := by
        convert MeasurableSet.iInter (fun j : Fin (n-u.2.length+1) =>
          (measurableSet_le (measurable_const (a := lower (u.2.length+j)))
            (measurable_pi_apply j)).inter
          (measurableSet_le (measurable_pi_apply j)
            (measurable_const (a := upper (u.2.length+j))))) using 1
        ext h
        simp only [C,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
      have ht : ∀ h ∈ C, h ⟨n-u.2.length,Nat.lt_succ_self _⟩ ≤ upper n := by
        intro h hh
        have hlast := (hh ⟨n-u.2.length,Nat.lt_succ_self _⟩).2
        have hhindex : u.2.length+(n-u.2.length) = n := by omega
        simpa only [hhindex] using hlast
      have hm := BranchingRandomWalk.Spine.lintegral_pathGeneration_le_exp_mul_spineProbability φ μ hboundary
        (n-u.2.length) y (upper n) C hC ht
      have hG : C.indicator (fun _ => (1 : ℝ≥0∞)) =
          fun h => if ∀ j : Fin (n-u.2.length+1),
            lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j) then 1 else 0 := by
        funext h
        simp only [Set.indicator,C,Set.mem_ofPred_eq]
      rw [hG] at hm
      exact hm.trans (mul_le_mul' le_rfl (hprob y))
  · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ normalEntranceLine B x} from hx),le_refl]

private def generations (B : LocalBias ℝ ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) :=
  fun (n : ℕ) (p : Unit × (Fin n → ℕ)) => t (List.ofFn p.2)

private theorem stateAt_generations (B : LocalBias ℝ ℕ)
    (t : List ℕ → Option (ℝ ⊕ B.domain)) (u : RootIndexed.TreeNode Unit ℕ) :
    State.stateAt u (generations B t) = t u.2 := by
  rcases u with ⟨r,u⟩
  cases r
  simp [State.stateAt,generations]

private theorem lintegral_generations {S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step ℕ S)) [IsMarkovKernel K] (initial : Option S)
    (f : (Π n : ℕ, (Unit × (Fin n → ℕ)) → Option S) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂State.generationPathLaw K (Measure.dirac (fun _ : Unit => initial))) =
      ∫⁻ t, f (fun n (p : Unit × (Fin n → ℕ)) => t (List.ofFn p.2))
        ∂State.treeKernel K initial := by
  rw [← State.pathKernel_eq_generationPathLaw,← State.treeKernel_generations K initial]
  exact lintegral_map hf (by fun_prop)

private theorem measurable_normalFactor (B : LocalBias ℝ ℕ) (U : ℝ) (q : ℝ≥0∞) :
    Measurable (fun o : Option (ℝ ⊕ B.domain) =>
      (o.bind (Sum.elim some (fun _ => none))).elim 0 (fun y => ENNReal.ofReal (Real.exp (U-y))*q)) := by
  have h : Measurable (fun o : Option (ℝ ⊕ B.domain) =>
      o.elim (0 : ℝ≥0∞) (Sum.elim (fun y => ENNReal.ofReal (Real.exp (U-y))*q) (fun _ => 0))) :=
    measurable_option_elim _ ((show Measurable
      (fun y : ℝ => ENNReal.ofReal (Real.exp (U-y))*q) from by fun_prop).sumElim measurable_const)
  convert h using 1
  funext o
  cases o with
  | none => rfl
  | some x => cases x <;> rfl

private theorem tree_descendant_integral_bound
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (B : LocalBias ℝ ℕ)
    (hB : B.IsAdmissible (offspringKernel φ μ)) (initial : Option (ℝ ⊕ B.domain))
    (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (u : RootIndexed.TreeNode Unit ℕ) (hu : u.2.length ≤ n) (q : ℝ≥0∞)
    (hprob : ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-u.2.length+1),
        L (u.2.length+j) ≤ ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ≤ V (u.2.length+j)} ≤ q) :
    let P := LocalBias.treeKernel (offspringKernel φ μ) B hB initial
    (∫⁻ t, {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      (SpinalEvent.spinalCorridorEvent B n L V R).indicator (fun _ => 1) (generations B t) *
        ∑' v : List ℕ, term n F (u.2 ++ v) (fun w => (t w).map (Sum.elim id Subtype.val))) t ∂P) ≤
    ∫⁻ t, {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      (SpinalEvent.spinalCorridorEvent B n L V R).indicator (fun _ => 1) (generations B t) *
        ((t u.2).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (V n-y))*q)) t ∂P := by
  let Q := offspringKernel φ μ
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  let A := SpinalEvent.spinalCorridorEvent B n L V R
  let f := fun x : Π k : ℕ, (Unit × (Fin k → ℕ)) → Option (ℝ ⊕ B.domain) =>
    {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
    A.indicator (fun _ => 1) x * ∑' v : List ℕ, term n F (u.2++v)
      (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) x
  let g := fun x : Π k : ℕ, (Unit × (Fin k → ℕ)) → Option (ℝ ⊕ B.domain) =>
    {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
    A.indicator (fun _ => 1) x * ((State.stateAt u x).bind
      (Sum.elim some (fun _ => none))).elim 0 (fun y => ENNReal.ofReal (Real.exp (V n-y))*q)) x
  have hA : MeasurableSet A := (SpinalEvent.measurableSet_spinalCorridorEvent B n L V R).1
  have hmem : MeasurableSet {x | u ∈ normalEntranceLine B x} := hL.toIsRandomLine.measurableSet_mem u
  have he : Measurable (fun x : Π k : ℕ, (Unit × (Fin k → ℕ)) → Option (ℝ ⊕ B.domain) =>
      fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val)) := by
    apply measurable_pi_iff.mpr
    intro w
    exact (measurable_option_map (measurable_id.sumElim measurable_subtype_coe)).comp
      (by fun_prop [State.stateAt])
  have hcount : Measurable (fun x => ∑' v : List ℕ, term n F (u.2++v)
      (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) :=
    Measurable.tsum (fun v => ((measurable_term n hF (u.2++v)).mono
      (State.treeFiltration.le _) le_rfl).comp he)
  have hf : Measurable f := ((measurable_const.indicator hA).mul hcount).indicator hmem
  have hg : Measurable g := ((measurable_const.indicator hA).mul
    ((measurable_normalFactor B (V n) q).comp (by fun_prop [State.stateAt]))).indicator hmem
  have h := descendantIntegral_le_uniformTubeProbability φ μ hb B hB
    (Measure.dirac (fun _ : Unit => initial)) n L V R hunit hpath u hu q hprob
  change (∫⁻ x, f x ∂State.generationPathLaw (reproductionKernel Q B)
    (Measure.dirac (fun _ : Unit => initial))) ≤ ∫⁻ x, g x ∂State.generationPathLaw (reproductionKernel Q B)
    (Measure.dirac (fun _ : Unit => initial)) at h
  rw [lintegral_generations _ _ f hf,lintegral_generations _ _ g hg] at h
  have hfunc_f : (fun t => f (generations B t)) =
      (fun t => {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
        A.indicator (fun _ => 1) (generations B t) * ∑' v : List ℕ,
          term n F (u.2++v) (fun w => (t w).map (Sum.elim id Subtype.val))) t) := by
    funext t
    by_cases hu' : u ∈ normalEntranceLine B (generations B t)
    · dsimp only [f]
      rw [Set.indicator_of_mem (show generations B t ∈ {x | u ∈ normalEntranceLine B x} from hu'),
        Set.indicator_of_mem (show t ∈ {t | u ∈ normalEntranceLine B (generations B t)} from hu')]
      simp only [stateAt_generations]
    · simp [f,hu']
  have hfunc_g : (fun t => g (generations B t)) =
      (fun t => {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
        A.indicator (fun _ => 1) (generations B t) * ((t u.2).bind
          (Sum.elim some (fun _ => none))).elim 0 (fun y => ENNReal.ofReal (Real.exp (V n-y))*q)) t) := by
    funext t
    by_cases hu' : u ∈ normalEntranceLine B (generations B t)
    · dsimp only [g]
      rw [Set.indicator_of_mem (show generations B t ∈ {x | u ∈ normalEntranceLine B x} from hu'),
        Set.indicator_of_mem (show t ∈ {t | u ∈ normalEntranceLine B (generations B t)} from hu')]
      simp only [stateAt_generations]
    · simp [g,hu']
  change (∫⁻ t, f (generations B t) ∂State.treeKernel (reproductionKernel Q B) initial) ≤
    ∫⁻ t, g (generations B t) ∂State.treeKernel (reproductionKernel Q B) initial at h
  rw [hfunc_f,hfunc_g] at h
  exact h

private theorem normalLine_generations (B : LocalBias ℝ ℕ)
    (t : List ℕ → Option (ℝ ⊕ B.domain)) :
    normalEntranceLine B (generations B t) = RootIndexed.Line.firstEntrance
      {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)} := by
  dsimp only [normalEntranceLine,State.firstEntranceLine]
  congr 1
  ext ⟨r,u⟩
  cases r
  simp only [Set.mem_ofPred_eq,Set.mem_range,stateAt_generations]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,hy⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨Sum.inl y,⟨y,rfl⟩,hy⟩

private theorem tsum_root_membership (L : Set (Unit × List ℕ)) (f : List ℕ → ℝ≥0∞) :
    (∑' u : List ℕ, if ((),u) ∈ L then f u else 0) = ∑' u : L, f u.1.2 := by
  symm
  rw [tsum_subtype L (fun u : Unit × List ℕ => f u.2)]
  change (∑' u : Unit × List ℕ, if u ∈ L then f u.2 else 0) = _
  rw [tsum_prod (f := fun r u => if (r,u) ∈ L then f u else 0)]
  simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton]

/-- The actual normal-descendant counts, after conditioning and transporting
all observables to the same tree law, satisfy the source's numerical root sum.
The complete spinal event contributes its probability without independence. -/
theorem normalDescendantIntegral_le_uniformTubeBounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (q : ℕ → ℝ≥0∞)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y increment j ≤ V (k+j)} ≤ q k) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ℕ)) => t (List.ofFn p.2)) ∈
      SpinalEvent.spinalCorridorEvent B n L V R}
    let g (u : List ℕ) (t : List ℕ → Option ℝ) :=
      if u.length = n ∧ survive t u then F (State.ancestralHistory 0 n u t,
        fun j : Fin n => relativeSpinalWeight realPotential
          ((fun i => t (u.take j ++ [i])),u.getD j 0)) else 0
    (∫⁻ t, A.indicator (fun t => ∑' u : List ℕ,
      if u.length ≤ n ∧ ((),u) ∈ normalEntranceLine B
          (fun (k : ℕ) (p : Unit × (Fin k → ℕ)) => t (List.ofFn p.2)) then
        ∑' v : List ℕ, g (u++v) (fun w => (t w).map (Sum.elim id Subtype.val)) else 0) t ∂P) ≤
      (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1)) * P A := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R}
  let C (u : List ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) :=
    ∑' v : List ℕ, term n F (u++v) (fun w => (t w).map (Sum.elim id Subtype.val))
  let X (u : List ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) := if u.length ≤ n then
    {t | ((),u) ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      A.indicator (fun _ => 1) t * C u t) t else 0
  let Y (u : List ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) := if u.length ≤ n then
    {t | ((),u) ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      A.indicator (fun _ => 1) t * ((t u).bind (Sum.elim some (fun _ => none))).elim 0
        (fun y => ENNReal.ofReal (Real.exp (V n-y))*q u.length)) t else 0
  have hgen : Measurable (generations B) := by fun_prop [generations]
  have hA : MeasurableSet A := (SpinalEvent.measurableSet_spinalCorridorEvent B n L V R).1.preimage hgen
  have hmem (u : List ℕ) : MeasurableSet {t | ((),u) ∈ normalEntranceLine B (generations B t)} :=
    ((isOptionalLine_normalEntranceLine (Root := Unit) B).toIsRandomLine.measurableSet_mem ((),u)).preimage hgen
  have he : Measurable (fun t : List ℕ → Option (ℝ ⊕ B.domain) =>
      fun w => (t w).map (Sum.elim id Subtype.val)) :=
    Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hC (u : List ℕ) : Measurable (C u) :=
    Measurable.tsum (fun v => ((measurable_term n hF (u++v)).mono
      (State.treeFiltration.le _) le_rfl).comp he)
  have hX (u : List ℕ) : Measurable (X u) := by
    dsimp only [X]
    split_ifs
    · exact ((measurable_const.indicator hA).mul (hC u)).indicator (hmem u)
    · exact measurable_const
  have hY (u : List ℕ) : Measurable (Y u) := by
    dsimp only [Y]
    split_ifs
    · exact ((measurable_const.indicator hA).mul
        ((measurable_normalFactor B (V n) (q u.length)).comp (measurable_pi_apply u))).indicator (hmem u)
    · exact measurable_const
  have hXY (u : List ℕ) : (∫⁻ t, X u t ∂P) ≤ ∫⁻ t, Y u t ∂P := by
    by_cases hu : u.length ≤ n
    · simp only [X,Y,ite_eq_left hu]
      exact tree_descendant_integral_bound φ μ hb B hB (some (Sum.inr s)) n L V R hF hunit hpath
        ((),u) hu (q u.length) (hprob u.length hu)
    · simp [X,Y,hu]
  have hleft (t : List ℕ → Option (ℝ ⊕ B.domain)) :
      A.indicator (fun t => ∑' u : List ℕ, if u.length ≤ n ∧
        ((),u) ∈ normalEntranceLine B (generations B t) then C u t else 0) t = ∑' u, X u t := by
    by_cases ha : t ∈ A
    · rw [Set.indicator_of_mem ha]
      apply tsum_congr
      intro u
      by_cases hu : u.length ≤ n <;>
        by_cases hm : ((),u) ∈ normalEntranceLine B (generations B t) <;>
        simp [X,hu,hm,ha]
    · simp [X,ha,Set.indicator]
  have hright (t : List ℕ → Option (ℝ ⊕ B.domain)) : (∑' u, Y u t) =
      A.indicator (fun t => ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (V n-y))*q u.1.2.length) else 0) t := by
    by_cases ha : t ∈ A
    · rw [Set.indicator_of_mem ha]
      let H (u : List ℕ) := if u.length ≤ n then
        ((t u).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (V n-y))*q u.length) else 0
      change (∑' u, Y u t) = ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, H u.1.2
      rw [← tsum_root_membership _ H]
      apply tsum_congr
      intro u
      by_cases hu : u.length ≤ n <;>
        by_cases hm : ((),u) ∈ RootIndexed.Line.firstEntrance
          {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)} <;>
        simp [Y,H,hu,ha,normalLine_generations,hm,Set.indicator]
    · simp [Y,ha,Set.indicator]
  calc
    _ = ∫⁻ t, ∑' u, X u t ∂P := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall hleft
    _ = ∑' u, ∫⁻ t, X u t ∂P := lintegral_tsum (fun u => (hX u).aemeasurable)
    _ ≤ ∑' u, ∫⁻ t, Y u t ∂P := tsum_le_tsum hXY
    _ = ∫⁻ t, ∑' u, Y u t ∂P := (lintegral_tsum (fun u => (hY u).aemeasurable)).symm
    _ = _ := lintegral_congr_ae (Filter.Eventually.of_forall hright)
    _ ≤ _ := SpinalNumerical.normalRoot_expWeightIntegral_le φ μ hb n L V R q

private theorem ae_spinal_term_le_corridor
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R)) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      term n F (List.ofFn (spinePrefix 0 t n)) (fun w => (t w).map (Sum.elim id Subtype.val)) ≤
      {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R}.indicator (fun _ => 1) t := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  filter_upwards [ae_treeKernel_spineRay Q B hB s 0] with t hr
  let u := List.ofFn (spinePrefix 0 t n)
  let erase := fun w => (t w).map (Sum.elim id Subtype.val)
  by_cases hz : term n F u erase = 0
  · rw [show term n F (List.ofFn (spinePrefix 0 t n)) erase = 0 from hz]
    exact zero_le
  have hcond : u.length = n ∧ survive erase u := by
    by_contra h
    exact hz (by rw [term,ite_eq_right h])
  let p := (State.ancestralHistory 0 n u erase, fun j : Fin n => relativeSpinalWeight realPotential
    ((fun i => erase (u.take j ++ [i])),u.getD j 0))
  have hf : F p ≠ 0 := by simpa only [term,ite_eq_left hcond,p] using hz
  have hp := hpath p hf
  have hm := hmark p hf
  have hA : generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R := by
    refine ⟨u,hcond.1,?_,?_⟩
    · intro j
      have hj : (j : ℕ) ≤ n := by have h := j.isLt; omega
      have he : u.take j = lineagePrefix (spineRay 0 t) j := by
        have hu : u = lineagePrefix (spineRay 0 t) n :=
          spinePrefix_eq_of_isRay 0 t _ hr.1 hr.2 n
        exact (congrArg (fun w : List ℕ => w.take (j : ℕ)) hu).trans (by
          simpa only [length_lineagePrefix] using
            (List.prefix_iff_eq_take.mp (lineagePrefix_prefix (spineRay 0 t) hj)).symm)
      rw [stateAt_generations,he]
      exact hr.1 j
    · constructor
      · intro j
        have hj : j.val < n+1 := by have h := j.isLt; omega
        have h := hp ⟨j,hj⟩
        simpa only [p,State.ancestralHistory,stateAt_generations,erase] using h
      · intro j
        have hj : j.val < n := by have h := j.isLt; omega
        have h := hm ⟨j,hj⟩
        have hfamily : Step.map (ι := ℕ) (Sum.elim id Subtype.val)
            (State.offspringStates ((),u.take j) (generations B t)) = (fun i => erase (u.take j ++ [i])) := by
          funext i
          rw [Step.map_apply]
          simp only [State.offspringStates,stateAt_generations,erase]
          rfl
        have hget : u.getD j 0 = u.get j := by simp
        rw [hfamily]
        simpa only [p,hget] using h
  rw [Set.indicator_of_mem (show t ∈ {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R} from hA)]
  change term n F u erase ≤ 1
  rw [term,ite_eq_left hcond]
  exact hunit p

/-- Mallein's finite numerical second-moment bound for the actual marked
count. Both the whole spinal event probability and every suffix factor remain
visible; no second moment of the raw offspring family is assumed. -/
theorem markedCount_secondMoment_le_uniformTubeBounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R))
    (q : ℕ → ℝ≥0∞)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y increment j ≤ V (k+j)} ≤ q k) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ℕ)) => t (List.ofFn p.2)) ∈
      SpinalEvent.spinalCorridorEvent B n L V R}
    (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F t)^2
      ∂State.treeKernel Q (some 0)) ≤ ENNReal.ofReal (Real.exp (V n)) *
      ((1+∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*q (k+1))*P A) := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R}
  let erase (t : List ℕ → Option (ℝ ⊕ B.domain)) := fun w => (t w).map (Sum.elim id Subtype.val)
  let G (t : List ℕ → Option (ℝ ⊕ B.domain)) := term n F (List.ofFn (spinePrefix 0 t n)) (erase t)
  let H (k : ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) :=
    ∑' i : ℕ, if i ≠ spineRay 0 t k then ∑' v : List ℕ,
      term n F ((List.ofFn (spinePrefix 0 t k) ++ [i])++v) (erase t) else 0
  let C (u : List ℕ) (t : List ℕ → Option (ℝ ⊕ B.domain)) := ∑' v : List ℕ, term n F (u++v) (erase t)
  let D := ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*q (k+1)
  let : MeasurableSpace (List ℕ) := ⊤
  let : MeasurableSingletonClass (List ℕ) := by infer_instance
  have he : Measurable erase := Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hj : Measurable (fun p : (List ℕ → Option ℝ) × List ℕ => term n F p.2 p.1) :=
    measurable_from_prod_countable_left (fun u => (measurable_term n hF u).mono
      (State.treeFiltration.le _) le_rfl)
  have hn (k : ℕ) : Measurable (fun t : List ℕ → Option (ℝ ⊕ B.domain) =>
      List.ofFn (spinePrefix 0 t k)) :=
    (measurable_of_countable List.ofFn).comp (measurable_spinePrefix 0 k)
  have hH (k : ℕ) : Measurable (H k) := by
    apply Measurable.tsum
    intro i
    apply Measurable.ite
    · exact (measurableSet_eq_fun measurable_const
        ((measurable_pi_apply k).comp (measurable_spineRay 0))).compl
    · apply Measurable.tsum
      intro v
      exact hj.comp (he.prodMk ((measurable_of_countable
        (fun u : List ℕ => (u++[i])++v)).comp (hn k)))
    · exact measurable_const
  have hA : MeasurableSet A := (SpinalEvent.measurableSet_spinalCorridorEvent B n L V R).1.preimage
    (show Measurable (generations B) from by fun_prop [generations])
  have hdom := ae_spinal_term_le_corridor φ μ hb n L V R hunit hpath hmark
  change ∀ᵐ t ∂P, G t ≤ A.indicator (fun _ => 1) t at hdom
  have hdiag : (∫⁻ t, G t ∂P) ≤ P A := by
    calc
      _ ≤ ∫⁻ t, A.indicator (fun _ => (1 : ℝ≥0∞)) t ∂P := lintegral_mono_ae hdom
      _ = _ := by simp only [lintegral_indicator_const hA,one_mul]
  have hzero (u : List ℕ) (hu : ¬u.length ≤ n) (t) : C u t = 0 := by
    apply tsum_eq_zero_iff.mpr
    intro v
    have hd : (u++v).length ≠ n := by simp only [List.length_append]; omega
    rw [term,ite_eq_right (fun h => hd h.1)]
  have hsum : ∀ᵐ t ∂P, (∑ k ∈ Finset.range n, H k t) =
      ∑' u : List ℕ, if u.length ≤ n ∧ ((),u) ∈ normalEntranceLine B (generations B t)
        then C u t else 0 := by
    filter_upwards [ae_mrcaSum_eq_normalRootSum φ μ hb n F] with t ht
    change (∑ k ∈ Finset.range n, H k t) = ∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, C u.1.2 t at ht
    rw [ht]
    change (∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)}, (fun w : List ℕ => C w t) u.1.2) = _
    rw [← tsum_root_membership _ (fun u => C u t)]
    apply tsum_congr
    intro u
    by_cases hu : u.length ≤ n
    · by_cases hm : ((),u) ∈ RootIndexed.Line.firstEntrance
        {u : Unit × List ℕ | ∃ y, t u.2 = some (Sum.inl y)} <;>
        simp [hu,normalLine_generations,hm]
    · simp [hu,normalLine_generations,hzero u hu t]
  have hoff : (∑ k ∈ Finset.range n, ∫⁻ t, G t * H k t ∂P) ≤ D*P A := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, ∫⁻ t, A.indicator (fun _ => 1) t * H k t ∂P := by
        apply Finset.sum_le_sum
        intro k hk
        apply lintegral_mono_ae
        filter_upwards [hdom] with t ht
        exact mul_le_mul' ht le_rfl
      _ = ∫⁻ t, ∑ k ∈ Finset.range n, A.indicator (fun _ => 1) t * H k t ∂P :=
        (lintegral_finsetSum (Finset.range n) (f := fun k t => A.indicator (fun _ => 1) t * H k t)
          (fun k _ => (measurable_const.indicator hA).mul (hH k))).symm
      _ = ∫⁻ t, A.indicator (fun t => ∑' u : List ℕ, if u.length ≤ n ∧
          ((),u) ∈ normalEntranceLine B (generations B t) then C u t else 0) t ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hsum] with t ht
        rw [← Finset.mul_sum,ht]
        by_cases ha : t ∈ A <;> simp [ha]
      _ ≤ _ := normalDescendantIntegral_le_uniformTubeBounds φ μ hb n L V R hF hunit hpath q hprob
  have h := markedCount_mrca_secondMoment φ μ hb n hF hunit (V n)
    (fun p hp => (hpath p hp ⟨n,Nat.lt_succ_self _⟩).2)
  change (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F t)^2
    ∂State.treeKernel Q (some 0)) ≤ ENNReal.ofReal (Real.exp (V n)) *
      ((∫⁻ t, G t ∂P)+∑ k ∈ Finset.range n, ∫⁻ t, G t*H k t ∂P) at h
  calc
    _ ≤ ENNReal.ofReal (Real.exp (V n))* (P A+D*P A) :=
      h.trans (mul_le_mul' le_rfl (add_le_add hdiag hoff))
    _ = _ := by
      change ENNReal.ofReal (Real.exp (V n))*(P A+D*P A) =
        ENNReal.ofReal (Real.exp (V n))*((1+D)*P A)
      rw [add_mul,one_mul]

private theorem spinalCorridorMeasure_le
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℝ≥0∞)
    (hprob : (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n+1), L j ≤ ProbabilityTheory.RandomWalk.history n 0 increment j ∧
        ProbabilityTheory.RandomWalk.history n 0 increment j ≤ V j} ≤ q) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ℕ) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    (LocalBias.treeKernel Q B hB (some (Sum.inr s)))
      {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R} ≤ q := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R}
  let obs (t : List ℕ → Option (ℝ ⊕ B.domain)) := fun j => (statePath s t j).1
  let T : Set (ℕ → ℝ) := {z | ∀ j : Fin (n+1), L j ≤ z j ∧ z j ≤ V j}
  have hT : MeasurableSet T := by
    convert MeasurableSet.iInter (fun j : Fin (n+1) =>
      (measurableSet_le (measurable_const (a := L j)) (measurable_pi_apply j.val)).inter
      (measurableSet_le (measurable_pi_apply j.val) (measurable_const (a := V j)))) using 1
    ext z
    simp only [T,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
  have ho : Measurable obs := measurable_pi_iff.mpr (fun j => measurable_subtype_coe.comp
    ((measurable_pi_apply j).comp (measurable_statePath (S := ℝ) (ι := ℕ) s)))
  have hs : A ≤ᵐ[P] obs ⁻¹' T := by
    filter_upwards [ae_treeKernel_spineRay Q B hB s 0] with t hr ha
    let f := spineRay 0 t
    have hread (u : List ℕ) : State.stateAt ((),u) (generations B t) = t u := stateAt_generations B t _
    have hc := (SpinalEvent.spinalCorridorEvent_iff_on_ray B (generations B t) f
      (by simpa only [hread] using hr.2) n L V R).mp ha
    intro j
    have hj : j.val < (lineagePrefix f n).length+1 := by simpa using j.isLt
    have hp := hc.1 (⟨j,hj⟩ : Fin ((lineagePrefix f n).length+1))
    have he : (lineagePrefix f n).take j = lineagePrefix f j := by
      simpa only [length_lineagePrefix] using
        (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f (by omega : j.val ≤ n))).symm
    have hval := statePath_eq_of_isRay s t f hr.1 hr.2 j
    simpa only [obs,stateAt_generations,he,hval,Option.map_some,Sum.elim_inr,Option.getD_some] using hp
  have hm := BranchingRandomWalk.Spine.Additive.map_spinePath_law φ μ hb 0
  change P.map obs = (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ).map
    (fun ξ j => ProbabilityTheory.RandomWalk.positionProcess 0 j ξ) at hm
  calc
    _ ≤ P (obs ⁻¹' T) := measure_mono_ae hs
    _ = (P.map obs) T := (Measure.map_apply ho hT).symm
    _ = _ := congrArg (fun m => m T) hm
    _ = (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
        ∀ j : Fin (n+1), L j ≤ ProbabilityTheory.RandomWalk.history n 0 increment j ∧
          ProbabilityTheory.RandomWalk.history n 0 increment j ≤ V j} := by
      rw [Measure.map_apply (ProbabilityTheory.RandomWalk.positionProcess_path_measurable 0) hT]
      congr 1
      ext ξ
      simp only [T,Set.mem_preimage,Set.mem_ofPred_eq,
        ProbabilityTheory.RandomWalk.history_eq_fromIncrements,ProbabilityTheory.RandomWalk.positionProcess]
    _ ≤ _ := hprob

/-- The actual count has the source Cauchy–Schwarz probability lower bound
with a finite strictly positive denominator. The denominator's properties
follow from the exponential tube envelopes, not extra offspring moments. -/
theorem markedCount_probability_ratio_of_exponentialTubeBounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R))
    (b : ℕ → ℝ)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y increment j ≤ V (k+j)} ≤ ENNReal.ofReal (Real.exp (b k))) :
    let originalLaw := State.treeKernel (offspringKernel φ μ) (some 0)
    let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F
    let S := ENNReal.ofReal (Real.exp (V n)) *
      ((1+∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*
        ENNReal.ofReal (Real.exp (b (k+1)))) * ENNReal.ofReal (Real.exp (b 0)))
    0 < S ∧ S ≠ ∞ ∧ (∫⁻ t, C t^2 ∂originalLaw) ≤ S ∧
      (∫⁻ t, C t ∂originalLaw)^2 / S ≤ originalLaw {t | C t ≠ 0} := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ℕ) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalEvent.spinalCorridorEvent B n L V R}
  let D := ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*
    ENNReal.ofReal (Real.exp (b (k+1)))
  let S := ENNReal.ofReal (Real.exp (V n))*((1+D)*ENNReal.ofReal (Real.exp (b 0)))
  have hpos : 0 < S := by dsimp only [S]; positivity
  have hd : D ≠ ∞ := ENNReal.sum_ne_top.mpr (fun k _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hfinite : S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,hd⟩) ENNReal.ofReal_ne_top)
  have hwhole : P A ≤ ENNReal.ofReal (Real.exp (b 0)) := by
    apply spinalCorridorMeasure_le φ μ hb n L V R
    simpa only [Nat.sub_zero,zero_add] using hprob 0 (Nat.zero_le n) 0
  have hm := markedCount_secondMoment_le_uniformTubeBounds φ μ hb n L V R hF hunit hpath hmark
    (fun k => ENNReal.ofReal (Real.exp (b k))) hprob
  have hsecond : (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F t)^2
      ∂State.treeKernel Q (some 0)) ≤ S :=
    hm.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hwhole))
  refine ⟨hpos,hfinite,hsecond,?_⟩
  have hC : Measurable (State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F) :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
      (State.treeFiltration.le n) le_rfl
  exact measure_ne_zero_ge_lintegral_sq_div_lintegral_sq
    (State.treeKernel Q (some 0)) _ hC _ S rfl hsecond hpos hfinite

#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.markedCount_probability_ratio_of_exponentialTubeBounds

#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.markedCount_secondMoment_le_uniformTubeBounds

#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.normalDescendantIntegral_le_uniformTubeBounds

#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.descendantIntegral_le_uniformTubeProbability

#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.descendantIntegral_le_originalTubeMean

#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.markedCount_mrca_secondMoment
#print axioms BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment.ae_mrcaSum_eq_normalRootSum
end BranchingProcessTest.Mallein2018Stable.SpinalSecondMoment
