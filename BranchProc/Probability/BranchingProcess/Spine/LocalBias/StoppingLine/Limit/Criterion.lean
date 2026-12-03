/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.Criterion
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Survival
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.UniformIntegrability
public import BranchProc.Combinatorics.UlamHarris.Line.Coverage

namespace BranchProc

/-!
# Homogeneous moment criterion along covering optional lines

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.exists_line_martingale_limit_iff_homogeneous_moments`:
  the full equivalence for increasing generation-observable covering optional
  lines with weighted node escape and supercritical mean positive-weight child
  count. Weighted-ray survival and selected-log nondegeneracy are derived.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.homogeneous_moments_of_line_martingale_convergence`:
  a native line-mass martingale converging in `L¹` to the ordinary generation
  limit implies the homogeneous family-log and strict-drift conditions, if
  one line covers all realized rays and positive-weight infinite rays occur
  with positive original probability. No UI or expected-mass preservation is
  supplied; nonzero line mass is derived from the ray and coverage hypotheses.

These are the moment-criterion and converse steps in A. E. Kyprianou, *Martingale convergence and the
stopped branching random walk* (2000), Theorem 9, p. 415,
DOI 10.1007/s004409900036. The combined criterion now derives weighted-ray
survival and log nondegeneracy from supercritical positive-weight child count.
It needs neither finite families nor a separate survival input. Physical count
is sufficient when all present children have positive weights; zero weights
require counting only positive-weight children.
Neither generation observability nor fixed-generation escape is needed for the
necessary entry; both remain explicit for the combined iff. The latter assumes
only the finite selected negative log moment besides its structural count and
normalization conditions.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter _root_.Finset _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x
set_option backward.isDefEq.respectTransparency false

/-- Covering a surviving positive-weight ray proves nonzero line mass, rather
than presupposing its expected value. Native martingale closure then transfers
this nontriviality to the ordinary limit and the existing homogeneous iff. -/
theorem homogeneous_moments_of_line_martingale_convergence
    (μ : Measure (Step α S)) [IsProbabilityMeasure μ]
    (r : Step α S → α → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hsupport : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hneg : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hne : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0)
    (s : S)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance))
      (fun x => L j (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (j₀ : ℕ)
    (hcover : ∀ᵐ x ∂State.pathKernel (Kernel.const S μ) (some s),
      MeetsEveryRay {a | readTree x a ≠ none} {a | ((), a) ∈ L j₀ (readTree x)})
    (hweightedSurvival : ¬ ∀ᵐ x ∂State.pathKernel (Kernel.const S μ) (some s),
      ∀ f : ℕ → α, ∃ n, addressWeight (ofFamilyDensity r)
        (lineagePrefix f n).length (lineagePrefix f n).get
        (State.treeHistory (lineagePrefix f n).length (readTree x)) = 0)
    (hMart : Martingale (fun j x => (mass (ofFamilyDensity r) (L j) (readTree x)).toReal)
      (Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x)))
      (State.pathKernel (Kernel.const S μ) (some s)))
    {u : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℝ}
    (hu : ∀ᵐ x ∂State.pathKernel (Kernel.const S μ) (some s), Tendsto
      (fun n => (totalWeight (ofFamilyDensity r) n (frestrictLe n x)).toReal) atTop (𝓝 (u x)))
    (hconv : Tendsto (fun j => eLpNorm (fun x =>
      (mass (ofFamilyDensity r) (L j) (readTree x)).toReal - u x) 1
      (State.pathKernel (Kernel.const S μ) (some s))) atTop (𝓝 0)) :
    (∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ ∧
      (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0 := by
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hsupport
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  let P := State.pathKernel Q (some s)
  have hmM := (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density
    (hL j₀)).mono (hL j₀).measurableSpace_le le_rfl
  have hfin : ∀ᵐ x ∂P, mass B (L j₀) (readTree x) ≠ ∞ := by
    have hi : (∫⁻ x, mass B (L j₀) (readTree x) ∂P) ≤ 1 := by
      have h := lintegral_optionalMass_le_one Q B hB v (hL j₀)
      have ht := (hL j₀).toIsRandomLine.comp
        (show Measurable (fun t : List α → Option S => fun n (p : Unit × (Fin n → α)) =>
          t (List.ofFn p.2)) from by fun_prop)
      change Tree.IsRandomLine (fun t : List α → Option S => L j₀ (fun a => t (List.ofFn a.get))) at ht
      simp only [List.ofFn_get] at ht
      have hmt := measurable_mass B hB.measurableSet_domain hB.measurable_density
        (fun a => ht.measurableSet_mem ((), a))
      rw [State.treeKernel, Kernel.map_apply _ (by fun_prop), lintegral_map hmt (by fun_prop)] at h
      exact h
    exact (ae_lt_top hmM (ne_top_of_le_ne_top ENNReal.one_ne_top hi)).mono fun _ h => h.ne
  have hrT : Measurable readTree := by simp only [State.stateAt]; fun_prop
  have hmap : State.treeKernel Q (some s) = P.map readTree := by
    rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)]; rfl
  have hsupp : ∀ᵐ x ∂P, ∀ a : List α,
      addressWeight B a.length a.get (State.treeHistory a.length (readTree x)) ≠ 0 →
      readTree x a ≠ none := by
    have ht := ae_all_iff.mpr (fun a : List α => ae_addressWeight_supported Q B hB v a.length a.get)
    rw [hmap] at ht
    filter_upwards [ae_of_ae_map hrT.aemeasurable ht] with x hx a ha
    obtain ⟨z, hz, _⟩ := hx a ha
    simp only [List.ofFn_get] at hz
    simp only [hz, ne_eq, reduceCtorEq, not_false_eq_true]
  have hnLine : ¬ (fun x => (mass B (L j₀) (readTree x)).toReal) =ᵐ[P] 0 := by
    intro hz
    apply hweightedSurvival
    filter_upwards [hz, hfin, hsupp, hcover] with x hx hf hs hc f
    by_contra hn
    push Not at hn
    have hp : IsRay {a | readTree x a ≠ none} f := fun n => hs _ (hn n)
    have hmz := mass_ne_zero_of_meets_weightedRay B (L j₀) (readTree x) f hn (hc f hp)
    have hzEN := (ENNReal.toReal_eq_zero_iff _).mp hx
    exact hmz (hzEN.resolve_right hf)
  have hnu : ¬ u =ᵐ[P] 0 := by
    intro hz
    have hc0 : Tendsto (fun j => eLpNorm
        ((fun x => (mass B (L j) (readTree x)).toReal) - (fun _ : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) => (0 : ℝ))) 1 P) atTop (𝓝 0) :=
      hconv.congr fun j => eLpNorm_congr_ae (hz.mono fun x h => by
        simpa only [Pi.zero_apply, Pi.sub_apply, B] using congrArg
          (fun y : ℝ => (mass B (L j) (readTree x)).toReal - y) h)
    have he := hMart.eq_condExp_of_tendsto_eLpNorm (integrable_zero _ _ _) hc0 j₀
    exact hnLine (by simpa only [condExp_zero] using he)
  apply (not_ae_limsup_totalWeight_eq_zero_iff_homogeneous_moments
    μ r hr hmass hsupport hneg hne s).mp
  intro hz
  apply hnu
  rw [hmap] at hz
  filter_upwards [ae_of_ae_map hrT.aemeasurable hz, hu] with x hx hux
  have hh n : State.treeHistory n (readTree x) = frestrictLe n x := by
    funext k p; exact State.stateAt_ofFn x k.1 p
  simp only [hh] at hx
  have ht : Tendsto (fun n => totalWeight B n (frestrictLe n x)) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hx.le
  have hR := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  change u x = 0
  simpa only [ENNReal.toReal_zero] using tendsto_nhds_unique hux hR

/-- Kyprianou (2000), Theorem 9, with explicit state-observation hypotheses and
supercritical positive-weight offspring. Survival is derived, not assumed. The limit is the ordinary generation limit, not an
independently supplied terminal variable. Neither UI nor line mean one is input. -/
theorem exists_line_martingale_limit_iff_homogeneous_moments
    (μ : Measure (Step α S)) [IsProbabilityMeasure μ]
    (r : Step α S → α → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hsupport : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hneg : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hcount : 1 < ∫⁻ ξ, ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1 ∂μ)
    (s : S)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance))
      (fun x => L j (readTree x)))
    (hs : ∀ j (a : Unit × List α),
      MeasurableSet[State.treeFiltration a.2.length] {t | a ∈ L j t})
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hcover : ∀ j, ∀ᵐ t ∂State.treeKernel (Kernel.const S μ) (some s),
      MeetsEveryRay {a | t a ≠ none} {a | ((), a) ∈ L j t})
    (hesc : ∀ a : List α, ∀ᵐ x ∂State.pathKernel (Kernel.const S μ) (some s),
      Tendsto (fun j => if ((), a) ∈ L j (readTree x) then
        (addressWeight (ofFamilyDensity r) a.length a.get (frestrictLe a.length x)).toReal else 0)
        atTop (𝓝 0)) :
    (∃ u : (List α → Option S) → ℝ,
      (∀ᵐ t ∂State.treeKernel (Kernel.const S μ) (some s), Tendsto
        (fun n => (totalWeight (ofFamilyDensity r) n (State.treeHistory n t)).toReal)
        atTop (𝓝 (u t))) ∧
      Martingale (fun j x => (mass (ofFamilyDensity r) (L j) (readTree x)).toReal)
        (Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x)))
        (State.pathKernel (Kernel.const S μ) (some s)) ∧
      Tendsto (fun j => eLpNorm (fun x => (mass (ofFamilyDensity r) (L j) (readTree x)).toReal -
        u (readTree x)) 1 (State.pathKernel (Kernel.const S μ) (some s))) atTop (𝓝 0)) ↔
    (∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ ∧
      (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0 := by
  have hne := logMoment_ne_zero_of_supercritical_positiveWeightCount μ r hr hmass hcount
  have hweightedSurvival := not_ae_no_weightedRay_of_supercritical_positiveWeightCount
    μ r hr hsupport hcount s
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hsupport
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  let P := State.pathKernel Q (some s)
  have hrT : Measurable readTree := by simp only [State.stateAt]; fun_prop
  have hmap : State.treeKernel Q (some s) = P.map readTree := by
    rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)]; rfl
  constructor
  · rintro ⟨u, hu, hm, hc⟩
    have hcv := hcover 0
    rw [hmap] at hcv hu
    have huP := ae_of_ae_map hrT.aemeasurable hu
    have hh x n : State.treeHistory n (readTree x) = frestrictLe n x := by
      funext k p; exact State.stateAt_ofFn x k.1 p
    simp only [hh] at huP
    exact homogeneous_moments_of_line_martingale_convergence μ r hr hmass hsupport hneg hne s
      hL hmono 0 (ae_of_ae_map hrT.aemeasurable hcv) hweightedSurvival hm huP hc
  · rintro ⟨hf, hd⟩
    have hui := uniformIntegrable_totalWeight_of_homogeneous_moments μ r hr hmass hsupport hneg hd hf s
    have hu := (martingale_totalWeight Q B hB v).submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
    refine ⟨_, hu, ?_, ?_⟩
    · apply martingale_optionalMass Q B hB v hL hmono
      intro j
      have hm := lintegral_mass_eq_one_of_uniformIntegrable_of_meetsEveryRay Q B hB v (hL j) hui (hcover j)
      have hmt := measurable_mass B hB.measurableSet_domain hB.measurable_density
        (fun a => ((State.treeFiltration (S := S) (ι := α)).le a.length) _ (hs j ((), a)))
      rw [hmap, lintegral_map hmt hrT] at hm
      exact hm
    · exact (ae_tendsto_and_tendsto_eLpNorm_one_mass_of_uniformIntegrable
        Q B hB v hL hs hmono hcover hesc hui hu).2

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
