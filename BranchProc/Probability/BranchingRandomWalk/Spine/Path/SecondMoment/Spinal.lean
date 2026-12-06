/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.SecondMoment
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.Weight
public import BranchProc.Probability.BranchingProcess.State.FieldLaw
public import BranchProc.Probability.MeasureTheory.Moments.PaleyZygmund

namespace BranchProc
/-!
# Actual additive BRW second moments by spinal MRCA generation

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measure_spinePayoffTree_ne_zero_ge`
  combines a field-law first-moment lower bound and a tree-kernel second-moment
  upper bound into a Paley--Zygmund survival lower bound.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_endpoint_density_budget`
  turns the endpoint bound into the a.e. inverse-density budget;
  `ae_endpoint_density_budget_ae` takes the endpoint bound only almost surely
  under the offspring field law.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_spinePayoff_sq_eq_offspringFieldLaw`
  transfers the squared spine payoff sum between the tree kernel and the
  offspring field law.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_generationPayoff_sq_le_spinal_mrca`
  gives the actual finite MRCA bound for any generation-n payoff 0≤g≤1 whose
  counted endpoints are present and at most U. Writing C=Σ_u g(u,T),
  A=g(w_n,T) and Λ(v)=Σ_z g(vz,T), it proves
  E[C²]≤exp(U)(E_hat[A]+Σ_(k<n)E_hat[A Σ_(i≠w_(k+1))Λ(w_k i)]).

The original law is the existing additive state-tree law started at zero.
Raw offspring marks are arbitrary, and only their probability law and
E Σ exp(−φ(e_i))=1 are assumed. The inverse density budget is derived from
endpoint positions, using the existing fixed-address ratio telescope and
raw-field/state-tree law transport. It is not an additional premise.
No finite offspring, cross moment, variance, or tail hypothesis is used here.

This is the actual second-moment MRCA step of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11, in the reflected exp(−position) convention.
The ordinary-subtree conditional estimates of Λ and the marked entrance
lower bound remain subsequent steps; the displayed integrals are actual
counts, not supplied bounds or independent replacement families.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine (spinePrefix spineRay)
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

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

/-- The endpoint density budget on an arbitrary state tree rather than on the
raw-field image.

If the root of `t` is `0`, the ancestors of `u` are present, and `u` ends at
height `y ≤ U`, then the inverse density `addressWeight` of `u` is at least
`exp(-U)`. This is the measure-free arithmetic core of
`endpoint_density_budget`, stated for a tree that is not required to come from a
raw offspring field, so that it can also be applied under the tagged,
distinguished tree law. -/
theorem endpoint_density_budget_tree {ι : Type*}
    (t : List ι → Option ℝ) (u : List ι) (y U : ℝ)
    (hroot : t ([] : List ι) = some 0)
    (hpresent : ∀ k : Fin u.length, ∃ v, t (u.take k.1) = some v)
    (hy : t u = some y) (hU : y ≤ U) :
    1 ≤ ENNReal.ofReal (Real.exp U) *
      BranchingProcess.Spine.LocalBias.addressWeight
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight) u.length u.get
        (State.treeHistory u.length t) := by
  have hrootw : (State.treeHistory u.length t ⟨0, by simp⟩
      ((), fun j : Fin 0 => j.elim0)).elim 0 weight = 1 := by
    rw [State.treeHistory]
    have h0 : (List.ofFn (fun j : Fin 0 => j.elim0) : List ι) = [] := by simp
    rw [h0, hroot]
    simp [weight]
  have hrootw' : (State.treeHistory u.length t ⟨0, by simp⟩
      ((), fun j : Fin 0 => j.elim0)).elim 0 weight ≠ 0 ∧
      (State.treeHistory u.length t ⟨0, by simp⟩
        ((), fun j : Fin 0 => j.elim0)).elim 0 weight ≠ ∞ := by
    rw [hrootw]
    norm_num
  have hall : ∀ k : Fin u.length,
      (State.treeHistory u.length t ⟨k.1, by simp⟩
        ((), Fin.take k.1 (Nat.le_of_lt k.isLt) u.get)).elim 0 weight ≠ 0 ∧
      (State.treeHistory u.length t ⟨k.1, by simp⟩
        ((), Fin.take k.1 (Nat.le_of_lt k.isLt) u.get)).elim 0 weight ≠ ∞ := by
    intro k
    rw [State.treeHistory, Fin.ofFn_take_get]
    obtain ⟨v, hv⟩ := hpresent k
    rw [hv]
    exact ⟨by simp [weight_ne_zero], by simp [weight_ne_top]⟩
  have ht := BranchingProcess.Spine.addressWeight_eq_endpointRatio weight u.length u.get
    (State.treeHistory u.length t) hrootw'
  rw [ite_eq_left hall] at ht
  change 1 ≤ ENNReal.ofReal (Real.exp U) *
    BranchingProcess.Spine.addressWeight weight u.length u.get (State.treeHistory u.length t)
  rw [ht]
  have hden : (State.treeHistory u.length t ⟨0, by simp⟩
      ((), fun j : Fin 0 => j.elim0)).elim 0 weight = 1 := hrootw
  have hnum : (State.treeHistory u.length t ⟨u.length, by simp⟩ ((), u.get)).elim 0 weight =
      ENNReal.ofReal (Real.exp (-y)) := by
    rw [show State.treeHistory u.length t ⟨u.length, by simp⟩ ((), u.get) = some y from by
      rw [State.treeHistory, List.ofFn_get]; exact hy]
    simp [weight]
  rw [hnum, hden, div_one]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  calc
    1 = ENNReal.ofReal (Real.exp 0) := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

theorem ae_endpoint_density_budget {ι E : Type*} [Countable ι] [MeasurableSpace ι]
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
theorem lintegral_generationPayoff_sq_le_spinal_mrca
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
  exact BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_sq_le_spinal_mrca
    (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight weight)
    (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ) measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y))
    ⟨0, weight_ne_zero 0, weight_ne_top 0⟩ defaultChild n g hg hdepth hunit
    (ENNReal.ofReal (Real.exp U))
    (ae_endpoint_density_budget φ μ U g
      (fun u => (hg u).mono (State.treeFiltration.le _) le_rfl) hend)

/-- The square of the spine payoff sum, integrated against the tree kernel,
equals its integral against the offspring field law: the tree kernel is the
image of the field law under `stateTree`. Generic in the payoff `g`; the
spinal second-moment theorem can therefore be transferred to the field
language used by the entrance and continuation bounds. -/
theorem lintegral_spinePayoff_sq_eq_offspringFieldLaw
    {ι X : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (n : ℕ) (d : ℝ)
    (g : List ι → (List ι → Option ℝ) → ℝ≥0∞)
    (hg : Measurable (fun t => ∑' u, g u t)) :
    (∫⁻ t, (∑' u, g u t) ^ 2 ∂State.treeKernel (offspringKernel φ μ) (some d)) =
      ∫⁻ ω, (∑' u, g u
          (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω)) ^ 2
        ∂offspringFieldLaw μ := by
  have hupd : Measurable (Function.uncurry (fun y (e : X) => y + φ e)) :=
    measurable_fst.add (φ.measurable_toFun.comp measurable_snd)
  have hst : Measurable (Combinatorics.Branching.stateTree (α := ι)
      (fun y (e : X) => y + φ e) d) := by
    have h := Combinatorics.Branching.stateTree_measurable (α := ι)
      (fun y (e : X) => y + φ e) hupd
    have hp : Measurable
        (fun a : Combinatorics.Branching.StepField ι X => (d, a)) :=
      measurable_const.prodMk measurable_id
    exact h.comp hp
  change (∫⁻ t, (∑' u, g u t) ^ 2
      ∂State.treeKernel (BranchingProcess.offspringStateKernel
        (fun y (e : X) => y + φ e) hupd (ProbabilityTheory.Kernel.const ℝ μ)) (some d)) = _
  rw [← BranchProc.ProbabilityTheory.BranchingProcess.State.map_stateTree_offspringFieldLaw
    μ (fun y (e : X) => y + φ e) hupd d]
  rw [lintegral_map (hg.pow_const 2) hst]

/-- Paley--Zygmund survival bound for a spine payoff expressed on the offspring
field: a first-moment lower bound under the field law and an upper bound on
the squared payoff sum under the tree kernel give
`a^2 / second <= P(field payoff != 0)`. The tree-kernel second moment is
transferred to the field law by `lintegral_spinePayoff_sq_eq_offspringFieldLaw`. -/
theorem measure_spinePayoffTree_ne_zero_ge
    {ι X : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (n : ℕ) (d : ℝ)
    (g : List ι → (List ι → Option ℝ) → ℝ≥0∞)
    (hg : Measurable (fun t => ∑' u, g u t))
    (a second : ℝ≥0∞)
    (hsecond : (∫⁻ t, (∑' u, g u t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some d)) ≤ second)
    (hfirst : a ≤ ∫⁻ ω, (∑' u, g u
        (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω))
        ∂offspringFieldLaw μ)
    (hb_top : second ≠ ∞) :
    a ^ 2 / second ≤
      (offspringFieldLaw μ)
        {ω | (∑' u, g u
          (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω)) ≠ 0} := by
  have hupd : Measurable (Function.uncurry (fun y (e : X) => y + φ e)) :=
    measurable_fst.add (φ.measurable_toFun.comp measurable_snd)
  have hst : Measurable (Combinatorics.Branching.stateTree (α := ι)
      (fun y (e : X) => y + φ e) d) := by
    have h := Combinatorics.Branching.stateTree_measurable (α := ι)
      (fun y (e : X) => y + φ e) hupd
    have hp : Measurable
        (fun a : Combinatorics.Branching.StepField ι X => (d, a)) :=
      measurable_const.prodMk measurable_id
    exact h.comp hp
  have hmeas : Measurable (fun ω => ∑' u, g u
      (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω)) :=
    hg.comp hst
  have hsecond' : (∫⁻ ω, (∑' u, g u
      (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω)) ^ 2
      ∂offspringFieldLaw μ) ≤ second := by
    rw [← lintegral_spinePayoff_sq_eq_offspringFieldLaw φ μ n d g hg]
    exact hsecond
  exact sq_div_le_measure_ne_zero_of_first_moment_ge (offspringFieldLaw μ)
    (fun ω => ∑' u, g u
      (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω))
    hmeas a second hfirst hsecond' hb_top

/-- Almost-sure version of the endpoint density budget: the spine endpoint need
only be bounded almost surely under the offspring field law, which suffices
because the MRCA budget is itself an almost-sure statement. -/
theorem ae_endpoint_density_budget_ae {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (U : ℝ) (g : List ι → (List ι → Option ℝ) → ℝ≥0∞)
    (hg : ∀ u, Measurable (g u))
    (hend : ∀ᵐ field ∂offspringFieldLaw μ, ∀ u,
      g u (stateTree (fun (x : ℝ) e => x + φ e) 0 field) ≠ 0 →
      ∃ y, stateTree (fun (x : ℝ) e => x + φ e) 0 field u = some y ∧ y ≤ U) :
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
  exact hend.mono (fun field hfield u hu => by
    obtain ⟨y,hy,hU⟩ := hfield u hu
    exact endpoint_density_budget φ field u y U hy hU)

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive
end
