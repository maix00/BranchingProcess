/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Concatenation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass
public import BranchProc.Probability.BranchingProcess.Spine.Observation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Comap
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path
public import BranchProc.Combinatorics.UlamHarris.Line.RayBoundary

namespace BranchProc

/-!
# Ancestral mass decomposed along one distinguished ray

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `spineWeight` and `spineFamilyWeight` observe the actual selected prefix
  product and the total local weight of its offspring family.
* `spineLogIncrement` records successive log-prefix differences, and
  `sum_spineLogIncrement` gives their telescoping sum.
* `measurable_spineLogIncrement` proves measurability of actual log-prefix differences.
* `measurable_spineWeight` and `measurable_spineFamilyWeight` give their
  measurability from measurable bias data, without stochastic premises.
* `mass_truncate_rayBoundary` identifies truncated first-exit mass with
  `R_n + ∑_(k<n) R_k ∑_(i≠f_k) r_(k,i)`, for arbitrary local weight data,
  a state tree and a specified ray. This includes siblings born at depth `n`.
* `mass_truncate_normal_eq_rayBoundary` identifies first-normal and first-exit
  cut masses when nonzero address weights have present endpoints and the
  distinguished nodes are exactly the specified ray.

This is the deterministic immigration identity in Russell Lyons, *A Simple
Path to Biggins' Martingale Convergence for Branching Random Walk* (1997),
proof of (iv) ⇒ (iii), p. 5 of the corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. No law, normalization,
measurability, finite branching, nonzero-factor or finiteness assumption is used.
The boundary is the existing first entrance into the complement of the ray.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset
open scoped _root_.ENNReal
variable {S α : Type*}

/-- Actual prefix density at the observed distinguished generation address. -/
noncomputable def spineWeight (B : LocalBias S α) (defaultChild : α) (n : ℕ)
    (t : List α → Option (S ⊕ B.domain)) : ℝ≥0∞ :=
  addressWeight (B.comap (Sum.elim id Subtype.val)) n (spinePrefix defaultChild t n)
    (State.treeHistory n t)

/-- Increment of the logarithm of the observed prefix density. On the actual
positive spinal products this is the logarithm of the one-step local factor. -/
noncomputable def spineLogIncrement (B : LocalBias S α) (defaultChild : α) (n : ℕ)
    (t : List α → Option (S ⊕ B.domain)) : ℝ :=
  Real.log (spineWeight B defaultChild (n+1) t).toReal -
    Real.log (spineWeight B defaultChild n t).toReal

/-- The logarithmic increments telescope on the existing prefix products,
including the deterministic normalization `R_0=1`. -/
theorem sum_spineLogIncrement (B : LocalBias S α) (defaultChild : α) (n : ℕ)
    (t : List α → Option (S ⊕ B.domain)) :
    ∑ k ∈ range n, spineLogIncrement B defaultChild k t =
      Real.log (spineWeight B defaultChild n t).toReal := by
  induction n with
  | zero => simp [spineWeight,addressWeight]
  | succ n ih =>
    rw [sum_range_succ,ih,spineLogIncrement]
    ring

/-- Total original local weight of the actual distinguished parent's offspring. -/
noncomputable def spineFamilyWeight (B : LocalBias S α) (defaultChild : α) (n : ℕ)
    (t : List α → Option (S ⊕ B.domain)) : ℝ≥0∞ :=
  ∑' i, stepWeight (B.comap (Sum.elim id Subtype.val))
    (t (List.ofFn (spinePrefix defaultChild t n)))
    (fun j => t (List.ofFn (spinePrefix defaultChild t n) ++ [j])) i

/-- Prefix mass is an observation of the existing tagged tree. -/
theorem measurable_spineWeight [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α]
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (defaultChild : α) (n : ℕ) : Measurable (spineWeight B defaultChild n) := by
  have hf : Measurable (Sum.elim id (Subtype.val : B.domain → S)) :=
    measurable_id.sumElim measurable_subtype_coe
  have hm : Measurable (fun p : (Fin n → α) × (List α → Option (S ⊕ B.domain)) =>
      addressWeight (B.comap (Sum.elim id Subtype.val)) n p.1 (State.treeHistory n p.2)) :=
    measurable_from_prod_countable_right (fun z =>
      (measurable_addressWeight _ (measurableSet_domain_comap B hf hD)
        (measurable_density_comap B hf hr) n z).comp (State.measurable_treeHistory n))
  exact hm.comp ((measurable_spinePrefix defaultChild n).prodMk measurable_id)

/-- Log-prefix differences are measurable without positivity or moment hypotheses. -/
@[fun_prop] theorem measurable_spineLogIncrement [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α]
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (d : α) (n : ℕ) : Measurable (spineLogIncrement B d n) := by
  unfold spineLogIncrement
  exact ((measurable_spineWeight B hD hr d (n+1)).ennreal_toReal.log).sub
    ((measurable_spineWeight B hD hr d n).ennreal_toReal.log)

/-- The full family weight is observed jointly with the chosen child, without
imposing integrability of that weight under the biased law. -/
theorem measurable_spineFamilyWeight [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α]
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (defaultChild : α) (n : ℕ) : Measurable (spineFamilyWeight B defaultChild n) := by
  have hf : Measurable (Sum.elim id (Subtype.val : B.domain → S)) :=
    measurable_id.sumElim measurable_subtype_coe
  have hm : Measurable (fun p : (Fin n → α) × (List α → Option (S ⊕ B.domain)) =>
      ∑' i, stepWeight (B.comap (Sum.elim id Subtype.val))
        (p.2 (List.ofFn p.1)) (fun j => p.2 (List.ofFn p.1 ++ [j])) i) := by
    apply measurable_from_prod_countable_right
    intro z
    apply Measurable.tsum
    intro i
    exact (measurable_stepWeight _ (measurableSet_domain_comap B hf hD)
      (measurable_density_comap B hf hr) i).comp
      (show Measurable (fun t : List α → Option (S ⊕ B.domain) =>
        (t (List.ofFn z), fun j => t (List.ofFn z ++ [j]))) from by fun_prop)
  exact hm.comp ((measurable_spinePrefix defaultChild n).prodMk measurable_id)

/-- Truncation freezes each unchosen child at birth and retains the ray node
at the final generation. All factors may be zero or infinite. -/
theorem mass_truncate_rayBoundary (B : LocalBias S α) (t : List α → Option S)
    (f : ℕ → α) (n : ℕ) :
    StoppingLine.mass B (fun _ => RootIndexed.Line.truncate
      (RootIndexed.Line.rayBoundary (fun _ : Unit => f)) n) t =
      addressWeight B n (fun j : Fin n => f j) (State.treeHistory n t) +
        ∑ k ∈ range n, addressWeight B k (fun j : Fin k => f j) (State.treeHistory k t) *
          ∑' i, if i ≠ f k then stepWeight B (t (lineagePrefix f k))
            (fun j => t (lineagePrefix f k ++ [j])) i else 0 := by
  let L := fun _ : List α → Option S => RootIndexed.Line.rayBoundary (fun _ : Unit => f)
  let g := fun k => StoppingLine.generationMass B L k t
  have hgen (k : ℕ) : g (k+1) =
      addressWeight B k (fun j : Fin k => f j) (State.treeHistory k t) *
        ∑' i, if i ≠ f k then stepWeight B (t (lineagePrefix f k))
          (fun j => t (lineagePrefix f k ++ [j])) i else 0 := by
    change (∑' z, if ((),List.ofFn z) ∈ RootIndexed.Line.rayBoundary (fun _ : Unit => f)
      then addressWeight B (k+1) z (State.treeHistory (k+1) t) else 0) = _
    rw [RootIndexed.Line.tsum_generation_rayBoundary]
    simp_rw [addressWeight_tree_snoc, ← lineagePrefix_eq_ofFn]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    split_ifs <;> simp
  have hzero : g 0 = 0 := by
    simp only [g,StoppingLine.generationMass,L]
    apply tsum_eq_zero_iff.mpr
    intro z
    have hn : ((),List.ofFn z) ∉ RootIndexed.Line.rayBoundary (fun _ : Unit => f) := by
      rw [RootIndexed.Line.mem_rayBoundary_iff]
      rintro ⟨k,i,_,he⟩
      have hl := congrArg List.length he
      simp at hl
    exact ite_eq_right hn
  have havoid : StoppingLine.generationMass B
      (fun t => (RootIndexed.Line.descendantClosure (L t))ᶜ) n t =
      addressWeight B n (fun j : Fin n => f j) (State.treeHistory n t) := by
    unfold StoppingLine.generationMass
    simp only [L,RootIndexed.Line.descendantClosure_rayBoundary,Set.mem_compl_iff,
      Set.mem_ofPred_eq,not_not]
    have he (z : Fin n → α) : List.ofFn z ∈ Set.range (lineagePrefix f) ↔
        z = (fun j : Fin n => f j) := by
      constructor
      · rintro ⟨k,hk⟩
        have hkn : k = n := by
          have hlen := congrArg List.length hk
          simpa only [length_lineagePrefix,List.length_ofFn] using hlen
        subst k
        rw [lineagePrefix_eq_ofFn] at hk
        exact List.ofFn_injective hk.symm
      · intro hz
        exact ⟨n, by rw [hz,lineagePrefix_eq_ofFn]⟩
    simp_rw [he]
    simp
  have hline := RootIndexed.Line.isLine_rayBoundary (fun _ : Unit => f)
  change StoppingLine.mass B (fun _ => RootIndexed.Line.truncate (L t) n) t = _
  rw [StoppingLine.mass_truncate B L t hline n,
    StoppingLine.unexitedMass_eq_generationMass_add_avoiding B L t hline n, havoid]
  change (∑ k ∈ range n, g k) + (g n + _) = _
  rw [← add_assoc, ← sum_range_succ, sum_range_succ',hzero,add_zero,add_comm]
  congr 1
  exact sum_congr rfl fun k _ => hgen k


/-- Positive ancestral mass sees the same cut whether one uses first normal
birth or first exit from the unique distinguished ray. Endpoint support is
explicit deterministic data; the probability-law theorem derives it by local
absolute continuity rather than assuming global UI. -/
theorem mass_truncate_normal_eq_rayBoundary {T : Type*}
    (B : LocalBias (S ⊕ T) α) (t : List α → Option (S ⊕ T)) (f : ℕ → α)
    (hcarrier : distinguishedNodes t = Set.range (lineagePrefix f))
    (hsupport : ∀ u, addressWeight B u.length u.get (State.treeHistory u.length t) ≠ 0 →
      ∃ v, t u = some v) (n : ℕ) :
    StoppingLine.mass B (fun t => RootIndexed.Line.truncate
      (RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}) n) t =
    StoppingLine.mass B (fun _ => RootIndexed.Line.truncate
      (RootIndexed.Line.rayBoundary (fun _ : Unit => f)) n) t := by
  let R := fun u : List α => addressWeight B u.length u.get (State.treeHistory u.length t)
  let L := RootIndexed.Line.firstEntrance
    {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  let K := RootIndexed.Line.rayBoundary (fun _ : Unit => f)
  have hrole (u : List α) (hu : R u ≠ 0) :
      (∃ s, t u = some (Sum.inl s)) ↔ u ∉ Set.range (lineagePrefix f) := by
    obtain ⟨v,hv⟩ := hsupport u hu
    cases v with
    | inl s =>
      apply iff_of_true ⟨s,hv⟩
      rw [← hcarrier]
      simp [distinguishedNodes,hv]
    | inr a =>
      apply iff_of_false
      · simp [hv]
      · rw [← hcarrier]
        simp [distinguishedNodes,hv]
  have hpref (u : List α) (hu : R u ≠ 0) (k : ℕ) : R (u.take k) ≠ 0 :=
    addressWeight_tree_prefix_ne_zero B t (List.take_prefix k u) hu
  have hmem (u : List α) (hu : R u ≠ 0) : ((),u) ∈ L ↔ ((),u) ∈ K := by
    dsimp only [L,K]
    rw [RootIndexed.Line.rayBoundary,RootIndexed.Line.mem_firstEntrance_iff,
      RootIndexed.Line.mem_firstEntrance_iff]
    constructor
    · rintro ⟨h,hbefore⟩
      refine ⟨(hrole u hu).mp h,fun k hk hbad => ?_⟩
      exact hbefore k hk ((hrole (u.take k) (hpref u hu k)).mpr hbad)
    · rintro ⟨h,hbefore⟩
      refine ⟨(hrole u hu).mpr h,fun k hk hbad => ?_⟩
      exact hbefore k hk ((hrole (u.take k) (hpref u hu k)).mp hbad)
  have hcut (u : List α) (hu : R u ≠ 0) :
      ((),u) ∈ RootIndexed.Line.truncate L n ↔
        ((),u) ∈ RootIndexed.Line.truncate K n := by
    rw [RootIndexed.Line.truncate,RootIndexed.Line.truncate,
      RootIndexed.Line.mem_firstEntrance_iff,RootIndexed.Line.mem_firstEntrance_iff]
    constructor
    · rintro ⟨h,hbefore⟩
      refine ⟨h.imp ((hmem u hu).mp) id,fun k hk hbad => ?_⟩
      apply hbefore k hk
      exact hbad.imp ((hmem (u.take k) (hpref u hu k)).mpr) id
    · rintro ⟨h,hbefore⟩
      refine ⟨h.imp ((hmem u hu).mpr) id,fun k hk hbad => ?_⟩
      apply hbefore k hk
      exact hbad.imp ((hmem (u.take k) (hpref u hu k)).mp) id
  unfold StoppingLine.mass
  apply tsum_congr
  intro u
  by_cases hu : R u = 0
  · change (if _ then R u else 0) = (if _ then R u else 0)
    simp only [hu,ite_self]
  · change (if ((),u) ∈ RootIndexed.Line.truncate L n then R u else 0) =
      (if ((),u) ∈ RootIndexed.Line.truncate K n then R u else 0)
    rw [hcut u hu]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
