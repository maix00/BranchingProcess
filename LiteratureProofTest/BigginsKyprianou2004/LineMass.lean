/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.AdaptedPayoff
public import BranchProc.Probability.Process.Tree.Line.Basic
public import BranchProc.Combinatorics.UlamHarris.Line.Truncation
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.FactorsThrough

open BranchProc

/-!
# Preserved harmonic line-mass argument

## Public declarations

In `LiteratureProofTest.BigginsKyprianou2004`:

* `mass` sums harmonic ancestral weights on the historical line.
* `generationMass` and `unexitedMass` are its stopped and unexited parts.
* `truncatedMass` is their real-valued frozen sum.
* `spineHit` is the historical distinguished-ray entrance event.
* `lintegral_mass_eq` recovers `E[W_L] = P_spine(hit L)`.
* `martingale_truncatedMass` recovers the frozen line-mass martingale.
* `ae_truncatedMass_eq` identifies frozen mass with the truncated line.
* `integral_truncatedMass` gives expectation one.
* `ae_tendsto_truncatedMass` gives native martingale convergence.

The local `mass`, `generationMass`, `unexitedMass` and `truncatedMass`
constructions and their elementary lemmas retain the previous harmonic objects.
They are historical test data, not an alternative production API.
Recovered from root revision 44520e4e and standalone revision 2f27a9239.
The generation-density summation, single ray/line intersection, and frozen
mass recursion are retained rather than delegated to their general replacements.
The previous harmonic finite-generation payoff summation is retained privately.
This is the repository's implementation of J. D. Biggins and A. E. Kyprianou,
*Measure change in multitype branching* (2004), Lemmas 14.1 and 14.3,
pp. 577–579, DOI 10.1239/aap/1086957585. Its density-based mass recursion
has the source's conservation semantics; literal line-by-line correspondence
with the source's conditional-reproduction calculation is not claimed.
-/

@[expose] public section
namespace LiteratureProofTest.BigginsKyprianou2004
open _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.ProbabilityTheory.BranchingProcess _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal


open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Finset
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S]

/-- Normalized ancestral mass on a line of the existing original state tree. -/
noncomputable def mass (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S) : ℝ≥0∞ :=
  ∑' u : List ι, if ((), u) ∈ L t then
    addressWeight h u.length u.get (State.treeHistory u.length t) else 0

/-- The part of the line mass lying in a single generation. -/
noncomputable def generationMass (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (n : ℕ) (t : List ι → Option S) : ℝ≥0∞ :=
  ∑' z : Fin n → ι, if ((), List.ofFn z) ∈ L t then
    addressWeight h n z (State.treeHistory n t) else 0

/-- Generation mass before any strict ancestor has reached the line. -/
noncomputable def unexitedMass (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (n : ℕ) (t : List ι → Option S) : ℝ≥0∞ := by
  classical
  exact ∑' z : Fin n → ι, @ite ℝ≥0∞
    (∀ k < n, ((), (List.ofFn z).take k) ∉ L t) (Classical.propDecidable _)
    (addressWeight h n z (State.treeHistory n t)) 0

/-- Frozen masses before depth `n`, together with the still unexited generation. -/
noncomputable def truncatedMass (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (n : ℕ) (t : List ι → Option S) : ℝ :=
  ∑ k ∈ range n, (generationMass h L k t).toReal +
    (unexitedMass h L n t).toReal


/-- The line mass is measurable, independently of harmonicity or any law. -/
@[fun_prop] private lemma measurable_mass [Countable ι] {h : S → ℝ≥0∞} (hh : Measurable h)
    {L : (List ι → Option S) → Set (Unit × List ι)} (hL : ProbabilityTheory.Tree.IsRandomLine L) :
    Measurable (mass h L) := by
  apply Measurable.tsum
  intro u
  exact ((measurable_addressWeight hh u.length u.get).comp
    (State.measurable_treeHistory u.length)).ite
      (hL.measurableSet_mem ((), u)) measurable_const

omit [MeasurableSpace S] in
/-- Regroup the same node weights by their generations, using the native
list/finite-tuple equivalence rather than another population representation. -/
private lemma mass_eq_tsum_generation (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S) :
    mass h L t = ∑' n, generationMass h L n t := by
  let f (p : Sigma (fun n : ℕ => Fin n → ι)) : ℝ≥0∞ :=
    if ((), List.ofFn p.2) ∈ L t then addressWeight h p.1 p.2 (State.treeHistory p.1 t) else 0
  have he := (List.equivSigmaTuple (α := ι)).tsum_eq f
  have hs := tsum_sigma' f
  have hterm (u : List ι) : f (List.equivSigmaTuple u) =
      if ((), u) ∈ L t then
        addressWeight h u.length u.get (State.treeHistory u.length t) else 0 := by
    change (if ((), List.ofFn u.get) ∈ L t then
      addressWeight h u.length u.get (State.treeHistory u.length t) else 0) = _
    rw [List.ofFn_get]
  calc
    _ = ∑' u : List ι, f (List.equivSigmaTuple u) := tsum_congr fun u => (hterm u).symm
    _ = _ := he.trans hs

omit [MeasurableSpace S] in
/-- The frozen-mass decomposition is exactly the weight of the existing
combinatorial generation truncation, not a different cut construction. -/
private lemma mass_truncate (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S)
    (hL : Combinatorics.UlamHarris.RootIndexed.IsLine (L t)) (n : ℕ) :
    mass h (fun x => Combinatorics.UlamHarris.RootIndexed.Line.truncate (L x) n) t =
      ∑ k ∈ range n, generationMass h L k t + unexitedMass h L n t := by
  let L' := fun x => Combinatorics.UlamHarris.RootIndexed.Line.truncate (L x) n
  have hlo (k : ℕ) (hk : k < n) : generationMass h L' k t =
      generationMass h L k t := by
    unfold generationMass
    apply tsum_congr
    intro z
    have hm := Combinatorics.UlamHarris.RootIndexed.Line.mem_truncate_iff_of_lt hL
      (u := ((), List.ofFn z)) (by simpa only [List.length_ofFn] using hk)
    simp only [L', hm]
  have heq : generationMass h L' n t = unexitedMass h L n t := by
    unfold generationMass unexitedMass
    apply tsum_congr
    intro z
    have hm : ((), List.ofFn z) ∈ L' t ↔
        ∀ k < n, ((), (List.ofFn z).take k) ∉ L t := by
      dsimp only [L']
      rw [Combinatorics.UlamHarris.RootIndexed.Line.truncate,
        Combinatorics.UlamHarris.RootIndexed.Line.mem_firstEntrance_iff]
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.length_ofFn, or_true, true_and,
        not_or]
      constructor
      · intro hm k hk
        exact (hm k hk).1
      · intro hm k hk
        refine ⟨hm k hk, ?_⟩
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hk)]
        omega
    by_cases hc : ∀ k < n, ((), (List.ofFn z).take k) ∉ L t <;> simp [hm, hc]
  have hzero (k : ℕ) (hk : k ∉ range (n + 1)) : generationMass h L' k t = 0 := by
    have hkn : n < k := by
      simp only [mem_range] at hk
      omega
    have hnot (z : Fin k → ι) : ((), List.ofFn z) ∉ L' t := by
      intro hz
      have hd := Combinatorics.UlamHarris.RootIndexed.Line.truncate_depth_le hz
      simp only [List.length_ofFn] at hd
      omega
    simp only [generationMass, hnot, ite_false, tsum_zero]
  rw [mass_eq_tsum_generation, tsum_eq_sum hzero, sum_range_succ, heq]
  congr 1
  exact sum_congr rfl fun k hk => hlo k (mem_range.mp hk)

omit [MeasurableSpace S] in
/-- Frozen line mass starts at the normalized root weight. -/
@[simp] private lemma truncatedMass_zero (h : S → ℝ≥0∞)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S) :
    truncatedMass h L 0 t = 1 := by
  simp [truncatedMass, unexitedMass, addressWeight_zero, tsum_fintype]


omit [MeasurableSpace S] in
/-- With no stopping boundary, the same construction is the generation mass. -/
@[simp] private lemma truncatedMass_empty (h : S → ℝ≥0∞) (n : ℕ)
    (t : List ι → Option S) :
    truncatedMass h (fun _ => ∅) n t = (totalWeight h n (State.treeHistory n t)).toReal := by
  simp [truncatedMass, generationMass, unexitedMass, totalWeight,
    LocalBias.totalWeight, addressWeight]




open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S]

/-- Entrance of the realized distinguished ray into the line on its untyped tree. -/
def spineHit {h : S → ℝ≥0∞}
    (L : (List ι → Option S) → Set (Unit × List ι)) :
    Set (List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞})) :=
  {t | ∃ u, ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
    (t u).any Sum.isRight = true}

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- Generation-by-generation many-to-one, with a payoff known at each node's
whole generation (Biggins–Kyprianou (2004), proof of Lemma 14.1). -/
private lemma lintegral_linePayoff
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t})
    (g : (u : List ι) →
      (Π k : Finset.Iic u.length, (Unit × (Fin k.1 → ι)) → Option S) → ℝ≥0∞)
    (hg : ∀ u, Measurable (g u)) :
    (∫⁻ t, ∑' u : List ι, if ((), u) ∈ L t then
      addressWeight h u.length u.get (State.treeHistory u.length t) *
        g u (State.treeHistory u.length t) else 0 ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, ∑' u : List ι,
      if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (t u).any Sum.isRight = true then g u (untypedHistory Subtype.val u.length t) else 0
      ∂treeKernel Q hh harmonic (some (Sum.inr s)) := by
  let F (u : List ι) (t : List ι → Option S) :=
    if ((), u) ∈ L t then g u (State.treeHistory u.length t) else 0
  have hF (u : List ι) : Measurable[State.treeFiltration u.length] (F u) :=
    ((hg u).comp (Measurable.of_comap_le le_rfl)).ite (hsimple u) measurable_const
  have hi := lintegral_adaptedPayoff_eq Q hh harmonic s F hF
  refine (lintegral_congr fun t => ?_).trans (hi.trans (lintegral_congr fun t => ?_))
  · apply tsum_congr
    intro u
    by_cases ht : ((), u) ∈ L t <;> simp [F, ht]
  · apply tsum_congr
    intro u
    by_cases ht : ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) <;>
      by_cases htag : (t u).any Sum.isRight = true <;> simp [F, ht, htag]; rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The actual distinguished-line entrance event is measurable. -/
private lemma measurableSet_spineHit {h : S → ℝ≥0∞}
    {L : (List ι → Option S) → Set (Unit × List ι)} (hL : Tree.IsRandomLine L) :
    MeasurableSet (spineHit (h := h) L) := by
  have he : Measurable (fun t : List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      fun v => (t v).map (Sum.elim id Subtype.val)) := by
    have hm := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : {s // h s ≠ 0 ∧ h s ≠ ∞} → S)))
    fun_prop
  have ht : Measurable (fun o : Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      o.any Sum.isRight) := measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hm := MeasurableSet.iUnion fun u =>
    ((hL.measurableSet_mem ((), u)).preimage he).inter
      ((measurableSet_singleton true).preimage (ht.comp (measurable_pi_apply u)))
  convert hm using 1
  ext t
  simp only [spineHit, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]

omit [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private lemma sum_line_spine_indicator {h : S → ℝ≥0∞}
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : ∀ t, RootIndexed.IsLine (L t))
    (t : List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
    (hf : ∃ f, distinguishedNodes t = Set.range (lineagePrefix f)) :
    (∑' u : List ι, if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (t u).any Sum.isRight = true then (1 : ℝ≥0∞) else 0) =
      (spineHit L).indicator (fun _ => 1) t := by
  obtain ⟨f, hf⟩ := hf
  by_cases ht : t ∈ spineHit L
  · obtain ⟨u, hu, htagu⟩ := ht
    rw [Set.indicator_of_mem (show t ∈ spineHit L from ⟨u, hu, htagu⟩)]
    rw [tsum_eq_single u]
    · exact ite_eq_left ⟨hu, htagu⟩
    · intro v hv
      apply ite_eq_right
      rintro ⟨hvmem, htagv⟩
      have huc : u ∈ distinguishedNodes t := htagu
      have hvc : v ∈ distinguishedNodes t := htagv
      rw [hf] at huc hvc
      obtain ⟨n, rfl⟩ := huc
      obtain ⟨m, rfl⟩ := hvc
      apply hv
      rcases le_total m n with hmn | hnm
      · exact congrArg Prod.snd ((hL _).eq hvmem hu ⟨rfl, lineagePrefix_prefix f hmn⟩)
      · exact (congrArg Prod.snd ((hL _).eq hu hvmem ⟨rfl, lineagePrefix_prefix f hnm⟩)).symm
  · rw [Set.indicator_of_notMem ht]
    have hz (u : List ι) : (if ((), u) ∈ L (fun v =>
        (t v).map (Sum.elim id Subtype.val)) ∧ (t u).any Sum.isRight = true
        then (1 : ℝ≥0∞) else 0) = 0 := ite_eq_right (fun hu => ht ⟨u, hu⟩)
    simp only [hz, tsum_zero]

/-- Biggins–Kyprianou (2004), Lemma 14.1: the expected normalized line mass
is the probability that the same canonical distinguished ray meets the line. -/
theorem lintegral_mass_eq
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass h L t ∂State.treeKernel Q (some s.1)) =
      (treeKernel Q hh harmonic (some (Sum.inr s))) (spineHit L) := by
  have hi := lintegral_linePayoff Q hh harmonic s hsimple
    (fun _ _ => 1) (fun _ => measurable_const)
  simp only [mul_one] at hi
  change (∫⁻ t, mass h L t ∂State.treeKernel Q (some s.1)) = _ at hi
  refine hi.trans ?_
  rw [← lintegral_indicator_one (measurableSet_spineHit hL)]
  apply lintegral_congr_ae
  filter_upwards [ae_treeKernel_unique_spine Q hh harmonic s] with t ht
  exact sum_line_spine_indicator hL.isLine t ⟨ht.choose, ht.choose_spec.1.2⟩

/-- A generation-observable random line has normalized expected mass at most one. -/
private lemma lintegral_mass_le_one
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass h L t ∂State.treeKernel Q (some s.1)) ≤ 1 := by
  rw [lintegral_mass_eq Q hh harmonic s hL hsimple]
  exact prob_le_one

/-- Expected line mass is preserved exactly when the distinguished ray hits
almost surely (Biggins–Kyprianou (2004), Lemma 14.1). -/
private lemma lintegral_mass_eq_one_iff
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass h L t ∂State.treeKernel Q (some s.1)) = 1 ↔
      (treeKernel Q hh harmonic (some (Sum.inr s))) (spineHit L) = 1 := by
  rw [lintegral_mass_eq Q hh harmonic s hL hsimple]


/-- Summed fixed-address density, retaining dependence on both the selected
address and the entire generation history (Shi, Theorem 4.3, (4.11)–(4.13)). -/
private lemma lintegral_generationPayoff_eq {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ)
    (g : (Fin n → ι) → (Π k : Iic n, (Unit × (Fin k.1 → ι)) → Option S) → ℝ≥0∞)
    (hg : ∀ z, Measurable (g z)) :
    (∫⁻ t, ∑' z : Fin n → ι,
      addressWeight h n z (fun _k p => t (List.ofFn p.2)) *
        g z (fun _k p => t (List.ofFn p.2)) ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, ∑' z : Fin n → ι, if (t (List.ofFn z)).any Sum.isRight = true then
      g z (untypedHistory Subtype.val n t) else 0 ∂treeKernel Q hh harmonic (some (Sum.inr s)) := by
  classical
  have ht : Measurable (fun t : List ι → Option S =>
      fun _k : Iic n => fun p : Unit × (Fin _k.1 → ι) => t (List.ofFn p.2)) := by fun_prop
  have hb : Measurable (fun o : Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      o.any Sum.isRight) := measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hleft (z : Fin n → ι) : Measurable (fun t : List ι → Option S =>
      addressWeight h n z (fun _k p => t (List.ofFn p.2)) *
        g z (fun _k p => t (List.ofFn p.2))) :=
    ((measurable_addressWeight hh n z).comp ht).mul ((hg z).comp ht)
  have hright (z : Fin n → ι) : Measurable (fun t :
      List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      if (t (List.ofFn z)).any Sum.isRight = true then g z (untypedHistory Subtype.val n t) else 0) :=
    ((hg z).comp (measurable_untypedHistory measurable_subtype_coe n)).ite
      ((measurableSet_singleton true).preimage (hb.comp (measurable_pi_apply _))) measurable_const
  rw [lintegral_tsum (fun z => (hleft z).aemeasurable),
    lintegral_tsum (fun z => (hright z).aemeasurable)]
  exact tsum_congr fun z => (lintegral_treeKernel_fixedAddress Q hh harmonic s n z (hg z)).symm



open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

private lemma lintegral_generation_test
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ)
    (C : List ι → (List ι → Option S) → Prop)
    (hC : ∀ u, MeasurableSet[State.treeFiltration u.length] {t | C u t})
    {B : Set (List ι → Option S)} (hB : MeasurableSet[State.treeFiltration n] B) :
    (∫⁻ t in B, ∑' z : Fin n → ι,
      if C (List.ofFn z) t then addressWeight h n z (State.treeHistory n t) else 0
      ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, ∑' z : Fin n → ι, if (t (List.ofFn z)).any Sum.isRight = true then
      (if C (List.ofFn z) (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B then 1 else 0) else 0
      ∂treeKernel Q hh harmonic (some (Sum.inr s)) := by
  have hm (z : Fin n → ι) : Measurable[State.treeFiltration n]
      (fun t : List ι → Option S => if C (List.ofFn z) t ∧ t ∈ B then (1 : ℝ≥0∞) else 0) :=
    by
      have hc : MeasurableSet[State.treeFiltration n] {t | C (List.ofFn z) t} := by
        have hc := hC (List.ofFn z)
        rw [List.length_ofFn] at hc
        exact hc
      exact measurable_const.ite (hc.inter hB) measurable_const
  choose g hg hge using fun z => (hm z).exists_eq_measurable_comp
  have hi := lintegral_generationPayoff_eq Q hh harmonic s n g hg
  have hgread (z : Fin n → ι) (t : List ι → Option S) :
      g z (State.treeHistory n t) = if C (List.ofFn z) t ∧ t ∈ B then 1 else 0 :=
    (congrFun (hge z) t).symm
  have hleft : (∫⁻ t in B, ∑' z : Fin n → ι,
      if C (List.ofFn z) t then addressWeight h n z (State.treeHistory n t) else 0
        ∂State.treeKernel Q (some s.1)) =
      ∫⁻ t, ∑' z : Fin n → ι,
        addressWeight h n z (State.treeHistory n t) * g z (State.treeHistory n t)
          ∂State.treeKernel Q (some s.1) := by
    rw [← lintegral_indicator ((State.treeFiltration.le n) _ hB)]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ B
    · simp only [Set.indicator_of_mem ht]
      apply tsum_congr
      intro z
      rw [hgread]
      by_cases hc : C (List.ofFn z) t <;> simp [hc, ht]
    · simp only [Set.indicator_of_notMem ht]
      simp only [hgread, ht, and_false, ite_false, mul_zero, tsum_zero]
  refine hleft.trans (hi.trans ?_)
  apply lintegral_congr
  intro t
  apply tsum_congr
  intro z
  change (if (t (List.ofFn z)).any Sum.isRight = true then
    g z (State.treeHistory n (fun v => (t v).map (Sum.elim id Subtype.val))) else 0) = _
  rw [hgread]

omit [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private lemma tagged_generation_sum {h : S → ℝ≥0∞}
    (t : List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
    (f : ℕ → ι) (hf : IsRay (distinguishedNodes t) f)
    (hc : distinguishedNodes t = Set.range (lineagePrefix f))
    (n : ℕ) (g : List ι → ℝ≥0∞) :
    (∑' z : Fin n → ι, if (t (List.ofFn z)).any Sum.isRight = true then
      g (List.ofFn z) else 0) = g (lineagePrefix f n) := by
  obtain ⟨p, hp, hu⟩ := existsUnique_distinguished_generation t f hf hc n
  have hEq : List.ofFn p.2 = lineagePrefix f n := by
    have hmem : List.ofFn p.2 ∈ distinguishedNodes t := hp
    rw [hc] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hmn : m = n := by
      simpa only [length_lineagePrefix, List.length_ofFn] using congrArg List.length hm
    exact hm.symm.trans (congrArg (lineagePrefix f) hmn)
  rw [tsum_eq_single p.2, ite_eq_left hp, hEq]
  intro z hzp
  apply ite_eq_right
  intro hz
  exact hzp (congrArg Prod.snd (hu ((), z) hz))

omit [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private lemma ray_take (f : ℕ → ι) {n k : ℕ} (hk : k ≤ n) :
    (lineagePrefix f n).take k = lineagePrefix f k := by
  have hp := List.prefix_iff_eq_take.mp (lineagePrefix_prefix f hk)
  simpa only [length_lineagePrefix] using hp.symm

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private lemma measurable_line_test
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (u : List ι) :
    MeasurableSet[State.treeFiltration u.length] {t | ∀ k < u.length, ((), u.take k) ∉ L t} := by
  have heq : {t : List ι → Option S | ∀ k < u.length, ((), u.take k) ∉ L t} =
      ⋂ k : ℕ, {t | k < u.length → ((), u.take k) ∉ L t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k < u.length
  · have hlen : (u.take k).length ≤ u.length := by
      simp only [List.length_take]
      omega
    have hm : MeasurableSet[State.treeFiltration u.length] {t | ((), u.take k) ∈ L t} :=
      (State.treeFiltration.mono hlen) _ (hs ((), u.take k))
    simpa only [hk, true_implies, Set.compl_ofPred] using hm.compl
  · simp only [hk, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

private lemma lintegral_boundary_survival
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (n : ℕ) {B : Set (List ι → Option S)} (hB : MeasurableSet[State.treeFiltration n] B) :
    (∫⁻ t in B, generationMass h L n t ∂State.treeKernel Q (some s.1)) +
      (∫⁻ t in B, unexitedMass h L (n + 1) t ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t in B, unexitedMass h L n t ∂State.treeKernel Q (some s.1) := by
  let C (u : List ι) (t : List ι → Option S) := ∀ k < u.length, ((), u.take k) ∉ L t
  have hC := measurable_line_test hs
  have hbn := lintegral_generation_test Q hh harmonic s n C hC hB
  have hbn1 := lintegral_generation_test Q hh harmonic s (n + 1) C hC
    ((State.treeFiltration.mono n.le_succ) _ hB)
  have han := lintegral_generation_test Q hh harmonic s n
    (fun u t => ((), u) ∈ L t) (fun u => hs ((), u)) hB
  simp only [C, List.length_ofFn] at hbn hbn1
  change (∫⁻ t in B, generationMass h L n t ∂State.treeKernel Q (some s.1)) = _ at han
  have hun (m : ℕ) : unexitedMass h L m =
      (fun t => ∑' z : Fin m → ι,
        if ∀ k < m, ((), (List.ofFn z).take k) ∉ L t then
          addressWeight h m z (State.treeHistory m t) else 0) := by
    funext t
    unfold unexitedMass
    apply tsum_congr
    intro z
    by_cases hc : ∀ k < m, ((), (List.ofFn z).take k) ∉ L t <;> simp [hc]
  rw [hun n, hun (n + 1), han, hbn1, hbn]
  have he : Measurable (fun t : List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      fun v => (t v).map (Sum.elim id Subtype.val)) := by
    have hm := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : {s // h s ≠ 0 ∧ h s ≠ ∞} → S)))
    fun_prop
  have ht : Measurable (fun o : Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      o.any Sum.isRight) := measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hm : Measurable (fun t : List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      ∑' z : Fin n → ι, if (t (List.ofFn z)).any Sum.isRight = true then
        (if ((), List.ofFn z) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
          (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B then (1 : ℝ≥0∞) else 0) else 0) := by
    apply Measurable.tsum
    intro z
    refine Measurable.ite ((measurableSet_singleton true).preimage
      (ht.comp (measurable_pi_apply _))) ?_ measurable_const
    exact measurable_const.ite
      (((hL.measurableSet_mem _).preimage he).inter
        (((State.treeFiltration.le n) _ hB).preimage he)) measurable_const
  rw [← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [ae_treeKernel_unique_spine Q hh harmonic s] with t ht
  obtain ⟨f, ⟨hf, hc⟩, _⟩ := ht
  have ha := tagged_generation_sum t f hf hc n (fun u =>
    if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
      (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B then 1 else 0)
  have hb := tagged_generation_sum t f hf hc (n + 1) (fun u =>
    if (∀ k < n + 1, ((), u.take k) ∉ L (fun v => (t v).map (Sum.elim id Subtype.val))) ∧
      (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B then 1 else 0)
  have hd := tagged_generation_sum t f hf hc n (fun u =>
    if (∀ k < n, ((), u.take k) ∉ L (fun v => (t v).map (Sum.elim id Subtype.val))) ∧
      (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B then 1 else 0)
  rw [ha, hb, hd]
  have hbefore (m : ℕ) :
      (∀ k < m, ((), (lineagePrefix f m).take k) ∉ L
        (fun v => (t v).map (Sum.elim id Subtype.val))) ↔
      ∀ k < m, ((), lineagePrefix f k) ∉ L
        (fun v => (t v).map (Sum.elim id Subtype.val)) := by
    constructor <;> intro hb k hk
    · simpa only [ray_take f (Nat.le_of_lt hk)] using hb k hk
    · simpa only [ray_take f (Nat.le_of_lt hk)] using hb k hk
  simp only [hbefore]
  have ha : ((), lineagePrefix f n) ∈ L
      (fun v => (t v).map (Sum.elim id Subtype.val)) →
      ∀ k < n, ((), lineagePrefix f k) ∉ L
        (fun v => (t v).map (Sum.elim id Subtype.val)) := by
    intro hn k hk hkmem
    have heq := (hL.isLine _).eq hkmem hn ⟨rfl, lineagePrefix_prefix f (Nat.le_of_lt hk)⟩
    have hkn : k = n := by
      simpa only [length_lineagePrefix] using
        congrArg (fun p : Unit × List ι => p.2.length) heq
    omega
  have hb : (∀ k < n + 1, ((), lineagePrefix f k) ∉ L
      (fun v => (t v).map (Sum.elim id Subtype.val))) ↔
      (∀ k < n, ((), lineagePrefix f k) ∉ L
        (fun v => (t v).map (Sum.elim id Subtype.val))) ∧
      ((), lineagePrefix f n) ∉ L (fun v => (t v).map (Sum.elim id Subtype.val)) := by
    constructor
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
    · rintro ⟨h, hn⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact h k hk
      · exact hn
  simp only [hb]
  by_cases htB : (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B
  · simp only [htB, and_true]
    by_cases hn : ((), lineagePrefix f n) ∈ L
        (fun v => (t v).map (Sum.elim id Subtype.val))
    · simp [hn]
      exact ha hn
    · by_cases hprev : ∀ k < n, ((), lineagePrefix f k) ∉ L
          (fun v => (t v).map (Sum.elim id Subtype.val)) <;> simp [hn, hprev]
  · simp only [htB, and_false, ite_false, zero_add]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma measurable_generation_cut {h : S → ℝ≥0∞} (hh : Measurable h) (n : ℕ)
    (C : (Fin n → ι) → (List ι → Option S) → Prop)
    (hC : ∀ z, MeasurableSet[State.treeFiltration n] {t | C z t}) :
    Measurable[State.treeFiltration n] (fun t : List ι → Option S =>
      ∑' z : Fin n → ι, if C z t then addressWeight h n z (State.treeHistory n t) else 0) := by
  let : MeasurableSpace (List ι → Option S) := State.treeFiltration n
  apply Measurable.tsum
  intro z
  exact ((measurable_addressWeight hh n z).comp
    (Measurable.of_comap_le le_rfl)).ite (hC z) measurable_const

private lemma lintegral_generation_cut_le_one
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ)
    (C : (Fin n → ι) → (List ι → Option S) → Prop) :
    (∫⁻ t, ∑' z : Fin n → ι,
      if C z t then addressWeight h n z (State.treeHistory n t) else 0
        ∂State.treeKernel Q (some s.1)) ≤ 1 := by
  calc
    _ ≤ ∫⁻ t, totalWeight h n (State.treeHistory n t) ∂State.treeKernel Q (some s.1) := by
      apply lintegral_mono
      intro t
      apply tsum_le_tsum
      intro z
      dsimp only
      split_ifs <;> simp [addressWeight]
    _ = 1 := lintegral_totalWeight Q hh harmonic s n




open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

set_option backward.isDefEq.respectTransparency false in
/-- The mass frozen at `L` before generation `n`, together with the unexited
mass at `n`, is the martingale of Biggins–Kyprianou (2004), Lemma 14.3. -/
theorem martingale_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    Martingale (truncatedMass h L) (State.treeFiltration (ι := ι))
      (State.treeKernel Q (some s.1)) := by
  let P := State.treeKernel Q (some s.1)
  have hma (n : ℕ) : Measurable[State.treeFiltration n] (generationMass h L n) := by
    unfold generationMass
    apply measurable_generation_cut hh n
    intro z
    have hz := hs ((), List.ofFn z)
    rw [List.length_ofFn] at hz
    exact hz
  have hmb (n : ℕ) : Measurable[State.treeFiltration n] (unexitedMass h L n) := by
    unfold unexitedMass
    refine measurable_generation_cut hh n (fun z t =>
      ∀ k < n, ((), (List.ofFn z).take k) ∉ L t) ?_
    intro z
    have hz := measurable_line_test hs (List.ofFn z)
    rw [List.length_ofFn] at hz
    simpa only [List.length_ofFn] using hz
  have hba (n : ℕ) : (∫⁻ t, generationMass h L n t ∂P) < ∞ :=
    lt_of_le_of_lt (lintegral_generation_cut_le_one Q hh harmonic s n _) ENNReal.one_lt_top
  have hbb (n : ℕ) : (∫⁻ t, unexitedMass h L n t ∂P) < ∞ := by
    unfold unexitedMass
    exact lt_of_le_of_lt (lintegral_generation_cut_le_one Q hh harmonic s n
      (fun z t => ∀ k < n, ((), (List.ofFn z).take k) ∉ L t)) ENNReal.one_lt_top
  have hia (n : ℕ) : Integrable (fun t => (generationMass h L n t).toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      ((hma n).mono (State.treeFiltration.le n) le_rfl).aemeasurable (hba n).ne
  have hib (n : ℕ) : Integrable (fun t => (unexitedMass h L n t).toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      ((hmb n).mono (State.treeFiltration.le n) le_rfl).aemeasurable (hbb n).ne
  have hiaSum (n : ℕ) : Integrable
      (fun t => ∑ k ∈ range n, (generationMass h L k t).toReal) P := by
    exact integrable_finsetSum _ (fun k _ => hia k)
  have hadp : StronglyAdapted State.treeFiltration (truncatedMass h L) := by
    intro n
    apply StronglyMeasurable.add
    · apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact (((hma k).mono (State.treeFiltration.mono (by simpa using (mem_range.mp hk).le))
        le_rfl).ennreal_toReal).stronglyMeasurable
    · exact (hmb n).ennreal_toReal.stronglyMeasurable
  refine martingale_of_setIntegral_eq_succ hadp (fun n => (hiaSum n).add (hib n)) ?_
  intro n B hB
  have he := lintegral_boundary_survival Q hh harmonic s hL hs n hB
  have hfinA : ∀ᵐ t ∂P.restrict B, generationMass h L n t < ∞ :=
    ae_restrict_of_ae (ae_lt_top ((hma n).mono (State.treeFiltration.le n) le_rfl) (hba n).ne)
  have hfinB (m : ℕ) : ∀ᵐ t ∂P.restrict B, unexitedMass h L m t < ∞ :=
    ae_restrict_of_ae (ae_lt_top ((hmb m).mono (State.treeFiltration.le m) le_rfl) (hbb m).ne)
  have hreal : (∫ t in B, (generationMass h L n t).toReal ∂P) +
      (∫ t in B, (unexitedMass h L (n + 1) t).toReal ∂P) =
      ∫ t in B, (unexitedMass h L n t).toReal ∂P := by
    rw [integral_toReal (((hma n).mono (State.treeFiltration.le n) le_rfl).aemeasurable) hfinA,
      integral_toReal (((hmb (n + 1)).mono (State.treeFiltration.le (n + 1)) le_rfl).aemeasurable)
        (hfinB (n + 1)),
      integral_toReal (((hmb n).mono (State.treeFiltration.le n) le_rfl).aemeasurable) (hfinB n)]
    have hai : (∫⁻ t in B, generationMass h L n t ∂P) ≠ ∞ :=
      (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) (hba n)).ne
    have hbi : (∫⁻ t in B, unexitedMass h L (n + 1) t ∂P) ≠ ∞ :=
      (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) (hbb (n + 1))).ne
    exact (ENNReal.toReal_add hai hbi).symm.trans (congrArg ENNReal.toReal he)
  change (∫ t in B, (∑ k ∈ range n, (generationMass h L k t).toReal) +
    (unexitedMass h L n t).toReal ∂P) =
    ∫ t in B, (∑ k ∈ range (n + 1), (generationMass h L k t).toReal) +
      (unexitedMass h L (n + 1) t).toReal ∂P
  simp only [sum_range_succ]
  let F : (List ι → Option S) → ℝ := fun t =>
    ∑ k ∈ range n, (generationMass h L k t).toReal
  let A : (List ι → Option S) → ℝ := fun t => (generationMass h L n t).toReal
  let U : (List ι → Option S) → ℝ := fun t => (unexitedMass h L n t).toReal
  let V : (List ι → Option S) → ℝ := fun t => (unexitedMass h L (n + 1) t).toReal
  change (∫ t in B, (F + U) t ∂P) = ∫ t in B, ((F + A) + V) t ∂P
  have hF : Integrable F (P.restrict B) := (hiaSum n).integrableOn
  have hA : Integrable A (P.restrict B) := (hia n).integrableOn
  have hU : Integrable U (P.restrict B) := (hib n).integrableOn
  have hV : Integrable V (P.restrict B) := (hib (n + 1)).integrableOn
  simp only [Pi.add_apply]
  have hFA : Integrable (fun t => F t + A t) (P.restrict B) := hF.add hA
  rw [integral_add hF hU, integral_add hFA hV, integral_add hF hA]
  change (∫ t in B, A t ∂P) + (∫ t in B, V t ∂P) = ∫ t in B, U t ∂P at hreal
  linarith

/-- The real frozen mass is the actual existing truncated line's mass almost
surely. All its finitely many generation components are finite by normalization. -/
theorem ae_truncatedMass_eq
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    (L : (List ι → Option S) → Set (Unit × List ι))
    (hL : ∀ t, RootIndexed.IsLine (L t)) (n : ℕ) :
    (fun t => truncatedMass h L n t) =ᵐ[State.treeKernel Q (some s.1)]
      (fun t => (mass h (fun x => RootIndexed.Line.truncate (L x) n) t).toReal) := by
  have hfin : ∀ᵐ t ∂State.treeKernel Q (some s.1),
      ∀ k : ℕ, totalWeight h k (State.treeHistory k t) ≠ ∞ := by
    apply ae_all_iff.mpr
    intro k
    have hi := lintegral_totalWeight Q hh harmonic s k
    change (∫⁻ t, totalWeight h k (State.treeHistory k t)
      ∂State.treeKernel Q (some s.1)) = 1 at hi
    exact (ae_lt_top ((measurable_totalWeight hh k).comp (State.measurable_treeHistory k))
      (hi.trans_ne ENNReal.one_ne_top)).mono fun _ ht => ht.ne
  filter_upwards [hfin] with t ht
  have ha (k : ℕ) : generationMass h L k t ≠ ∞ := by
    apply (lt_of_le_of_lt ?_ (ht k).lt_top).ne
    unfold generationMass totalWeight
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs <;> simp [addressWeight]
  have hb : unexitedMass h L n t ≠ ∞ := by
    apply (lt_of_le_of_lt ?_ (ht n).lt_top).ne
    unfold unexitedMass totalWeight
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs <;> simp [addressWeight]
  rw [mass_truncate h L t (hL t) n,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun k _ => ha k)) hb,
    ENNReal.toReal_sum (fun k _ => ha k)]
  rfl

/-- The truncated line martingale preserves the normalized root expectation
(Biggins–Kyprianou (2004), Lemma 14.3, pp. 578–579). -/
theorem integral_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) (n : ℕ) :
    (∫ t, truncatedMass h L n t ∂State.treeKernel Q (some s.1)) = 1 := by
  have hm := martingale_truncatedMass Q hh harmonic s hL hs
  have hi := hm.setIntegral_eq (i := 0) (j := n) (Nat.zero_le n) MeasurableSet.univ
  simpa only [setIntegral_univ, truncatedMass_zero, integral_const,
    Measure.restrict_univ, probReal_univ, one_smul] using hi.symm

/-- The nonnegative frozen-mass martingale converges almost surely, using
Mathlib's L¹-bounded submartingale convergence theorem. -/
theorem ae_tendsto_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    ∀ᵐ t ∂State.treeKernel Q (some s.1),
      Filter.Tendsto (fun n => truncatedMass h L n t) Filter.atTop
        (nhds (State.treeFiltration.limitProcess (truncatedMass h L)
          (State.treeKernel Q (some s.1)) t)) := by
  have hm := martingale_truncatedMass Q hh harmonic s hL hs
  have hpos (n : ℕ) (t : List ι → Option S) : 0 ≤ truncatedMass h L n t := by
    exact add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hnorm (n : ℕ) : (fun t : List ι → Option S => ‖truncatedMass h L n t‖) =
      truncatedMass h L n := by
    funext t
    exact Real.norm_of_nonneg (hpos n t)
  have hb (n : ℕ) : eLpNorm (truncatedMass h L n) 1
      (State.treeKernel Q (some s.1)) = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable n), hnorm,
      integral_truncatedMass Q hh harmonic s hL hs, ENNReal.ofReal_one]
  exact hm.submartingale.ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le fun n => (hb n).le) ENNReal.one_lt_top)


end LiteratureProofTest.BigginsKyprianou2004

#print axioms LiteratureProofTest.BigginsKyprianou2004.lintegral_mass_eq
#print axioms LiteratureProofTest.BigginsKyprianou2004.martingale_truncatedMass
#print axioms LiteratureProofTest.BigginsKyprianou2004.ae_truncatedMass_eq
#print axioms LiteratureProofTest.BigginsKyprianou2004.integral_truncatedMass
#print axioms LiteratureProofTest.BigginsKyprianou2004.ae_tendsto_truncatedMass
