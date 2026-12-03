/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass
public import BranchProc.Probability.BranchingProcess.State.Kernel
public import BranchProc.Probability.Process.Tree.Line.Basic
public import Mathlib.Probability.Martingale.Convergence
import BranchProc.Probability.BranchingProcess.Spine.LocalBias.ManyToOne
import Mathlib.MeasureTheory.Function.FactorsThrough
import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.FiniteGeneration

namespace BranchProc

/-!
# Generation truncation of a generation-observable random line

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `martingale_truncatedMass` proves this is a native martingale in the
  original tree's generation filtration when membership of `L` is known
  at each node's generation; no optionality hypothesis is required.
* `ae_truncatedMass_eq` identifies this real mass almost surely with
  `(mass bias (Line.truncate L n)).toReal`, using finite expected local-bias mass.
* `integral_truncatedMass` proves `E[S_n] = 1` at every generation.
* `ae_tendsto_truncatedMass` proves almost-sure convergence to the native
  filtration limit process. Identifying that limit with full line mass requires
  the additional expectation-preservation hypothesis.

Assumptions are those of the existing finite-generation spine density:
measurable normalized local family densities and eligible-child support, an
eligible root, arbitrary measurable states and countable child slots.
No harmonic function is assumed. Generation observability may use
all states through a generation, including other branches. No higher moment,
path coverage or uniform integrability is assumed.

This is the mass recursion and martingale assertion in J. D. Biggins and
A. E. Kyprianou, *Measure change in multitype branching* (2004), §14,
Lemma 14.3, pp. 578–579, DOI 10.1239/aap/1086957585. The one-step conservation
identity is derived from the existing canonical spine density; stopped mass
is a sum of original tree weights, not another tree process.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

private lemma lintegral_generation_test
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain) (n : ℕ)
    (C : List ι → (List ι → Option S) → Prop)
    (hC : ∀ u, MeasurableSet[State.treeFiltration u.length] {t | C u t})
    {B : Set (List ι → Option S)} (hB : MeasurableSet[State.treeFiltration n] B) :
    (∫⁻ t in B, ∑' z : Fin n → ι,
      if C (List.ofFn z) t then addressWeight bias n z (State.treeHistory n t) else 0
      ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, ∑' z : Fin n → ι, if (t (List.ofFn z)).any Sum.isRight = true then
      (if C (List.ofFn z) (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∈ B then 1 else 0) else 0
      ∂treeKernel Q bias hbias (some (Sum.inr s)) := by
  have hm (z : Fin n → ι) : Measurable[State.treeFiltration n]
      (fun t : List ι → Option S => if C (List.ofFn z) t ∧ t ∈ B then (1 : ℝ≥0∞) else 0) :=
    by
      have hc : MeasurableSet[State.treeFiltration n] {t | C (List.ofFn z) t} := by
        have hc := hC (List.ofFn z)
        rw [List.length_ofFn] at hc
        exact hc
      exact measurable_const.ite (hc.inter hB) measurable_const
  choose g hg hge using fun z => (hm z).exists_eq_measurable_comp
  have hi := lintegral_generationHistoryPayoff_eq Q bias hbias s n g hg
  have hgread (z : Fin n → ι) (t : List ι → Option S) :
      g z (State.treeHistory n t) = if C (List.ofFn z) t ∧ t ∈ B then 1 else 0 :=
    (congrFun (hge z) t).symm
  have hleft : (∫⁻ t in B, ∑' z : Fin n → ι,
      if C (List.ofFn z) t then addressWeight bias n z (State.treeHistory n t) else 0
        ∂State.treeKernel Q (some s.1)) =
      ∫⁻ t, ∑' z : Fin n → ι,
        addressWeight bias n z (State.treeHistory n t) * g z (State.treeHistory n t)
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
private lemma tagged_generation_sum {bias : LocalBias S ι}
    (t : List ι → Option (S ⊕ bias.domain))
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
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (n : ℕ) {B : Set (List ι → Option S)} (hB : MeasurableSet[State.treeFiltration n] B) :
    (∫⁻ t in B, generationMass bias L n t ∂State.treeKernel Q (some s.1)) +
      (∫⁻ t in B, unexitedMass bias L (n + 1) t ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t in B, unexitedMass bias L n t ∂State.treeKernel Q (some s.1) := by
  let C (u : List ι) (t : List ι → Option S) := ∀ k < u.length, ((), u.take k) ∉ L t
  have hC := measurable_line_test hs
  have hbn := lintegral_generation_test Q bias hbias s n C hC hB
  have hbn1 := lintegral_generation_test Q bias hbias s (n + 1) C hC
    ((State.treeFiltration.mono n.le_succ) _ hB)
  have han := lintegral_generation_test Q bias hbias s n
    (fun u t => ((), u) ∈ L t) (fun u => hs ((), u)) hB
  simp only [C, List.length_ofFn] at hbn hbn1
  change (∫⁻ t in B, generationMass bias L n t ∂State.treeKernel Q (some s.1)) = _ at han
  have hun (m : ℕ) : unexitedMass bias L m =
      (fun t => ∑' z : Fin m → ι,
        if ∀ k < m, ((), (List.ofFn z).take k) ∉ L t then
          addressWeight bias m z (State.treeHistory m t) else 0) := by
    funext t
    unfold unexitedMass
    apply tsum_congr
    intro z
    by_cases hc : ∀ k < m, ((), (List.ofFn z).take k) ∉ L t <;> simp [hc]
  rw [hun n, hun (n + 1), han, hbn1, hbn]
  have he : Measurable (fun t : List ι → Option (S ⊕ bias.domain) =>
      fun v => (t v).map (Sum.elim id Subtype.val)) := by
    have hm := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : bias.domain → S)))
    fun_prop
  have ht : Measurable (fun o : Option (S ⊕ bias.domain) =>
      o.any Sum.isRight) := measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hm : Measurable (fun t : List ι → Option (S ⊕ bias.domain) =>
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
  filter_upwards [ae_treeKernel_unique_spine Q bias hbias s] with t ht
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
    · intro bias
      exact ⟨fun k hk => bias k (by omega), bias n (by omega)⟩
    · rintro ⟨bias, hn⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact bias k hk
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
private lemma measurable_generation_cut (bias : LocalBias S ι) (hD : MeasurableSet bias.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => bias.density s ξ i))) (n : ℕ)
    (C : (Fin n → ι) → (List ι → Option S) → Prop)
    (hC : ∀ z, MeasurableSet[State.treeFiltration n] {t | C z t}) :
    Measurable[State.treeFiltration n] (fun t : List ι → Option S =>
      ∑' z : Fin n → ι, if C z t then addressWeight bias n z (State.treeHistory n t) else 0) := by
  let : MeasurableSpace (List ι → Option S) := State.treeFiltration n
  apply Measurable.tsum
  intro z
  exact ((measurable_addressWeight bias hD hr n z).comp
    (Measurable.of_comap_le le_rfl)).ite (hC z) measurable_const

private lemma lintegral_generation_cut_le_one
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain) (n : ℕ)
    (C : (Fin n → ι) → (List ι → Option S) → Prop) :
    (∫⁻ t, ∑' z : Fin n → ι,
      if C z t then addressWeight bias n z (State.treeHistory n t) else 0
        ∂State.treeKernel Q (some s.1)) ≤ 1 := by
  calc
    _ ≤ ∫⁻ t, totalWeight bias n (State.treeHistory n t) ∂State.treeKernel Q (some s.1) := by
      apply lintegral_mono
      intro t
      apply tsum_le_tsum
      intro z
      dsimp only
      split_ifs <;> simp
    _ = 1 := lintegral_totalWeight Q bias hbias s n


set_option backward.isDefEq.respectTransparency false in
/-- The mass frozen at `L` before generation `n`, together with the unexited
mass at `n`, is the martingale of Biggins–Kyprianou (2004), Lemma 14.3. -/
theorem martingale_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    Martingale (truncatedMass bias L) (State.treeFiltration (ι := ι))
      (State.treeKernel Q (some s.1)) := by
  let P := State.treeKernel Q (some s.1)
  have hma (n : ℕ) : Measurable[State.treeFiltration n] (generationMass bias L n) := by
    unfold generationMass
    apply measurable_generation_cut bias hbias.measurableSet_domain hbias.measurable_density n
    intro z
    have hz := hs ((), List.ofFn z)
    rw [List.length_ofFn] at hz
    exact hz
  have hmb (n : ℕ) : Measurable[State.treeFiltration n] (unexitedMass bias L n) := by
    unfold unexitedMass
    refine measurable_generation_cut bias hbias.measurableSet_domain hbias.measurable_density n (fun z t =>
      ∀ k < n, ((), (List.ofFn z).take k) ∉ L t) ?_
    intro z
    have hz := measurable_line_test hs (List.ofFn z)
    rw [List.length_ofFn] at hz
    simpa only [List.length_ofFn] using hz
  have hba (n : ℕ) : (∫⁻ t, generationMass bias L n t ∂P) < ∞ :=
    lt_of_le_of_lt (lintegral_generation_cut_le_one Q bias hbias s n _) ENNReal.one_lt_top
  have hbb (n : ℕ) : (∫⁻ t, unexitedMass bias L n t ∂P) < ∞ := by
    unfold unexitedMass
    exact lt_of_le_of_lt (lintegral_generation_cut_le_one Q bias hbias s n
      (fun z t => ∀ k < n, ((), (List.ofFn z).take k) ∉ L t)) ENNReal.one_lt_top
  have hia (n : ℕ) : Integrable (fun t => (generationMass bias L n t).toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      ((hma n).mono (State.treeFiltration.le n) le_rfl).aemeasurable (hba n).ne
  have hib (n : ℕ) : Integrable (fun t => (unexitedMass bias L n t).toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      ((hmb n).mono (State.treeFiltration.le n) le_rfl).aemeasurable (hbb n).ne
  have hiaSum (n : ℕ) : Integrable
      (fun t => ∑ k ∈ range n, (generationMass bias L k t).toReal) P := by
    exact integrable_finsetSum _ (fun k _ => hia k)
  have hadp : StronglyAdapted State.treeFiltration (truncatedMass bias L) := by
    intro n
    apply StronglyMeasurable.add
    · apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact (((hma k).mono (State.treeFiltration.mono (by simpa using (mem_range.mp hk).le))
        le_rfl).ennreal_toReal).stronglyMeasurable
    · exact (hmb n).ennreal_toReal.stronglyMeasurable
  refine martingale_of_setIntegral_eq_succ hadp (fun n => (hiaSum n).add (hib n)) ?_
  intro n B hB
  have he := lintegral_boundary_survival Q bias hbias s hL hs n hB
  have hfinA : ∀ᵐ t ∂P.restrict B, generationMass bias L n t < ∞ :=
    ae_restrict_of_ae (ae_lt_top ((hma n).mono (State.treeFiltration.le n) le_rfl) (hba n).ne)
  have hfinB (m : ℕ) : ∀ᵐ t ∂P.restrict B, unexitedMass bias L m t < ∞ :=
    ae_restrict_of_ae (ae_lt_top ((hmb m).mono (State.treeFiltration.le m) le_rfl) (hbb m).ne)
  have hreal : (∫ t in B, (generationMass bias L n t).toReal ∂P) +
      (∫ t in B, (unexitedMass bias L (n + 1) t).toReal ∂P) =
      ∫ t in B, (unexitedMass bias L n t).toReal ∂P := by
    rw [integral_toReal (((hma n).mono (State.treeFiltration.le n) le_rfl).aemeasurable) hfinA,
      integral_toReal (((hmb (n + 1)).mono (State.treeFiltration.le (n + 1)) le_rfl).aemeasurable)
        (hfinB (n + 1)),
      integral_toReal (((hmb n).mono (State.treeFiltration.le n) le_rfl).aemeasurable) (hfinB n)]
    have hai : (∫⁻ t in B, generationMass bias L n t ∂P) ≠ ∞ :=
      (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) (hba n)).ne
    have hbi : (∫⁻ t in B, unexitedMass bias L (n + 1) t ∂P) ≠ ∞ :=
      (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) (hbb (n + 1))).ne
    exact (ENNReal.toReal_add hai hbi).symm.trans (congrArg ENNReal.toReal he)
  change (∫ t in B, (∑ k ∈ range n, (generationMass bias L k t).toReal) +
    (unexitedMass bias L n t).toReal ∂P) =
    ∫ t in B, (∑ k ∈ range (n + 1), (generationMass bias L k t).toReal) +
      (unexitedMass bias L (n + 1) t).toReal ∂P
  simp only [sum_range_succ]
  let F : (List ι → Option S) → ℝ := fun t =>
    ∑ k ∈ range n, (generationMass bias L k t).toReal
  let A : (List ι → Option S) → ℝ := fun t => (generationMass bias L n t).toReal
  let U : (List ι → Option S) → ℝ := fun t => (unexitedMass bias L n t).toReal
  let V : (List ι → Option S) → ℝ := fun t => (unexitedMass bias L (n + 1) t).toReal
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
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    (L : (List ι → Option S) → Set (Unit × List ι))
    (hL : ∀ t, RootIndexed.IsLine (L t)) (n : ℕ) :
    (fun t => truncatedMass bias L n t) =ᵐ[State.treeKernel Q (some s.1)]
      (fun t => (mass bias (fun x => RootIndexed.Line.truncate (L x) n) t).toReal) := by
  have hfin : ∀ᵐ t ∂State.treeKernel Q (some s.1),
      ∀ k : ℕ, totalWeight bias k (State.treeHistory k t) ≠ ∞ := by
    apply ae_all_iff.mpr
    intro k
    have hi := lintegral_totalWeight Q bias hbias s k
    change (∫⁻ t, totalWeight bias k (State.treeHistory k t)
      ∂State.treeKernel Q (some s.1)) = 1 at hi
    exact (ae_lt_top ((measurable_totalWeight bias hbias.measurableSet_domain hbias.measurable_density k).comp (State.measurable_treeHistory k))
      (hi.trans_ne ENNReal.one_ne_top)).mono fun _ ht => ht.ne
  filter_upwards [hfin] with t ht
  have ha (k : ℕ) : generationMass bias L k t ≠ ∞ := by
    apply (lt_of_le_of_lt ?_ (ht k).lt_top).ne
    unfold generationMass totalWeight
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs <;> simp
  have hb : unexitedMass bias L n t ≠ ∞ := by
    apply (lt_of_le_of_lt ?_ (ht n).lt_top).ne
    unfold unexitedMass totalWeight
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs <;> simp
  rw [mass_truncate bias L t (hL t) n,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun k _ => ha k)) hb,
    ENNReal.toReal_sum (fun k _ => ha k)]
  rfl

/-- The truncated line martingale preserves the normalized root expectation
(Biggins–Kyprianou (2004), Lemma 14.3, pp. 578–579). -/
theorem integral_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) (n : ℕ) :
    (∫ t, truncatedMass bias L n t ∂State.treeKernel Q (some s.1)) = 1 := by
  have hm := martingale_truncatedMass Q bias hbias s hL hs
  have hi := hm.setIntegral_eq (i := 0) (j := n) (Nat.zero_le n) MeasurableSet.univ
  simpa only [setIntegral_univ, truncatedMass_zero, integral_const,
    Measure.restrict_univ, probReal_univ, one_smul] using hi.symm

/-- The nonnegative frozen-mass martingale converges almost surely, using
Mathlib's L¹-bounded submartingale convergence theorem. -/
theorem ae_tendsto_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    ∀ᵐ t ∂State.treeKernel Q (some s.1),
      Filter.Tendsto (fun n => truncatedMass bias L n t) Filter.atTop
        (nhds (State.treeFiltration.limitProcess (truncatedMass bias L)
          (State.treeKernel Q (some s.1)) t)) := by
  have hm := martingale_truncatedMass Q bias hbias s hL hs
  have hpos (n : ℕ) (t : List ι → Option S) : 0 ≤ truncatedMass bias L n t := by
    exact add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hnorm (n : ℕ) : (fun t : List ι → Option S => ‖truncatedMass bias L n t‖) =
      truncatedMass bias L n := by
    funext t
    exact Real.norm_of_nonneg (hpos n t)
  have hb (n : ℕ) : eLpNorm (truncatedMass bias L n) 1
      (State.treeKernel Q (some s.1)) = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable n), hnorm,
      integral_truncatedMass Q bias hbias s hL hs, ENNReal.ofReal_one]
  exact hm.submartingale.ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le fun n => (hb n).le) ENNReal.one_lt_top)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
