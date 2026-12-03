/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Normal
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.FiniteGeneration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.BranchingProcess.State.Observation.Complement
import Mathlib.MeasureTheory.Function.FactorsThrough
import all BranchProc.Probability.BranchingProcess.Spine.LocalBias.Lemmas.Induction

namespace BranchProc

/-!
# Fixed-address density on complete outside-subtree information

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `lintegral_fixedAddress_outside` proves
  `E_bias[1_(w_n=z) F(erase X)] = E_Q[R_z F(X)]` whenever `F` is
  measurable in the full singleton-line past: all complementary branches may
  be observed to arbitrary depths. No finite-history restriction remains.
* `pathKernel_complement_fixedAddress` identifies the selected-address
  complement-observation law with the original complement law weighted by
  `R_z`. This is an actual measure identity on the complete outside data.

States are arbitrary measurable types and child slots are countable. The bias
is any admissible local family density; no harmonic function, offspring moment,
standard Borel state assumption or global tree-law absolute continuity is used.

The proof extends the fixed-address induction of Zhan Shi, *Branching Random
Walks* (2015), Theorem 4.3, (4.12)–(4.13), DOI 10.1007/978-3-319-25372-5,
using the existing complete-descendant branching law. This is the outside
information needed for arbitrary optional-line localization in Biggins and
Kyprianou, *Measure change in multitype branching* (2004), §14,
DOI 10.1239/aap/1086957585. The same original and biased trees are used.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
private abbrev History (S α : Type*) (n : ℕ) := Π k : Iic n, (Unit × (Fin k.1 → α)) → Option S
private abbrev Others (α : Type*) (n : ℕ) (z : Fin n → α) :=
  {q : Unit × (Fin n → α) // q ≠ ((), z)}

private lemma measurable_complement {S α : Type*} [MeasurableSpace S]
    (n : ℕ) (z : Fin n → α) :
    Measurable (State.complementObservation (S := S) n ((), z)) := by
  apply Measurable.prodMk (measurable_frestrictLe n)
  exact measurable_pi_iff.mpr fun q => State.descendantTree_measurable _

private lemma historyLaw {S α : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) (n : ℕ) :
    (State.pathKernel K s).map (frestrictLe n) =
      Kernel.partialTraj (X := fun k => (Unit × (Fin k → α)) → Option S)
        (State.generationHistoryKernel K) 0 n (fun _ _ => s) := by
  exact Kernel.traj_map_frestrictLe_apply 0 n _

private lemma lintegral_complement {S α : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) (n : ℕ) (z : Fin n → α)
    (g : History S α n × (Others α n z → List α → Option S) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, g (State.complementObservation n ((), z) x) ∂State.pathKernel K s) =
      ∫⁻ history, ∫⁻ trees, g (history, trees)
        ∂Measure.infinitePi (fun q : Others α n z => State.treeKernel K (history ⟨n, by simp⟩ q.1))
        ∂(State.pathKernel K s).map (frestrictLe n) := by
  have hj := State.descendantTrees_jointLaw K (Measure.dirac (fun _ : Unit => s)) n
    (fun q : Others α n z => q.1) Subtype.val_injective
  rw [← State.pathKernel_eq_generationPathLaw] at hj
  have he : (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
      (frestrictLe n x, fun (q : Others α n z) (u : List α) =>
        x (n + u.length) (q.1.1, Fin.append q.1.2 u.get))) =
      State.complementObservation n ((), z) := by
    funext x
    apply Prod.ext
    · rfl
    · funext q u
      exact (State.descendantTree_ofFn x n q.1 u).symm
  rw [he] at hj
  rw [← lintegral_map hg (measurable_complement n z), hj, Measure.lintegral_compProd hg]
  rfl


private lemma lintegral_complement_density {S α : Type*} [MeasurableSpace S]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    (n : ℕ) (z : Fin n → α)
    (G : History S α n × (Others α n z → List α → Option S) → ℝ≥0∞)
    (hG : Measurable G) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, if (x n ((), z)).any Sum.isRight = true then
      G (State.complementObservation n ((), z)
        (fun k p => (x k p).map (Sum.elim id Subtype.val))) else 0
      ∂State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))) =
    ∫⁻ x, addressWeight B n z (frestrictLe n x) *
      G (State.complementObservation n ((), z) x) ∂State.pathKernel Q (some s.1) := by
  classical
  let := reproductionKernel_isMarkovKernel Q B hB
  let E := S ⊕ B.domain
  let erase : E → S := Sum.elim id Subtype.val
  have he : Measurable erase := measurable_id.sumElim measurable_subtype_coe
  let eh (h : History E α n) : History S α n := fun k p => (h k p).map erase
  let et (ts : Others α n z → List α → Option E) :=
    fun q v => (ts q v).map erase
  have heh : Measurable eh := by
    have ho := measurable_option_map he
    fun_prop
  have het : Measurable et := by
    have ho := measurable_option_map he
    fun_prop
  let R : Kernel (History S α n) (Others α n z → List α → Option S) :=
    Kernel.infinitePi (fun q => (State.treeKernel Q).comap
      (fun h => h ⟨n, by simp⟩ q.1) (by fun_prop))
  let mean (h : History S α n) := ∫⁻ ts, G (h, ts) ∂R h
  have hm : Measurable mean := hG.lintegral_kernel_prod_right'
  let T (p : History E α n × (Others α n z → List α → Option E)) :=
    if (p.1 ⟨n, by simp⟩ ((), z)).any Sum.isRight = true then G (eh p.1, et p.2) else 0
  have htag : Measurable (fun o : Option E => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hT : Measurable T :=
    (hG.comp ((heh.comp measurable_fst).prodMk (het.comp measurable_snd))).ite
      ((measurableSet_singleton true).preimage
        (htag.comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst))))
      measurable_const
  have hl := lintegral_complement (reproductionKernel Q B) (some (Sum.inr s)) n z T hT
  have hread (x : Π k : ℕ, (Unit × (Fin k → α)) → Option E) :
      T (State.complementObservation n ((), z) x) =
        (if (x n ((), z)).any Sum.isRight = true then
          G (State.complementObservation n ((), z) (fun k p => (x k p).map erase)) else 0) := rfl
  simp only [hread] at hl
  have hgood : ∀ᵐ h ∂(State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))).map
      (frestrictLe n), ∃! p, (h ⟨n, by simp⟩ p).any Sum.isRight = true := by
    have hmset : MeasurableSet {h : History E α n |
        ∃! p, (h ⟨n, by simp⟩ p).any Sum.isRight = true} :=
      measurableSet_unique_distinguished.preimage (measurable_pi_apply _)
    apply (ae_map_iff (measurable_frestrictLe n).aemeasurable hmset).mpr
    exact (ae_pathKernel_unique_distinguished Q B hB s).mono (fun _ hx => hx n)
  have hmean : (∫⁻ h, ∫⁻ ts, T (h, ts)
      ∂Measure.infinitePi (fun q : Others α n z =>
        State.treeKernel (reproductionKernel Q B) (h ⟨n, by simp⟩ q.1))
      ∂(State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))).map (frestrictLe n)) =
    ∫⁻ h, if (h ⟨n, by simp⟩ ((), z)).any Sum.isRight = true then mean (eh h) else 0
      ∂(State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))).map (frestrictLe n) := by
    apply lintegral_congr_ae
    filter_upwards [hgood] with h huniq
    by_cases hu : (h ⟨n, by simp⟩ ((), z)).any Sum.isRight = true
    · simp only [T, hu, ↓reduceIte]
      have hmap : (Measure.infinitePi (fun q : Others α n z =>
          State.treeKernel (reproductionKernel Q B) (h ⟨n, by simp⟩ q.1))).map et =
          R (eh h) := by
        change (Measure.infinitePi (fun q : Others α n z =>
          State.treeKernel (reproductionKernel Q B) (h ⟨n, by simp⟩ q.1))).map
            (fun ts q => Step.map erase (ts q)) = _
        rw [Measure.infinitePi_map_pi _ (fun _ => Step.map_measurable he)]
        dsimp only [R]
        rw [Kernel.infinitePi_apply]
        congr 1
        funext q
        rw [Kernel.comap_apply]
        change _ = State.treeKernel Q ((h ⟨n, by simp⟩ q.1).map erase)
        have hn : (h ⟨n, by simp⟩ q.1).any Sum.isRight ≠ true := by
          intro hq
          exact q.2 ((huniq.unique hq hu))
        cases hv : h ⟨n, by simp⟩ q.1 with
        | none => exact treeKernel_normal_map Q B hB none
        | some a => cases a with
          | inl a => exact treeKernel_normal_map Q B hB (some a)
          | inr a => simp [hv] at hn
      have hgm : Measurable (fun ts => G (eh h, ts)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hgm het, hmap]
    · simp [T, hu]
  have hd := lintegral_partialTraj_fixedAddress Q B hB s n z hm
  rw [← historyLaw (reproductionKernel Q B) (some (Sum.inr s)) n,
    ← historyLaw Q (some s.1) n] at hd
  have hr := lintegral_complement Q (some s.1) n z
    (fun p => addressWeight B n z p.1 * G p)
    (((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z).comp
      measurable_fst).mul hG)
  have heq : (∫⁻ h, addressWeight B n z h * mean h
      ∂(State.pathKernel Q (some s.1)).map (frestrictLe n)) =
    ∫⁻ h, ∫⁻ ts, addressWeight B n z h * G (h, ts)
      ∂Measure.infinitePi (fun q : Others α n z => State.treeKernel Q (h ⟨n, by simp⟩ q.1))
      ∂(State.pathKernel Q (some s.1)).map (frestrictLe n) := by
    apply lintegral_congr
    intro h
    exact (lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))).symm
  exact hl.trans (hmean.trans (hd.trans (heq.trans hr.symm)))


/-- Fixed-address change of measure for every complete outside-subtree payoff. -/
theorem lintegral_fixedAddress_outside {S α : Type*} [MeasurableSpace S]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (n : ℕ) (z : Fin n → α)
    (F : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℝ≥0∞)
    (hF : Measurable[Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance)
      {((), List.ofFn z)}] F) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, if (x n ((), z)).any Sum.isRight = true then
      F (fun k p => (x k p).map (Sum.elim id Subtype.val)) else 0
      ∂State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))) =
    ∫⁻ x, addressWeight B n z (frestrictLe n x) * F x ∂State.pathKernel Q (some s.1) := by
  rw [State.linePast_singleton_eq_comap_complementObservation n ((), z)] at hF
  obtain ⟨G, hG, hGE⟩ := hF.exists_eq_measurable_comp
  have hi := lintegral_complement_density Q B hB s n z G hG
  simpa only [hGE, Function.comp_apply] using hi

/-- The joint complement-observation law has exactly the ancestral density. -/
theorem pathKernel_complement_fixedAddress {S α : Type*} [MeasurableSpace S]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (n : ℕ) (z : Fin n → α) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    ((State.pathKernel (reproductionKernel Q B) (some (Sum.inr s))).restrict
      {x | (x n ((), z)).any Sum.isRight = true}).map
        (fun x => State.complementObservation n ((), z)
          (fun k p => (x k p).map (Sum.elim id Subtype.val))) =
    ((State.pathKernel Q (some s.1)).map (State.complementObservation n ((), z))).withDensity
      (fun p => addressWeight B n z p.1) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have he : Measurable (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain) =>
      fun k p => (x k p).map (Sum.elim id Subtype.val)) := by
    have ho := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : B.domain → S)))
    fun_prop
  have hw : Measurable (fun p : History S α n × (Others α n z → List α → Option S) =>
      addressWeight B n z p.1) :=
    (measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z).comp
      measurable_fst
  have htag : Measurable (fun o : Option (S ⊕ B.domain) => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  have ht : MeasurableSet {x : Π k : ℕ,
      (Unit × (Fin k → α)) → Option (S ⊕ B.domain) |
      (x n ((), z)).any Sum.isRight = true} :=
    (measurableSet_singleton true).preimage
      (htag.comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))
  apply Measure.ext_of_lintegral
  intro G hG
  have hread : Measurable (fun x : Π k : ℕ,
      (Unit × (Fin k → α)) → Option (S ⊕ B.domain) =>
      State.complementObservation n ((), z)
        (fun k p => (x k p).map (Sum.elim id Subtype.val))) :=
    (measurable_complement n z).comp he
  rw [lintegral_map hG hread,
    lintegral_withDensity_eq_lintegral_mul _ hw hG,
    lintegral_map (hw.mul hG) (measurable_complement n z), ← lintegral_indicator ht]
  simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.mul_apply, State.complementObservation] using
    lintegral_complement_density Q B hB s n z G hG
end ProbabilityTheory.BranchingProcess.Spine.LocalBias
