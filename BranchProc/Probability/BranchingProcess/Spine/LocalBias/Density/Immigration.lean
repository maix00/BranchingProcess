/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Conditional
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.FiniteGeneration
import all BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Lemmas.Truncation

namespace BranchProc

/-!
# Total density conditioned on the normal immigration boundary

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `condLExp_totalWeight_le_immigrationMass` bounds the erased total density
  of the actual biased tree conditioned at its first-normal line:
  `E_hat[W_n(erase(T)) | F_L] ≤ mass_(L∧n)(B.comap erase,T)`.
* `ae_immigrationMass_eq_spineSiblingSum` identifies the actual cut mass with
  `R_n + ∑_(k<n) R_k ∑_(i≠chosen) r_(k,i)`.
* `ae_immigrationMass_le_spineFamilySum` bounds it by the full-family sums.
* `ae_spineWeights_finite` derives finite prefix and weighted-family
  contributions at every generation without extra moment assumptions.
* `ae_spineWeight_ne_zero` derives positivity of the selected prefix density.
* `ae_spineFamilyWeight_ne_top` derives finiteness of the full family weight
  itself, without a biased first-moment assumption.
* `ae_spineLogIncrement_eq_log_stepWeight` identifies log-prefix increments
  with the actual selected one-step local log factors.

The right side is the actual ancestral mass of immigration roots before `n`
plus the unexited generation mass. It is not an assumed compensator. The
proof reuses the existing deterministic cut decomposition, the strong branching
conditional normal-subtree law, and native conditional monotone summation.
The admissibility assumption concerns `B` under the original `Q`; the pulled
back weights are **not** assumed admissible under biased reproduction.
No moment, harmonicity, finite family, mean-preserving line, generation
observability or uniform integrability is needed, and the initial role-valued
root law is arbitrary.

This is the immigration conditional-density upper bound in Russell Lyons,
*A Simple Path to Biggins' Martingale Convergence for Branching Random Walk*
(1997), proof of (iv) ⇒ (iii), corrected author version of 20 April 2012,
p. 5, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The actual sibling identity
and full-family bound below feed the sufficient criterion assembled in
`Density/UniformIntegrability`; no full Biggins equivalence is asserted here.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]

set_option backward.isDefEq.respectTransparency false

/-- Conditional immigration bound on the actual biased state-tree process,
with the original ancestral factors pulled back through role erasure. -/
theorem condLExp_totalWeight_le_immigrationMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Unit → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (n : ℕ) :
    let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
    let erase : S ⊕ B.domain → S := Sum.elim id Subtype.val
    let line := fun t : List α → Option (S ⊕ B.domain) =>
      RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
    letI := reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ x ∂State.generationPathLaw (reproductionKernel Q B) initial,
      (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
        (fun x => totalWeight B n (fun k p => (x k.1 p).map erase)) | hL.measurableSpace] x ≤
      StoppingLine.mass (B.comap erase) (fun t => RootIndexed.Line.truncate (line t) n)
        (fun u => State.stateAt ((),u) x) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let P := State.generationPathLaw (reproductionKernel Q B) initial
  let f : S ⊕ B.domain → S := Sum.elim id Subtype.val
  have hf : Measurable f := measurable_id.sumElim measurable_subtype_coe
  let Cb := B.comap f
  have hD := measurableSet_domain_comap B hf hB.measurableSet_domain
  have hr := measurable_density_comap B hf hB.measurable_density
  let tree (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) :=
    fun u => State.stateAt ((), u) x
  let line := fun t : List α → Option (S ⊕ B.domain) =>
    RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  have hline (x) : line (tree x) = normalEntranceLine B x := by
    dsimp only [line, normalEntranceLine, State.firstEntranceLine]
    congr 1
    ext ⟨r,u⟩
    cases r
    simp only [Set.mem_ofPred_eq, Set.mem_range, tree]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨Sum.inl s, ⟨s,rfl⟩, hs⟩
    · rintro ⟨_, ⟨s,rfl⟩, hs⟩
      exact ⟨s,hs⟩
  have hread (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) (m : ℕ) :
      State.treeHistory m (tree x) = frestrictLe m x := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  let X (u : List α) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) : ℝ≥0∞ :=
    if ((),u) ∈ line (tree x) ∧ u.length < n then
      addressWeight Cb u.length u.get (frestrictLe u.length x) *
        totalWeight Cb (n-u.length)
          (State.treeHistory (n-u.length) (State.descendantTree ((),u) x)) else 0
  let C (u : List α) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) : ℝ≥0∞ :=
    if ((),u) ∈ line (tree x) ∧ u.length < n then
      addressWeight Cb u.length u.get (frestrictLe u.length x) else 0
  let U (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) :=
    StoppingLine.unexitedMass Cb line n (tree x)
  have hOpt : Tree.IsOptionalLine
      (Tree.linePast (MeasurableSpace.comap State.rootStates inferInstance)
        (fun u => MeasurableSpace.comap (State.offspringStates u) inferInstance))
      (fun x => line (tree x)) := by
    simpa only [funext hline] using hL
  have hU : Measurable[hL.measurableSpace] U := by
    have hi := StoppingLine.measurable_unexitedMass Cb hD hr hOpt n
    have hs : hOpt.measurableSpace = hL.measurableSpace := by
      apply MeasurableSpace.ext
      intro A
      change (MeasurableSet A ∧ ∀ ℓ, RootIndexed.IsLine ℓ →
        MeasurableSet[Tree.linePast
          (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α)
            (S := S ⊕ B.domain)) inferInstance)
          (fun u => MeasurableSpace.comap (State.offspringStates (S := S ⊕ B.domain) u)
            inferInstance) ℓ] (A ∩ {x | RootIndexed.Line.Precedes (line (tree x)) ℓ})) ↔
        (MeasurableSet A ∧ ∀ ℓ, RootIndexed.IsLine ℓ →
        MeasurableSet[Tree.linePast
          (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α)
            (S := S ⊕ B.domain)) inferInstance)
          (fun u => MeasurableSpace.comap (State.offspringStates (S := S ⊕ B.domain) u)
            inferInstance) ℓ] (A ∩ {x | RootIndexed.Line.Precedes (normalEntranceLine B x) ℓ}))
      simp only [hline]
    rw [← hs]
    exact hi
  have hW (m : ℕ) : Measurable (fun t : List α → Option (S ⊕ B.domain) =>
      totalWeight Cb m (State.treeHistory m t)) :=
    (measurable_totalWeight Cb hD hr m).comp (State.measurable_treeHistory m)
  have hm (u : List α) : Measurable (X u) := by
    have hcond : MeasurableSet {x | ((),u) ∈ line (tree x) ∧ u.length < n} := by
      by_cases hu : u.length < n
      · simpa only [hline, hu, and_true] using hL.toIsRandomLine.measurableSet_mem ((),u)
      · simp only [hu, and_false, Set.ofPred_false]
        exact MeasurableSet.empty
    exact (((measurable_addressWeight Cb hD hr _ _).comp (measurable_frestrictLe _)).mul
      ((hW _).comp (State.descendantTree_measurable ((),u)))).ite hcond measurable_const
  have hc (u : List α) : ∀ᵐ x ∂P, P⁻[X u | hL.measurableSpace] x ≤ C u x := by
    by_cases hu : u.length < n
    · have hi := condLExp_immigrationAddressContinuation_le Q B hB initial () u.length u.get
        (fun _ => n-u.length) measurable_const
      simp only [List.ofFn_get] at hi
      have hh (x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) (m : ℕ) :
          (fun k : Iic m => fun p : Unit × (Fin k.1 → α) => x k.1 ((),p.2)) =
            frestrictLe m x := by
        funext k ⟨r,z⟩
        cases r
        rfl
      simp only [← addressWeight_comap, hh] at hi
      have he : X u = {x | ((),u) ∈ normalEntranceLine B x}.indicator (fun x =>
          addressWeight Cb u.length u.get (frestrictLe u.length x) *
            totalWeight B (n-u.length) (State.treeHistory (n-u.length) (fun v =>
              (State.descendantTree ((),u) x v).map f))) := by
        funext x
        by_cases hx : ((),u) ∈ normalEntranceLine B x
        · simp only [X,hline,hu,and_true,hx,ite_true,Set.indicator_of_mem (show x ∈ {x | ((),u) ∈ normalEntranceLine B x} from hx)]
          rw [show Cb = B.comap f from rfl, totalWeight_comap]
          rfl
        · simp only [X,hline,hu,and_true,hx,ite_false,Set.indicator_of_notMem (show x ∉ {x | ((),u) ∈ normalEntranceLine B x} from hx)]
      rw [he]
      simpa only [C,hline,hu,and_true,Set.indicator,Set.mem_ofPred_eq,f,P,Cb] using hi
    · have hX : X u = 0 := by funext x; simp [X, hu]
      have hC : C u = 0 := by funext x; simp [C, hu]
      rw [hX,hC,condLExp_zero]
      exact Filter.Eventually.of_forall fun _ => le_rfl
  have hsum : ∀ᵐ x ∂P, P⁻[(fun x => ∑' u, X u x) | hL.measurableSpace] x ≤
      ∑' u, C u x := by
    have hi := condLExp_tsum (P := P) hL.measurableSpace (fun u => (hm u).aemeasurable)
    have he : (∑' u, X u) = (fun x => ∑' u, X u x) := funext fun _ => ENNReal.tsum_apply
    rw [← he]
    filter_upwards [hi, ae_all_iff.mpr hc] with x hx hcx
    rw [hx, ENNReal.tsum_apply]
    exact tsum_le_tsum hcx
  have hdecomp : (fun x => totalWeight Cb n (frestrictLe n x)) =
      (fun x => ∑' u, X u x) + U := by
    funext x
    have hi := StoppingLine.totalWeight_eq_lineContinuations_add_unexited
      Cb n (tree x) (line (tree x)) (hOpt.isLine x)
    simp only [hread] at hi
    exact hi
  have hXm : Measurable (fun x => ∑' u, X u x) := Measurable.tsum hm
  have ha := condLExp_add_left (P := P) (mΩ := hL.measurableSpace) U hXm.aemeasurable
  have hu := condLExp_eq_self hL.measurableSpace_le P hU
  change ∀ᵐ x ∂P, P⁻[(fun x => totalWeight B n (fun k p => (x k.1 p).map f)) |
    hL.measurableSpace] x ≤ _
  have hw : (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain) => totalWeight B n (fun k p => (x k.1 p).map f)) =
      (fun x => totalWeight Cb n (frestrictLe n x)) := by
    funext x
    exact (totalWeight_comap B f n _).symm
  rw [hw,hdecomp]
  filter_upwards [ha,hsum] with x hx hs
  rw [hx, Pi.add_apply, hu]
  calc
    _ ≤ (∑' u, C u x) + U x := add_le_add_left hs _
    _ = _ := by
      simpa only [hread,C,U] using
        (StoppingLine.mass_truncate_eq_lowMass_add_unexited Cb line (tree x) (hOpt.isLine x) n).symm


/-- The actual first-normal cut has precisely the spinal prefix plus the
weighted siblings born up to the cut generation. The birth-at-`n` terms are
included. All endpoint support is derived from finite-history density. -/
theorem ae_immigrationMass_eq_spineSiblingSum
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n,
      let C := B.comap (Sum.elim id Subtype.val)
      StoppingLine.mass C (fun t => RootIndexed.Line.truncate
        (RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ a, t u.2 = some (Sum.inl a)}) n) t =
        spineWeight B defaultChild n t +
          ∑ k ∈ range n, spineWeight B defaultChild k t *
            ∑' i, if i ≠ spineRay defaultChild t k then
              stepWeight C (t (List.ofFn (spinePrefix defaultChild t k)))
                (fun j => t (List.ofFn (spinePrefix defaultChild t k) ++ [j])) i else 0 := by
  filter_upwards [ae_treeKernel_spineRay Q B hB s defaultChild,
    ae_biasedTree_addressWeight_supported Q B hB s] with t ht hs
  obtain ⟨hf,hcarrier⟩ := ht
  let f := spineRay defaultChild t
  let C : LocalBias (S ⊕ B.domain) α := B.comap (Sum.elim id Subtype.val)
  have hsupport (u : List α) (hu : addressWeight C u.length u.get
      (State.treeHistory u.length t) ≠ 0) : ∃ v, t u = some v := by
    have hi := hs u.length u.get
    simp only [List.ofFn_get] at hi
    have hpos : addressWeight B u.length u.get (State.treeHistory u.length
        (fun v => (t v).map (Sum.elim id Subtype.val))) ≠ 0 := by
      change addressWeight B u.length u.get
        (fun k p => (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) ≠ 0
      simpa only [C,addressWeight_comap,State.treeHistory] using hu
    obtain ⟨v,hv,_⟩ := hi hpos
    exact ⟨v,hv⟩
  have hpref (n : ℕ) : spinePrefix defaultChild t n = (fun j : Fin n => f j) := by
    apply List.ofFn_injective
    exact (spinePrefix_eq_of_isRay defaultChild t f hf hcarrier n).trans
      (lineagePrefix_eq_ofFn f n)
  intro n
  dsimp only
  rw [mass_truncate_normal_eq_rayBoundary C t f hcarrier hsupport n,
    mass_truncate_rayBoundary]
  simp only [spineWeight,hpref,← lineagePrefix_eq_ofFn]
  rfl

/-- Discarding the selected-child subtraction bounds actual cut mass by
spinal prefix mass and the full offspring-family immigration contributions. -/
theorem ae_immigrationMass_le_spineFamilySum
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n,
      StoppingLine.mass (B.comap (Sum.elim id Subtype.val)) (fun t => RootIndexed.Line.truncate
        (RootIndexed.Line.firstEntrance {u : Unit × List α | ∃ a, t u.2 = some (Sum.inl a)}) n) t ≤
        spineWeight B defaultChild n t +
          ∑ k ∈ range n, spineWeight B defaultChild k t * spineFamilyWeight B defaultChild k t := by
  filter_upwards [ae_immigrationMass_eq_spineSiblingSum Q B hB s defaultChild] with t ht n
  rw [ht n]
  gcongr with k hk
  apply tsum_le_tsum
  intro i
  by_cases hi : i ≠ spineRay defaultChild t k <;> simp [hi]


/-- Prefix weights and the full-family immigration contributions are finite
at every finite generation under the actual biased tree law. This is local
finite-history density, not a moment assumption on biased family weights. -/
theorem ae_spineWeights_finite
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n,
      spineWeight B defaultChild n t ≠ ∞ ∧
        spineWeight B defaultChild n t * spineFamilyWeight B defaultChild n t ≠ ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n => ae_treeKernel_totalWeight Q B hB s n)] with t ht n
  let C : LocalBias (S ⊕ B.domain) α := B.comap (Sum.elim id Subtype.val)
  have hm (k : ℕ) : totalWeight C k (State.treeHistory k t) ≠ ∞ := by
    dsimp only [C]
    rw [totalWeight_comap]
    exact (ht k).2
  constructor
  · exact ne_top_of_le_ne_top (hm n) (le_tsum
      (fun z => addressWeight C n z (State.treeHistory n t)) (spinePrefix defaultChild t n))
  · exact ne_top_of_le_ne_top (hm (n+1))
      (addressWeight_mul_tsum_stepWeight_le_totalWeight C t n (spinePrefix defaultChild t n))


/-- The observed spinal prefix has positive original density almost surely.
This is transported from its fixed-address joint density, not assumed. -/
theorem ae_spineWeight_ne_zero
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n,
      spineWeight B defaultChild n t ≠ 0 := by
  let P := treeKernel Q B hB (some (Sum.inr s))
  have hi (n : ℕ) (z : Fin n → α) : ∀ᵐ t ∂P,
      (t (List.ofFn z)).any Sum.isRight = true →
        addressWeight B n z (untypedHistory Subtype.val n t) ≠ 0 := by
    let H := untypedHistory (ι := α) (T := B.domain) Subtype.val n
    let μ := (State.treeKernel Q (some s.1)).map (State.treeHistory n)
    let A := {t : List α → Option (S ⊕ B.domain) | (t (List.ofFn z)).any Sum.isRight = true}
    have hH : Measurable H := measurable_untypedHistory measurable_subtype_coe n
    have hA : MeasurableSet A := (measurableSet_singleton true).preimage
      ((show Measurable (fun o : Option (S ⊕ B.domain) => o.any Sum.isRight) from
        measurable_option_elim false (measurable_const.sumElim measurable_const)).comp
        (measurable_pi_apply _))
    have hR := measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z
    have hp : ∀ᵐ x ∂μ.withDensity (addressWeight B n z), addressWeight B n z x ≠ 0 :=
      (ae_withDensity_iff hR).mpr (Filter.Eventually.of_forall fun _ hx => hx)
    have hfixed : (P.restrict A).map H = μ.withDensity (addressWeight B n z) :=
      treeKernel_fixedAddress_measure Q B hB s n z
    rw [← hfixed] at hp
    exact (ae_restrict_iff' hA).mp (ae_of_ae_map hH.aemeasurable hp)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hi n)),
    ae_treeKernel_spinePrefix Q B hB s defaultChild] with t hi hp n
  have htag := (hp n (spinePrefix defaultChild t n)).mp rfl
  have hn := hi n (spinePrefix defaultChild t n) htag
  change addressWeight (B.comap (Sum.elim id Subtype.val)) n
    (spinePrefix defaultChild t n) (State.treeHistory n t) ≠ 0
  rw [addressWeight_comap]
  exact hn

/-- The full original family weight observed at the actual spinal parent is
finite under the biased law. This is automatic and is not a biased first-moment
assumption. In particular `toReal` does not silently discard infinite families. -/
theorem ae_spineFamilyWeight_ne_top
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n,
      spineFamilyWeight B defaultChild n t ≠ ∞ := by
  filter_upwards [ae_spineWeight_ne_zero Q B hB s defaultChild,
    ae_spineWeights_finite Q B hB s defaultChild] with t hpos hfin n htop
  have hi := (hfin n).2
  rw [htop,ENNReal.mul_top (hpos n)] at hi
  exact hi rfl


/-- Actual log-prefix increments are the logs of the original one-step
local factors at the selected child. Positive finite prefixes and local
finiteness are derived from the biased law, not additional moment premises. -/
theorem ae_spineLogIncrement_eq_log_stepWeight
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) (defaultChild : α) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n,
      spineLogIncrement B defaultChild n t =
        Real.log (stepWeight (B.comap (Sum.elim id Subtype.val))
          (t (List.ofFn (spinePrefix defaultChild t n)))
          (fun j => t (List.ofFn (spinePrefix defaultChild t n) ++ [j]))
          (spineRay defaultChild t n)).toReal := by
  filter_upwards [ae_spineWeights_finite Q B hB s defaultChild,
    ae_spineWeight_ne_zero Q B hB s defaultChild,
    ae_treeKernel_spineRay Q B hB s defaultChild] with t hfin hpos ht n
  obtain ⟨hf,hcarrier⟩ := ht
  let f := spineRay defaultChild t
  let C : LocalBias (S ⊕ B.domain) α := B.comap (Sum.elim id Subtype.val)
  let A := stepWeight C (t (List.ofFn (spinePrefix defaultChild t n)))
    (fun j => t (List.ofFn (spinePrefix defaultChild t n) ++ [j])) (f n)
  have hpref (k : ℕ) : spinePrefix defaultChild t k = (fun j : Fin k => f j) := by
    apply List.ofFn_injective
    exact (spinePrefix_eq_of_isRay defaultChild t f hf hcarrier k).trans
      (lineagePrefix_eq_ofFn f k)
  have hrec : spineWeight B defaultChild (n+1) t = spineWeight B defaultChild n t * A := by
    simp only [spineWeight,A,hpref]
    have he : (fun j : Fin (n+1) => f j) = Fin.snoc (fun j : Fin n => f j) (f n) := by
      simpa only [Fin.init_def,Fin.val_castSucc,Fin.val_last] using (Fin.snoc_init_self (fun j : Fin (n+1) => f j)).symm
    rw [he,addressWeight_tree_snoc]
  have hA0 : A ≠ 0 := by
    intro h
    have hi := hrec
    rw [h,mul_zero] at hi
    exact hpos (n+1) hi
  have hAfin : A ≠ ∞ := by
    intro h
    have hi := hrec
    rw [h,ENNReal.mul_top (hpos n)] at hi
    exact (hfin (n+1)).1 hi
  have hRr : (spineWeight B defaultChild n t).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos n,(hfin n).1⟩
  have hAr : A.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hA0,hAfin⟩
  change Real.log (spineWeight B defaultChild (n+1) t).toReal -
    Real.log (spineWeight B defaultChild n t).toReal = Real.log A.toReal
  rw [hrec,ENNReal.toReal_mul,Real.log_mul hRr hAr]
  ring

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
