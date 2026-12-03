/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Conditional
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import all BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Lemmas.Truncation

namespace BranchProc

/-!
# Finite-generation total density conditioned at an arbitrary optional line

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `measurable_unexitedMass` proves that the original generation weight on
  paths with no strict ancestor on `L` is observable in `F_L`.
* `condExp_totalWeight` gives the Bochner version with integrability derived from normalization.
* `lintegral_truncateMass` proves `E[W_(L∧n)] = 1` for every optional line.
* `condLExp_totalWeight` proves `E_Q[W_n | F_L] = W_(L∧n)` almost surely,
  using the existing combinatorial generation truncation and existing line mass.

The line is any optional line, including empty and non-exhaustive lines and
lines whose membership reads later complementary branches. Local family biases
have exactly their existing admissibility assumptions; the root is eligible.
States are arbitrary measurable types and child slots are countable with
measurable singletons. No generation observability, coverage, bounded cut,
harmonic function, higher moment or uniform integrability is required.

This generalizes Biggins–Kyprianou, *Measure change in multitype branching*
(2004), §14, Lemma 14.2, p. 578, DOI 10.1239/aap/1086957585.
The proof partitions the actual finite-generation total into continuations at
`L` before `n` and the observable unexited remainder. It applies the existing
arbitrary-optional-line strong branching normalization. Generation truncations
of `L` are not assumed optional, and no generation-martingale assertion for an
arbitrary optional line is inferred.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance

set_option backward.isDefEq.respectTransparency false

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Unexited generation mass is observable at an arbitrary optional cut, even
when its truncation at that generation is not an optional line. -/
theorem measurable_unexitedMass
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) (n : ℕ) :
    Measurable[hL.measurableSpace] (fun x =>
      unexitedMass B L n (fun u => State.stateAt ((), u) x)) := by
  have hterm (z : Fin n → α) : Measurable[hL.measurableSpace]
      (fun x => if ∀ k < n, ((), (List.ofFn z).take k) ∉ L (fun u => State.stateAt ((), u) x)
        then addressWeight B n z (fun k p => x k.1 ((), p.2)) else 0) := by
    have hm := hL.measurable_censored_no_strict_ancestor initialInformation
      reproductionInformation State.rootStates_measurable.comap_le
      (fun u => (State.offspringStates_measurable u).comap_le)
      ((), List.ofFn z) _ (measurable_addressWeight_ancestralPast B hD hr () n z) 0
    simpa only [List.length_ofFn] using hm
  have hread (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :
      State.treeHistory n (fun u => State.stateAt ((), u) x) =
        (fun k p => x k.1 ((), p.2)) := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  simp only [unexitedMass, hread]
  let : MeasurableSpace (Π k : ℕ, (Unit × (Fin k → α)) → Option S) := hL.measurableSpace
  exact Measurable.tsum hterm

/-- Biggins–Kyprianou (2004), Lemma 14.2, for arbitrary normalized local
family bias and any optional line: the finite-generation density conditioned
on its stopped information is exactly the mass at the generation-truncated cut. -/
theorem condLExp_totalWeight
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) (n : ℕ) :
    (State.pathKernel Q (some s.1))⁻[
      (fun x => totalWeight B n (frestrictLe n x)) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)] fun x =>
      mass B (fun t => RootIndexed.Line.truncate (L t) n)
        (fun u => State.stateAt ((), u) x) := by
  let P := State.pathKernel Q (some s.1)
  let tree (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :=
    fun u => State.stateAt ((), u) x
  have hread (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) (m : ℕ) :
      State.treeHistory m (tree x) = frestrictLe m x := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  let X (u : List α) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) : ℝ≥0∞ :=
    if ((), u) ∈ L (tree x) ∧ u.length < n then
      addressWeight B u.length u.get (frestrictLe u.length x) *
        totalWeight B (n-u.length)
          (State.treeHistory (n-u.length) (State.descendantTree ((), u) x)) else 0
  let C (u : List α) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) : ℝ≥0∞ :=
    if ((), u) ∈ L (tree x) ∧ u.length < n then
      addressWeight B u.length u.get (frestrictLe u.length x) else 0
  let U (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) := unexitedMass B L n (tree x)
  have hU : Measurable[hL.measurableSpace] U :=
    measurable_unexitedMass B hB.measurableSet_domain hB.measurable_density hL n
  have hW (m : ℕ) : Measurable (fun t : List α → Option S =>
      totalWeight B m (State.treeHistory m t)) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density m).comp
      (State.measurable_treeHistory m)
  have hm (u : List α) : Measurable (X u) := by
    have hmem := hL.toIsRandomLine.measurableSet_mem ((), u)
    have hcond : MeasurableSet {x | ((), u) ∈ L (tree x) ∧ u.length < n} := by
      by_cases hu : u.length < n
      · simpa only [tree, hu, and_true] using hmem
      · simp only [hu, and_false, Set.ofPred_false]
        exact MeasurableSet.empty
    exact (((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density _ _).comp
      (measurable_frestrictLe _)).mul
      ((hW _).comp (State.descendantTree_measurable ((), u)))).ite hcond measurable_const
  have hc (u : List α) : P⁻[X u | hL.measurableSpace] =ᵐ[P] C u := by
    by_cases hu : u.length < n
    · have hi := condLExp_addressContinuation Q B hB s hL u.length u.get
        (fun _ => n-u.length) measurable_const
      simp only [List.ofFn_get] at hi
      convert hi using 1
      · congr 1
        funext x
        simp only [X, hu, and_true, Set.indicator, Set.mem_ofPred_eq, tree]
        rfl
      · funext x
        simp only [C, hu, and_true, tree]
        rfl
    · have hX : X u = 0 := by funext x; simp [X, hu]
      have hC : C u = 0 := by funext x; simp [C, hu]
      rw [hX, hC, condLExp_zero]
  have hsum : P⁻[(fun x => ∑' u, X u x) | hL.measurableSpace]
      =ᵐ[P] fun x => ∑' u, C u x := by
    have hi := condLExp_tsum (P := P) hL.measurableSpace (fun u => (hm u).aemeasurable)
    have hsum : (∑' u, X u) = (fun x => ∑' u, X u x) :=
      funext (fun _ => ENNReal.tsum_apply)
    rw [← hsum]
    refine hi.trans ?_
    filter_upwards [ae_all_iff.mpr hc] with x hx
    rw [ENNReal.tsum_apply]
    exact tsum_congr fun u => hx u
  have hdecomp : (fun x => totalWeight B n (frestrictLe n x)) =
      (fun x => ∑' u, X u x) + U := by
    funext x
    have hi := totalWeight_eq_lineContinuations_add_unexited B n (tree x) (L (tree x)) (hL.isLine x)
    simp only [hread] at hi
    exact hi
  change P⁻[(fun x => totalWeight B n (frestrictLe n x)) | hL.measurableSpace] =ᵐ[P] _
  rw [hdecomp]
  have hXm : Measurable (fun x => ∑' u : List α, X u x) := Measurable.tsum hm
  have ha := condLExp_add_left (P := P) (mΩ := hL.measurableSpace) U
    hXm.aemeasurable
  have hu := condLExp_eq_self hL.measurableSpace_le P hU
  refine ha.trans ?_
  filter_upwards [hsum] with x hx
  rw [Pi.add_apply, hx, hu]
  simpa only [hread, C, U] using
    (mass_truncate_eq_lowMass_add_unexited B L (tree x) (hL.isLine x) n).symm

/-- Finite-generation mass at any optional cut has expectation one, even
though the generation truncation of that cut need not itself be optional. -/
theorem lintegral_truncateMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) (n : ℕ) :
    (∫⁻ x, mass B (fun t => RootIndexed.Line.truncate (L t) n)
      (fun u => State.stateAt ((), u) x) ∂State.pathKernel Q (some s.1)) = 1 := by
  have hm := (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
    (State.measurable_treeHistory n)
  simp only [Function.comp_def] at hm
  have hi := lintegral_totalWeight Q B hB s n
  change (∫⁻ t, totalWeight B n (State.treeHistory n t)
    ∂State.treeKernel Q (some s.1)) = 1 at hi
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop), lintegral_map hm (by fun_prop)] at hi
  have hr (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :
      State.treeHistory n (fun u => State.stateAt ((), u) x) = frestrictLe n x := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  change (∫⁻ x, totalWeight B n
    (State.treeHistory n (fun u => State.stateAt ((), u) x))
    ∂State.pathKernel Q (some s.1)) = 1 at hi
  simp only [hr] at hi
  rw [← lintegral_congr_ae (condLExp_totalWeight Q B hB s hL n),
    lintegral_condLExp hL.measurableSpace_le]
  exact hi


/-- The Bochner conditional-expectation form of the same finite-generation
identity. Integrability follows from admissibility, rather than an extra moment. -/
theorem condExp_totalWeight
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) (n : ℕ) :
    (State.pathKernel Q (some s.1))[
      (fun x => (totalWeight B n (frestrictLe n x)).toReal) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)] fun x =>
      (mass B (fun t => RootIndexed.Line.truncate (L t) n)
        (fun u => State.stateAt ((), u) x)).toReal := by
  let P := State.pathKernel Q (some s.1)
  let W (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :=
    totalWeight B n (frestrictLe n x)
  have hc := condLExp_totalWeight Q B hB s hL n
  have hi : (∫⁻ x, W x ∂P) = 1 :=
    (lintegral_condLExp hL.measurableSpace_le P W).symm.trans
      ((lintegral_congr_ae hc).trans (lintegral_truncateMass Q B hB s hL n))
  have hm : Measurable W :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (measurable_frestrictLe n)
  refine (toReal_condLExp hL.measurableSpace hm.aemeasurable
    (hi.trans_ne ENNReal.one_ne_top)).symm.trans ?_
  exact hc.mono fun _ h => congrArg ENNReal.toReal h


end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
