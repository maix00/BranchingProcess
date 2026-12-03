/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Complement
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Observation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass

namespace BranchProc

/-!
# Compensation and spine entrance at arbitrary optional lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `lintegral_optionalLinePayoff_eq` proves compensation for any nonnegative
  stopped-observable payoff on an arbitrary optional line. Membership and the
  payoff may observe complete complementary branches, not just one generation.
* `lintegral_optionalMass_eq` identifies the expected existing line mass with
  the probability that the actual distinguished ray enters that line.
* `lintegral_optionalMass_le_one` bounds that expected mass by one.
* `lintegral_optionalMass_eq_one_iff` characterizes expectation preservation
  by almost-sure entrance of the distinguished ray.

The ordinary state kernel is arbitrary and the local bias need only satisfy
its existing admissibility conditions. The root is eligible, child slots are
countable, and states have an arbitrary measurable space. No simplicity,
finite cut, bounded depth, coverage, moment or uniform integrability is assumed.
The probability laws, ancestral weights and entrance event are unchanged.

This proves the optional-line extension of Biggins and Kyprianou,
*Measure change in multitype branching* (2004), Lemma 14.1, pp. 577–578,
DOI 10.1239/aap/1086957585. The fixed-address outside density and general
stopped-information localization supply the entire probabilistic argument.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]

local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance

set_option backward.isDefEq.respectTransparency false

/-- Arbitrary optional-line many-to-one, including full stopped-information
payoffs; there is no generation-observability premise. -/
theorem lintegral_optionalLinePayoff_eq
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation) L)
    (F : List α → (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℝ≥0∞)
    (hF : ∀ u, Measurable[hL.measurableSpace] (F u)) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, ∑' u : List α, if ((), u) ∈ L x then
      addressWeight B u.length u.get (frestrictLe u.length x) * F u x else 0
      ∂State.pathKernel Q (some s.1)) =
    ∫⁻ x, ∑' u : List α,
      if ((), u) ∈ L (fun k p => (x k p).map (Sum.elim id Subtype.val)) ∧
        (State.stateAt ((), u) x).any Sum.isRight = true then
        F u (fun k p => (x k p).map (Sum.elim id Subtype.val)) else 0
      ∂State.pathKernel (reproductionKernel Q B) (some (Sum.inr s)) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let C (u : List α) (x : (Π k : ℕ, (Unit × (Fin k → α)) → Option S)) := if ((), u) ∈ L x then F u x else 0
  have hC (u : List α) : Measurable[Tree.linePast initialInformation
      reproductionInformation {((), u)}] (C u) := by
    simpa only [C, Set.singleton_subset_iff] using hL.measurable_censored_subset
      (fun _ _ hp => Tree.linePast_mono _ _ hp)
      IsAntichain.singleton (Set.countable_singleton _) (hF u) 0
  have hCm (u : List α) : Measurable (C u) :=
    (hC u).mono (Tree.linePast_le _ _ State.rootStates_measurable.comap_le
      (fun v => (State.offspringStates_measurable v).comap_le) _) le_rfl
  have he : Measurable (fun x : (Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) =>
      fun k p => (x k p).map (Sum.elim id Subtype.val)) := by
    have ho := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : B.domain → S)))
    fun_prop
  have htagOption : Measurable (fun o : Option (S ⊕ B.domain) => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  have htag (u : List α) : Measurable (fun x : (Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) =>
      (State.stateAt ((), u) x).any Sum.isRight) :=
    htagOption.comp (State.stateAt_measurable _)
  have hleft (u : List α) : Measurable (fun x =>
      addressWeight B u.length u.get (frestrictLe u.length x) * C u x) :=
    ((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density _ _).comp
      (measurable_frestrictLe _)).mul (hCm u)
  have hright (u : List α) : Measurable (fun x : (Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) =>
      if (State.stateAt ((), u) x).any Sum.isRight = true then
        C u (fun k p => (x k p).map (Sum.elim id Subtype.val)) else 0) :=
    ((hCm u).comp he).ite ((measurableSet_singleton true).preimage (htag u)) measurable_const
  have hi (u : List α) := lintegral_fixedAddress_outside Q B hB s u.length u.get (C u)
    (by rw [List.ofFn_get]; exact hC u)
  have hiSum : (∫⁻ x, ∑' u : List α,
      addressWeight B u.length u.get (frestrictLe u.length x) * C u x
      ∂State.pathKernel Q (some s.1)) =
    ∫⁻ x, ∑' u : List α, if (State.stateAt ((), u) x).any Sum.isRight = true then
      C u (fun k p => (x k p).map (Sum.elim id Subtype.val)) else 0
      ∂State.pathKernel (reproductionKernel Q B) (some (Sum.inr s)) := by
    rw [lintegral_tsum (fun u => (hleft u).aemeasurable),
      lintegral_tsum (fun u => (hright u).aemeasurable)]
    exact tsum_congr fun u => (hi u).symm
  convert hiSum using 1
  · congr 1
    funext x
    apply tsum_congr
    intro u
    by_cases hu : ((), u) ∈ L x <;> simp [C, hu]
  · congr 1
    funext x
    apply tsum_congr
    intro u
    by_cases hu : ((), u) ∈ L (fun k p => (x k p).map (Sum.elim id Subtype.val)) <;>
      by_cases ht : (State.stateAt ((), u) x).any Sum.isRight = true <;> simp [C, hu, ht]

/-- Expected line mass equals actual spine-entrance probability for any optional
line in the canonical original tree, including non-simple optional lines. -/
theorem lintegral_optionalMass_eq
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) :
    (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) =
      (treeKernel Q B hB (some (Sum.inr s))) (spineHit L) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have hi := lintegral_optionalLinePayoff_eq Q B hB s hL (fun _ _ => 1)
    (fun _ => measurable_const)
  have hread (x : (Π k : ℕ, (Unit × (Fin k → α)) → Option S)) (n : ℕ) :
      State.treeHistory n (fun u => State.stateAt ((), u) x) = frestrictLe n x := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  have hmass (x : (Π k : ℕ, (Unit × (Fin k → α)) → Option S)) : mass B L (fun u => State.stateAt ((), u) x) =
      ∑' u : List α, if ((), u) ∈ L (fun u => State.stateAt ((), u) x) then
        addressWeight B u.length u.get (frestrictLe u.length x) else 0 := by
    simp only [mass, hread]
  have htag : Measurable (fun o : Option (S ⊕ B.domain) => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  have he : Measurable (fun x : (Π k : ℕ, (Unit × (Fin k → α)) → Option (S ⊕ B.domain)) =>
      fun k p => (x k p).map (Sum.elim id Subtype.val)) := by
    have ho := measurable_option_map (measurable_id.sumElim
      (measurable_subtype_coe : Measurable (Subtype.val : B.domain → S)))
    fun_prop
  have hmem (u : List α) : MeasurableSet {x : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) |
      ((), u) ∈ L (fun u => State.stateAt ((), u) x)} :=
    hL.toIsRandomLine.measurableSet_mem _
  have hsum : Measurable (fun t : List α → Option (S ⊕ B.domain) =>
      ∑' u : List α, if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (t u).any Sum.isRight = true then (1 : ℝ≥0∞) else 0) := by
    apply Measurable.tsum
    intro u
    have hh := (hmem u).preimage (show Measurable
      (fun t : List α → Option (S ⊕ B.domain) =>
        fun n p => (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) from by
          have ho := measurable_option_map (measurable_id.sumElim
            (measurable_subtype_coe : Measurable (Subtype.val : B.domain → S)))
          fun_prop)
    change MeasurableSet {t : List α → Option (S ⊕ B.domain) |
      ((), u) ∈ L (fun v => ((t (List.ofFn v.get))).map (Sum.elim id Subtype.val))} at hh
    simp only [List.ofFn_get] at hh
    exact measurable_const.ite (hh.inter
      ((measurableSet_singleton true).preimage (htag.comp (measurable_pi_apply u)))) measurable_const
  have hm : Measurable (mass B L) := by
    apply measurable_mass B hB.measurableSet_domain hB.measurable_density
    intro u
    have hh := (hmem u).preimage (show Measurable
      (fun t : List α → Option S => fun n p => t (List.ofFn p.2)) from by fun_prop)
    change MeasurableSet {t : List α → Option S | ((), u) ∈ L (fun v => t (List.ofFn v.get))} at hh
    simpa only [List.ofFn_get] using hh
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop), lintegral_map hm (by fun_prop)]
  simp only [mul_one] at hi
  change (∫⁻ x, mass B L (fun u => State.stateAt ((), u) x)
    ∂State.pathKernel Q (some s.1)) = _
  simp only [hmass]
  refine hi.trans ?_
  have hmHit := measurableSet_spineHit (bias := B) (fun u => by
    have hh := (hmem u).preimage (show Measurable
      (fun t : List α → Option S => fun n p => t (List.ofFn p.2)) from by fun_prop)
    change MeasurableSet {t : List α → Option S | ((), u) ∈ L (fun v => t (List.ofFn v.get))} at hh
    simpa only [List.ofFn_get] using hh)
  rw [← lintegral_indicator_one hmHit]
  have heq : (∫⁻ t, ∑' u : List α,
      if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (t u).any Sum.isRight = true then (1 : ℝ≥0∞) else 0
      ∂treeKernel Q B hB (some (Sum.inr s))) =
      ∫⁻ x, ∑' u : List α,
        if ((), u) ∈ L (fun u => State.stateAt ((), u)
            (fun k p => (x k p).map (Sum.elim id Subtype.val))) ∧
          (State.stateAt ((), u) x).any Sum.isRight = true then (1 : ℝ≥0∞) else 0
        ∂State.pathKernel (reproductionKernel Q B) (some (Sum.inr s)) := by
    rw [treeKernel, State.treeKernel, Kernel.map_apply _ (by fun_prop),
      lintegral_map hsum (by fun_prop)]
    rfl
  refine heq.symm.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
  have hl : ∀ t, RootIndexed.IsLine (L t) := fun t => by
    have hh := hL.isLine (fun n p => t (List.ofFn p.2))
    change RootIndexed.IsLine (L (fun v => t (List.ofFn v.get))) at hh
    simpa only [List.ofFn_get] using hh
  exact tsum_spineHit_indicator hl t ⟨ht.choose, ht.choose_spec.1.2⟩

/-- Arbitrary optional-line mass is a subprobability mass in expectation. -/
theorem lintegral_optionalMass_le_one
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) :
    (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) ≤ 1 := by
  rw [lintegral_optionalMass_eq Q B hB s hL]
  exact prob_le_one

/-- Preservation of expected optional-line mass is equivalent to almost-sure
entrance of the same distinguished ray. -/
theorem lintegral_optionalMass_eq_one_iff
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => State.stateAt ((), u) x))) :
    (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1 ↔
      (treeKernel Q B hB (some (Sum.inr s))) (spineHit L) = 1 := by
  rw [lintegral_optionalMass_eq Q B hB s hL]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
