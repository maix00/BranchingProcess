/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Limit
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Concatenation

namespace BranchProc

/-!
# Growth of selected address weights forces a zero original density limit

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_addressWeight_limsup_top`:
  if weights at any selected addresses have infinite limsup under the actual
  biased tagged-tree law, total generation density has zero limit under the
  original law. The address selection need not be measurable or define a ray.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_familyWeight_limsup_top`
  applies the same criterion to the full weighted offspring of selected parents.

This is the domination and change-of-measure implication used in Russell Lyons,
*A Simple Path to Biggins' Martingale Convergence for Branching Random Walk*
(1997), (5), (7), p. 4, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. It uses the existing biased-tree
marginal and native RN singularity result, with no new law or UI premise.
Drift/oscillation hypotheses which imply the address-growth premise are separate.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.Filter _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
set_option backward.isDefEq.respectTransparency false

private lemma zero_of_biased_top
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    (htop : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      limsup (fun n => totalWeight B n (State.treeHistory n
        (fun a => (t a).map (Sum.elim id Subtype.val)))) atTop = ∞) :
    (fun t => limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop)
      =ᵐ[State.treeKernel Q (some s.1)] 0 := by
  let erase (t : List α → Option (S ⊕ B.domain)) :=
    fun a => (t a).map (Sum.elim (id : S → S) (Subtype.val : B.domain → S))
  have hm : Measurable erase :=
    Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hW n : Measurable (fun t : List α → Option S =>
      totalWeight B n (State.treeHistory n t)) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hE : MeasurableSet {t : List α → Option S |
      limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop = ∞} :=
    (Measurable.limsup hW) (measurableSet_singleton ∞)
  have hmap : ∀ᵐ t ∂(treeKernel Q B hB (some (Sum.inr s))).map erase,
      limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop = ∞ :=
    (ae_map_iff hm.aemeasurable hE).mpr htop
  exact (mutuallySingular_iff_limsup_totalWeight_eq_zero Q B hB s).mp
    ((mutuallySingular_iff_limsup_totalWeight_eq_top Q B hB s).mpr hmap)

/-- Any selected address weights diverging in limsup under the actual biased
law force singularity of its marginal and a zero original density limit.
The actual spine prefixes are an instance; no measurability of the selection
is needed for this domination implication. -/
theorem ae_limsup_totalWeight_eq_zero_of_addressWeight_limsup_top
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    (z : (n : ℕ) → (List α → Option (S ⊕ B.domain)) → Fin n → α)
    (hgrowth : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      limsup (fun n => addressWeight B n (z n t) (State.treeHistory n
        (fun a => (t a).map (Sum.elim id Subtype.val)))) atTop = ∞) :
    (fun t => limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop)
      =ᵐ[State.treeKernel Q (some s.1)] 0 := by
  apply zero_of_biased_top Q B hB s
  filter_upwards [hgrowth] with t ht
  apply top_unique
  rw [← ht]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    le_tsum (fun a => addressWeight B n a (State.treeHistory n
      (fun a => (t a).map (Sum.elim id Subtype.val)))) (z n t))

/-- The weighted entire offspring family at selected parents is also a valid
lower bound. This is Lyons (1997), (7), including the infinite-log-moment route;
no assumption about which child is selected inside the family is needed. -/
theorem ae_limsup_totalWeight_eq_zero_of_familyWeight_limsup_top
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    (z : (n : ℕ) → (List α → Option (S ⊕ B.domain)) → Fin n → α)
    (hgrowth : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      let e := fun a => (t a).map (Sum.elim id Subtype.val)
      limsup (fun n => addressWeight B n (z n t) (State.treeHistory n e) *
        ∑' i, stepWeight B (e (List.ofFn (z n t)))
          (fun j => e (List.ofFn (z n t) ++ [j])) i) atTop = ∞) :
    (fun t => limsup (fun n => totalWeight B n (State.treeHistory n t)) atTop)
      =ᵐ[State.treeKernel Q (some s.1)] 0 := by
  apply zero_of_biased_top Q B hB s
  filter_upwards [hgrowth] with t ht
  let e := fun a => (t a).map (Sum.elim (id : S → S) Subtype.val)
  have hi := limsup_le_limsup (f := atTop) (Eventually.of_forall fun n =>
    addressWeight_mul_tsum_stepWeight_le_totalWeight B e n (z n t))
  have hshift := (tendsto_add_atTop_nat 1).limsup_comp_le_limsup
    (u := fun n => totalWeight B n (State.treeHistory n e))
  apply top_unique
  rw [← ht]
  exact hi.trans hshift

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
