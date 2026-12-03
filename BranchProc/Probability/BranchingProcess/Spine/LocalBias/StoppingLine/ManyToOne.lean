/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.ManyToOne
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Observation

namespace BranchProc

/-!
# Many-to-one at generation-observable random lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `lintegral_linePayoff_eq` gives `E[∑_(u∈L) R_u g_u] =
  E_bias[∑_(u∈L∩spine) g_u]` for nonnegative finite-history payoffs;
  even this formula does not require an antichain.
* `lintegral_mass_eq` proves `E[W_L] = P_spine(spineHit L)` for a
  generation-observable random line; optionality is not assumed.
* `lintegral_mass_le_one` gives `E[W_L] ≤ 1`.
* `lintegral_mass_eq_one_iff` characterizes preservation of expectation
  by almost-sure spine entrance: `E[W_L] = 1 ↔ P_spine(spineHit L) = 1`.

The original process has any measurable state space and countable child slots.
Local densities may depend on the parent and entire child family. Their
measurability, normalization and eligible-child support are the existing
`LocalBias.IsAdmissible` conditions; the root is eligible. No harmonic function
is required. Products retain the existing ancestral eligibility guard.
Line-mass corollaries require only a random antichain and generation-observable
membership. Optionality relative to a separately supplied line past is unnecessary. No bounded depth, path coverage, moment or uniform-integrability
assumption is imposed.

This generalizes Lemma 14.1 of J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*
(2004), §14, Lemma 14.1, pp. 577–578, DOI 10.1239/aap/1086957585.
The line formulas specialize `LocalBias.lintegral_adaptedPayoff_eq`; they do not
maintain a second fixed-address density proof. The same canonical original and distinguished trees are used.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S]

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- Generation-by-generation many-to-one, with a payoff known at each node's
whole generation (Biggins–Kyprianou (2004), proof of Lemma 14.1). -/
theorem lintegral_linePayoff_eq
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t})
    (g : (u : List ι) →
      (Π k : Finset.Iic u.length, (Unit × (Fin k.1 → ι)) → Option S) → ℝ≥0∞)
    (hg : ∀ u, Measurable (g u)) :
    (∫⁻ t, ∑' u : List ι, if ((), u) ∈ L t then
      addressWeight bias u.length u.get (State.treeHistory u.length t) *
        g u (State.treeHistory u.length t) else 0 ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, ∑' u : List ι,
      if ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) ∧
        (t u).any Sum.isRight = true then g u (untypedHistory Subtype.val u.length t) else 0
      ∂treeKernel Q bias hbias (some (Sum.inr s)) := by
  let F (u : List ι) (t : List ι → Option S) :=
    if ((), u) ∈ L t then g u (State.treeHistory u.length t) else 0
  have hF (u : List ι) : Measurable[State.treeFiltration u.length] (F u) :=
    ((hg u).comp (Measurable.of_comap_le le_rfl)).ite (hsimple u) measurable_const
  have hi := lintegral_adaptedPayoff_eq Q bias hbias s F hF
  refine (lintegral_congr fun t => ?_).trans (hi.trans (lintegral_congr fun t => ?_))
  · apply tsum_congr
    intro u
    by_cases ht : ((), u) ∈ L t <;> simp [F, ht]
  · apply tsum_congr
    intro u
    by_cases ht : ((), u) ∈ L (fun v => (t v).map (Sum.elim id Subtype.val)) <;>
      by_cases htag : (t u).any Sum.isRight = true <;> simp [F, ht, htag]; rfl

/-- Biggins–Kyprianou (2004), Lemma 14.1: the expected normalized line mass
is the probability that the same canonical distinguished ray meets the line. -/
theorem lintegral_mass_eq
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass bias L t ∂State.treeKernel Q (some s.1)) =
      (treeKernel Q bias hbias (some (Sum.inr s))) (spineHit L) := by
  have hi := lintegral_linePayoff_eq Q bias hbias s hsimple
    (fun _ _ => 1) (fun _ => measurable_const)
  simp only [mul_one] at hi
  change (∫⁻ t, mass bias L t ∂State.treeKernel Q (some s.1)) = _ at hi
  refine hi.trans ?_
  rw [← lintegral_indicator_one (measurableSet_spineHit (fun u => hL.measurableSet_mem ((), u)))]
  apply lintegral_congr_ae
  filter_upwards [ae_treeKernel_unique_spine Q bias hbias s] with t ht
  exact tsum_spineHit_indicator hL.isLine t ⟨ht.choose, ht.choose_spec.1.2⟩

/-- A generation-observable random line has normalized expected mass at most one. -/
theorem lintegral_mass_le_one
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass bias L t ∂State.treeKernel Q (some s.1)) ≤ 1 := by
  rw [lintegral_mass_eq Q bias hbias s hL hsimple]
  exact prob_le_one

/-- Expected line mass is preserved exactly when the distinguished ray hits
almost surely (Biggins–Kyprianou (2004), Lemma 14.1). -/
theorem lintegral_mass_eq_one_iff
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (bias : LocalBias S ι) (hbias : bias.IsAdmissible Q)
    (s : bias.domain)
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass bias L t ∂State.treeKernel Q (some s.1)) = 1 ↔
      (treeKernel Q bias hbias (some (Sum.inr s))) (spineHit L) = 1 := by
  rw [lintegral_mass_eq Q bias hbias s hL hsimple]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
