/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Martingale
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.FiniteGeneration
public import BranchProc.MeasureTheory.Integral.Convergence.LowerApproximation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.ManyToOne
import BranchProc.MeasureTheory.Function.ConditionalExpectation.NonnegativeLimit

namespace BranchProc

/-!
# Identification of the generation martingale limit

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `ae_mass_le_limitProcess`: the native nonnegative frozen-mass martingale
  limit dominates the full line mass, without expected-mass preservation.
* `condExp_mass_le_truncatedMass`: for generation-observable random lines,
  `E[W_L | F_n] ≤ W_(L∧n)` without expected-mass preservation.
* `tendsto_eLpNorm_one_truncatedMass`: if `E W_L=1`, frozen real mass converges
  in `L¹` to `W_L`.
* `ae_limitProcess_eq_mass`: under the same assumption the native limit is `W_L`.
* `ae_tendsto_truncatedMass_of_mean_one` gives almost-sure convergence to that mass.
* `condExp_totalWeight_eq_generation_condExp` gives part (iii), with the
  canonical tree/path law map explicit.
* `truncatedMass_eq_condExp`: `W_(L∧n) = E[W_L | F_n]` almost surely.

These are Biggins–Kyprianou, *Measure change in multitype branching* (2004),
Lemma 14.3 and parts (i)–(ii), pp. 578–579, DOI 10.1239/aap/1086957585,
for general admissible local bias. Membership is generation-observable, which
supplies the native generation martingale; optionality is not separately needed.
Expected-mass preservation is an explicit extra premise for identification and
`L¹` convergence. `Limit.Convergence` separately treats arbitrary optional lines,
whose generation truncations need not be generation-adapted.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Filter _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
set_option backward.isDefEq.respectTransparency false

/-- The native generation-martingale limit dominates line mass even when
expected mass is lost; equality is not asserted under mere optionality. -/
theorem ae_mass_le_limitProcess
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    ∀ᵐ t ∂State.treeKernel Q (some s.1), (mass B L t).toReal ≤
      State.treeFiltration.limitProcess (truncatedMass B L)
        (State.treeKernel Q (some s.1)) t := by
  have hm := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => hL.measurableSet_mem ((), u))
  have hfin := ae_lt_top hm (ne_top_of_le_ne_top ENNReal.one_ne_top
    (lintegral_mass_le_one Q B hB s hL (fun u => hs ((), u))))
  filter_upwards [hfin, ae_tendsto_truncatedMass Q B hB s hL hs] with t ht hlim
  exact le_of_tendsto_of_tendsto (tendsto_sum_generation_toReal B L t ht.ne) hlim
    (Eventually.of_forall (fun n => le_add_of_nonneg_right ENNReal.toReal_nonneg))

/-- One-sided form of Biggins–Kyprianou (2004), Lemma 14.3(i), p. 579:
conditional Fatou gives the frozen-mass upper bound even when the
full line loses expected mass. Only generation-observable membership is used;
there is no mean-preservation or global UI assumption. -/
theorem condExp_mass_le_truncatedMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) (n : ℕ) :
    (State.treeKernel Q (some s.1))[(fun t => (mass B L t).toReal) |
      State.treeFiltration n] ≤ᵐ[State.treeKernel Q (some s.1)] fun t =>
      (mass B (fun t => RootIndexed.Line.truncate (L t) n) t).toReal := by
  let P := State.treeKernel Q (some s.1)
  let F := State.treeFiltration (ι := α) (S := S)
  let W := truncatedMass B L
  let Z := F.limitProcess W P
  have hm := martingale_truncatedMass Q B hB s hL hs
  have hpos (k : ℕ) : ∀ᵐ t ∂P, 0 ≤ W k t := ae_of_all _ fun t =>
    add_nonneg (sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
  have hnorm (k : ℕ) : eLpNorm (W k) 1 P ≤ 1 := by
    have he : (fun t => ‖W k t‖) = W k := funext fun t =>
      Real.norm_of_nonneg (add_nonneg (sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
        ENNReal.toReal_nonneg)
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.integrable k).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable k), he,
      integral_truncatedMass Q B hB s hL hs, ENNReal.ofReal_one]
  have hiZ : Integrable Z P := memLp_one_iff_integrable.mp
    (hm.submartingale.memLp_limitProcess
      (lt_of_le_of_lt (iSup_le hnorm) ENNReal.one_lt_top) one_ne_zero)
  have hcond : ∀ᵐ t ∂P, Tendsto (fun k => P[W k | F n] t) atTop (𝓝 (W n t)) := by
    have hall : ∀ᵐ t ∂P, ∀ k, n ≤ k → P[W k | F n] t = W n t := by
      apply ae_all_iff.mpr
      intro k
      by_cases hnk : n ≤ k
      · exact (hm.condExp_ae_eq hnk).mono (fun t ht _ => ht)
      · exact ae_of_all _ (fun _ h => (hnk h).elim)
    filter_upwards [hall] with t ht
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop n] with k hk
      exact (ht k hk).symm)
  have hbound : P[Z | F n] ≤ᵐ[P] W n := condExp_le_of_nonneg_tendsto
    (F.le n) hm.integrable hiZ hpos
    (ae_tendsto_truncatedMass Q B hB s hL hs)
    (fun _ => Eventually.of_forall (fun _ => le_rfl)) hcond
  have hMassM := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => hL.measurableSet_mem ((), u))
  have hMassI : Integrable (fun t => (mass B L t).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hMassM.aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (lintegral_mass_le_one Q B hB s hL (fun u => hs ((), u))))
  have hmass := condExp_mono (m := F n) hMassI hiZ
    (ae_mass_le_limitProcess Q B hB s hL hs)
  filter_upwards [hmass.trans hbound, ae_truncatedMass_eq Q B hB s L hL.isLine n]
    with t ht he
  exact ht.trans_eq he

/-- Expected-mass preservation identifies the `L¹` limit of a generation-
observable random line, using the same common-lower-approximation theorem as
arbitrary optional-line convergence. -/
theorem tendsto_eLpNorm_one_truncatedMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1) :
    Tendsto (fun n => eLpNorm (fun t => truncatedMass B L n t - (mass B L t).toReal)
      1 (State.treeKernel Q (some s.1))) atTop (𝓝 0) := by
  let P := State.treeKernel Q (some s.1)
  let A n t := ∑ k ∈ range n, (generationMass B L k t).toReal
  let Y t := (mass B L t).toReal
  have hmart := martingale_truncatedMass Q B hB s hL hs
  have hm := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => hL.measurableSet_mem ((), u))
  have hfin : ∀ᵐ t ∂P, mass B L t < ∞ := ae_lt_top hm (hmean.trans_ne ENNReal.one_ne_top)
  have hiY : Integrable Y P :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hmean.trans_ne ENNReal.one_ne_top)
  have hA n : AEStronglyMeasurable (A n) P := by
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_fun_sum _ (fun k _ => (measurable_generationMass B hB.measurableSet_domain hB.measurable_density
      (fun u => hL.measurableSet_mem ((), u)) k).ennreal_toReal)
  have hbelow n : ∀ᵐ t ∂P, 0 ≤ A n t ∧ A n t ≤ truncatedMass B L n t ∧ A n t ≤ Y t := by
    filter_upwards [hfin] with t ht
    exact ⟨sum_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      le_add_of_nonneg_right ENNReal.toReal_nonneg,
      sum_generation_toReal_le_mass B L t ht.ne n⟩
  have hlim : ∀ᵐ t ∂P, Tendsto (fun n => A n t) atTop (𝓝 (Y t)) :=
    hfin.mono fun t ht => tendsto_sum_generation_toReal B L t ht.ne
  have hi : (∫ t, Y t ∂P) = 1 := by
    rw [integral_toReal hm.aemeasurable hfin, hmean, ENNReal.toReal_one]
  apply tendsto_eLpNorm_one_of_lower_approximation (X := truncatedMass B L)
    (A := A) (Y := Y) hmart.integrable hiY hA hbelow hlim
  change Tendsto (fun n => ∫ t, truncatedMass B L n t ∂P) atTop (𝓝 (∫ t, Y t ∂P))
  have hI n : (∫ t, truncatedMass B L n t ∂P) = 1 :=
    integral_truncatedMass Q B hB s hL hs n
  simp only [hI, hi]
  exact tendsto_const_nhds

/-- The native generation limit equals full line mass almost surely when
expected mass is preserved. This also gives almost-sure convergence to that mass. -/
theorem ae_limitProcess_eq_mass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1) :
    State.treeFiltration.limitProcess (truncatedMass B L) (State.treeKernel Q (some s.1))
      =ᵐ[State.treeKernel Q (some s.1)] fun t => (mass B L t).toReal := by
  have hmart := martingale_truncatedMass Q B hB s hL hs
  have hmeas n := (hmart.integrable n).aestronglyMeasurable
  have hprob := tendstoInMeasure_of_tendsto_ae hmeas
    (ae_tendsto_truncatedMass Q B hB s hL hs)
  exact tendstoInMeasure_ae_unique hprob
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (tendsto_eLpNorm_one_truncatedMass Q B hB s hL hs hmean))

/-- Under preservation of expected mass the generation martingale converges
almost surely to the full mass on the same random line. -/
theorem ae_tendsto_truncatedMass_of_mean_one
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1) :
    ∀ᵐ t ∂State.treeKernel Q (some s.1),
      Tendsto (fun n => truncatedMass B L n t) atTop (𝓝 (mass B L t).toReal) := by
  filter_upwards [ae_tendsto_truncatedMass Q B hB s hL hs,
    ae_limitProcess_eq_mass Q B hB s hL hs hmean] with t ht he
  simpa only [he] using ht

/-- Biggins–Kyprianou (2004), Lemma 14.3(i): the frozen mass is the native
conditional expectation of full line mass in the generation filtration. -/
theorem truncatedMass_eq_condExp
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1) (n : ℕ) :
    truncatedMass B L n =ᵐ[State.treeKernel Q (some s.1)]
      (State.treeKernel Q (some s.1))[(fun t => (mass B L t).toReal) | State.treeFiltration n] := by
  have hm := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => hL.measurableSet_mem ((), u))
  exact (martingale_truncatedMass Q B hB s hL hs).eq_condExp_of_tendsto_eLpNorm
    (integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hmean.trans_ne ENNReal.one_ne_top))
    (tendsto_eLpNorm_one_truncatedMass Q B hB s hL hs hmean) n

/-- Biggins–Kyprianou (2004), Lemma 14.3(iii). Both conditional expectations
are evaluated on the same original generation path: the second is the canonical
tree conditional expectation read through its tree-law map. -/
theorem condExp_totalWeight_eq_generation_condExp
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance))
      (fun x => L (fun u => State.stateAt ((), u) x)))
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1) (n : ℕ) :
    (State.pathKernel Q (some s.1))[
      (fun x => (totalWeight B n (frestrictLe n x)).toReal) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)] fun x =>
      (State.treeKernel Q (some s.1))[(fun t => (mass B L t).toReal) |
        State.treeFiltration (S := S) (ι := α) n] (fun u => State.stateAt ((), u) x) := by
  have htree : Tree.IsRandomLine L := by
    have hc := hL.toIsRandomLine.comp
      (show Measurable (fun t : List α → Option S => fun n (p : Unit × (Fin n → α)) =>
        t (List.ofFn p.2)) from by fun_prop)
    change Tree.IsRandomLine (fun t : List α → Option S =>
      L (fun u => t (List.ofFn u.get))) at hc
    simpa only [List.ofFn_get] using hc
  have ht := (truncatedMass_eq_condExp Q B hB s htree hs hmean n).symm.trans
    (ae_truncatedMass_eq Q B hB s L htree.isLine n)
  have hmap : State.treeKernel Q (some s.1) =
      Measure.map (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
        fun u => x u.length ((), u.get)) (State.pathKernel Q (some s.1)) := by
    rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)]
  rw [hmap] at ht
  have hm : Measurable (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
      fun u => State.stateAt ((), u) x) := by
    simp only [State.stateAt]
    fun_prop
  filter_upwards [condExp_totalWeight Q B hB s hL n,
    ae_of_ae_map hm.aemeasurable ht] with x hx htx
  rw [← hmap] at htx
  exact hx.trans htx.symm


end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
