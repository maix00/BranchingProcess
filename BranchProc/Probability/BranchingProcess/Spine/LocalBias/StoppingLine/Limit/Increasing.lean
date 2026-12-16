/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Dissection
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Generation
public import BranchProc.MeasureTheory.Function.ConditionalExpectation.Interchange
import BranchProc.MeasureTheory.Function.ConditionalExpectation.Map

namespace BranchProc

/-!
# Increasing optional lines and the ordinary generation limit

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_eq_limits_of_truncateMass_tendsto`
  identifies a line-mass limit with the generation-mass limit when each line is
  simple, has expected mass one, and its cut mass approximates each fixed
  generation. Global uniform integrability is not assumed.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_mass_zero_of_truncateMass_tendsto`:
  increasing simple optional lines with fixed-generation cut approximation
  have mass tending to zero whenever the ordinary generation mass does,
  even without expected-mass preservation.

This is Biggins–Kyprianou, *Measure change in multitype branching* (2004),
Theorem 6.1, proof §14.2, p. 579, DOI 10.1239/aap/1086957585. Both laws use the
existing canonical state process. The fixed-generation approximation is explicit;
ancestral increase alone does not imply it. The ordinary and line limits are
specified by a.s. convergence, so the result does not depend on representatives.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Filter _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x
local notation "F" => Filtration.piLE (X := fun k : ℕ => (Unit × (Fin k → α)) → Option S)
set_option backward.isDefEq.respectTransparency false

omit [MeasurableSpace S] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma read_history (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) (n : ℕ) :
    State.treeHistory n (readTree x) = frestrictLe n x := by
  funext k p
  exact State.stateAt_ofFn x k.1 p

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma history_comap (n : ℕ) :
    (State.treeFiltration (S := S) (ι := α) n).comap readTree = F n := by
  rw [State.treeFiltration_apply, MeasurableSpace.comap_comp,
    Filtration.piLE_eq_comap_frestrictLe]
  congr 1
  funext x
  exact read_history x n

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma all_history : (⨆ n, F n) =
    (inferInstance : MeasurableSpace (Π k : ℕ, (Unit × (Fin k → α)) → Option S)) := by
  apply le_antisymm (iSup_le fun n => (F).le n)
  have hm : Measurable[⨆ n, F n]
      (id : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) →
        (Π k : ℕ, (Unit × (Fin k → α)) → Option S)) := by
    refine @measurable_pi_iff _ _ _ (⨆ n, F n) _ _ |>.mpr ?_
    intro n
    have hr : Measurable[F n] (frestrictLe n) := by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      exact Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply (⟨n, mem_Iic.mpr le_rfl⟩ : Iic n)).comp hr).mono
      (le_iSup _ n) le_rfl
  simpa only [MeasurableSpace.comap_id] using hm.comap_le

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma randomLine_of_optional
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) : Tree.IsRandomLine L := by
  have hc := hL.toIsRandomLine.comp
    (show Measurable (fun t : List α → Option S => fun n (p : Unit × (Fin n → α)) =>
      t (List.ofFn p.2)) from by fun_prop)
  change Tree.IsRandomLine (fun t : List α → Option S => L (fun z => t (List.ofFn z.get))) at hc
  simpa only [List.ofFn_get] using hc

private lemma limit_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {u : Ω → ℝ}
    (hi : ∀ n, Integrable (X n) P)
    (hb : ∀ n, eLpNorm (X n) 1 P ≤ 1)
    (ht : ∀ᵐ x ∂P, Tendsto (fun n => X n x) atTop (𝓝 (u x))) : Integrable u P := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) ht
  apply memLp_one_iff_integrable.mp
  rw [memLp_iff_eLpNorm_of_pos (by simp)]
  exact lt_of_le_of_lt
    (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
      (fun n => (hi n).aestronglyMeasurable) hm ht) ENNReal.one_lt_top

/-- Biggins–Kyprianou (2004), Theorem 6.1, for general admissible local bias.
Simple optionality, mean preservation and fixed-generation approximation are
separate hypotheses. Integrability of the two a.s. limits is derived, not
assumed; neither approximating sequence needs global UI. -/
theorem ae_eq_limits_of_truncateMass_tendsto
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L j (readTree x)))
    (hs : ∀ j (u : Unit × List α),
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L j t})
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hmean : ∀ j, (∫⁻ t, mass B (L j) t ∂State.treeKernel Q (some s.1)) = 1)
    (happrox : ∀ n, ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => (mass B (fun t => RootIndexed.Line.truncate (L j t) n)
        (readTree x)).toReal) atTop (𝓝 (totalWeight B n (frestrictLe n x)).toReal))
    {u v : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℝ}
    (hu : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun n => (totalWeight B n (frestrictLe n x)).toReal) atTop (𝓝 (u x)))
    (hv : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun j => (mass B (L j) (readTree x)).toReal) atTop (𝓝 (v x))) :
    u =ᵐ[State.pathKernel Q (some s.1)] v := by
  let P := State.pathKernel Q (some s.1)
  let G := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
  let X (n : ℕ) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) := (totalWeight B n (frestrictLe n x)).toReal
  let Z (j : ℕ) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) := (mass B (L j) (readTree x)).toReal
  have hread : Measurable readTree := by
    simp only [State.stateAt]
    fun_prop
  have hmap : State.treeKernel Q (some s.1) = Measure.map readTree P := by
    rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)]
    rfl
  have hrandom j : Tree.IsRandomLine (L j) := randomLine_of_optional (hL j)
  have hmass j := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun z => (hrandom j).measurableSet_mem ((), z))
  have hmeanP j : (∫⁻ x, mass B (L j) (readTree x) ∂P) = 1 := by
    have hi := hmean j
    rw [hmap, lintegral_map (hmass j) hread] at hi
    exact hi
  have hZ := martingale_optionalMass Q B hB s hL hmono hmeanP
  have hXm n : Measurable (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S => totalWeight B n (frestrictLe n x)) := by
    have hm := ((measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (State.measurable_treeHistory n)).comp hread
    simpa only [Function.comp_def, read_history] using hm
  have hXi n : (∫⁻ x, totalWeight B n (frestrictLe n x) ∂P) = 1 := by
    have hi := lintegral_totalWeight Q B hB s n
    change (∫⁻ t, totalWeight B n (State.treeHistory n t)
      ∂State.treeKernel Q (some s.1)) = 1 at hi
    have hWm : Measurable (fun t : List α → Option S =>
        totalWeight B n (State.treeHistory n t)) :=
      (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
        (State.measurable_treeHistory n)
    rw [hmap, lintegral_map hWm hread] at hi
    simpa only [read_history] using hi
  have hIX n : Integrable (X n) P := integrable_toReal_of_lintegral_ne_top
    (hXm n).aemeasurable ((hXi n).trans_ne ENNReal.one_ne_top)
  have hXp n : ∀ᵐ x ∂P, 0 ≤ X n x := ae_of_all _ (fun _ => ENNReal.toReal_nonneg)
  have hZp j : ∀ᵐ x ∂P, 0 ≤ Z j x := ae_of_all _ (fun _ => ENNReal.toReal_nonneg)
  have norm_bound {f : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℝ≥0∞}
      (hm : Measurable f) (hi : (∫⁻ x, f x ∂P) = 1) :
      eLpNorm (fun x => (f x).toReal) 1 P ≤ 1 := by
    have hf := ae_lt_top hm (hi.trans_ne ENNReal.one_ne_top)
    have hiR := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
      (hi.trans_ne ENNReal.one_ne_top)
    rw [eLpNorm_one_eq_lintegral_eNorm hiR.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hiR]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [integral_toReal hm.aemeasurable hf, hi, ENNReal.toReal_one, ENNReal.ofReal_one]
  have huI := limit_integrable hIX (fun n => norm_bound (hXm n) (hXi n)) hu
  have hvI := limit_integrable hZ.integrable (fun j => norm_bound
    ((hmass j).comp hread) (hmeanP j)) hv
  apply ae_eq_limits_of_condExp_exchange F G all_history hIX hZ.integrable huI hvI
    hXp hZp hu hv
  · intro n j
    have hi := condExp_totalWeight_eq_generation_condExp Q B hB s (hL j) (hs j) (hmean j) n
    have hIZ : Integrable (fun t => (mass B (L j) t).toReal)
        (State.treeKernel Q (some s.1)) := integrable_toReal_of_lintegral_ne_top
      (hmass j).aemeasurable ((hmean j).trans_ne ENNReal.one_ne_top)
    rw [hmap] at hIZ
    have ht := condExp_map_comp hread (State.treeFiltration.le n) hIZ
    rw [history_comap n] at ht
    rw [← hmap] at ht
    exact ht.symm.trans hi.symm
  · intro n
    filter_upwards [happrox n, ae_all_iff.mpr
      (fun j => condExp_totalWeight Q B hB s (hL j) n)] with x hx he
    exact hx.congr (fun j => (he j).symm)

/-- Zero-limit extension of Biggins–Kyprianou (2004), Theorem 6.1,
using the first conditional-Fatou comparison in §14.2, p. 579:
increasing generation-observable optional lines with fixed-generation cut
approximation inherit the zero ordinary generation limit. No global UI or
expected-mass preservation is assumed. All a.s. conditions use the original law. -/
theorem ae_tendsto_mass_zero_of_truncateMass_tendsto
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L j (readTree x)))
    (hs : ∀ j (u : Unit × List α),
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L j t})
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (happrox : ∀ n, ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => (mass B (fun t => RootIndexed.Line.truncate (L j t) n)
        (readTree x)).toReal) atTop (𝓝 (totalWeight B n (frestrictLe n x)).toReal))
    (hzero : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun n => (totalWeight B n (frestrictLe n x)).toReal) atTop (𝓝 0)) :
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun j => (mass B (L j) (readTree x)).toReal) atTop (𝓝 0) := by
  let P := State.pathKernel Q (some s.1)
  let G := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
  let Z (j : ℕ) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :=
    (mass B (L j) (readTree x)).toReal
  let v := G.limitProcess Z P
  have hZ := supermartingale_optionalMass Q B hB s hL hmono
  have hv : ∀ᵐ x ∂P, Tendsto (fun j => Z j x) atTop (𝓝 (v x)) :=
    ae_tendsto_optionalMass Q B hB s hL hmono
  have hread : Measurable readTree := by simp only [State.stateAt]; fun_prop
  have hmap : State.treeKernel Q (some s.1) = Measure.map readTree P := by
    rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)]
    rfl
  have hmass j := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => (randomLine_of_optional (hL j)).measurableSet_mem ((), u))
  have hnorm j : eLpNorm (Z j) 1 P ≤ 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hZ.integrable j).aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ x, mass B (L j) (readTree x) ∂P := by
        apply lintegral_mono
        intro x
        simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      _ ≤ 1 := by
        have hh := lintegral_optionalMass_le_one Q B hB s (hL j)
        rw [hmap, lintegral_map (hmass j) hread] at hh
        exact hh
  have hvi := limit_integrable hZ.integrable hnorm hv
  have hpos j : 0 ≤ᵐ[P] Z j := ae_of_all _ (fun _ => ENNReal.toReal_nonneg)
  have hproj n : P[v | F n] ≤ᵐ[P] fun x => (totalWeight B n (frestrictLe n x)).toReal := by
    apply condExp_le_of_nonneg_tendsto ((F).le n) hZ.integrable hvi hpos hv
      (g := fun j x => (mass B (fun t => RootIndexed.Line.truncate (L j t) n)
        (readTree x)).toReal)
    · intro j
      have hiTree : Integrable (fun t => (mass B (L j) t).toReal)
          (State.treeKernel Q (some s.1)) := by
        rw [hmap]
        exact (integrable_map_measure (hmass j).ennreal_toReal.aestronglyMeasurable
          hread.aemeasurable).mpr (hZ.integrable j)
      rw [hmap] at hiTree
      have ht := condExp_map_comp hread (State.treeFiltration.le n) hiTree
      rw [history_comap n] at ht
      rw [← hmap] at ht
      have hb := condExp_mass_le_truncatedMass Q B hB s (randomLine_of_optional (hL j)) (hs j) n
      rw [hmap] at hb
      have hb' := ae_of_ae_map hread.aemeasurable hb
      rw [← hmap] at hb'
      exact ht.symm.le.trans hb'
    · exact happrox n
  have hv0 : v ≤ᵐ[P] 0 := by
    filter_upwards [ae_tendsto_condExp_of_iSup_eq F all_history hvi, hzero,
      ae_all_iff.mpr hproj] with x ht hz hb
    exact le_of_tendsto_of_tendsto ht hz (Eventually.of_forall hb)
  have he : v =ᵐ[P] 0 := by
    filter_upwards [hv, hv0] with x ht hx
    have hp : 0 ≤ v x := ge_of_tendsto ht
      (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    exact le_antisymm hx hp
  filter_upwards [hv, he] with x ht hx
  simpa only [hx, Pi.zero_apply] using ht

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
