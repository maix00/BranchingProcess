/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.FiniteGeneration
public import BranchProc.Probability.Process.Martingale.RadonNikodym.Limit
import BranchProc.MeasureTheory.Measure.WithDensity

namespace BranchProc

/-!
# Terminal density of the existing spinal tree marginal

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`, let `P` be the original
state-tree law and `P̂` the existing biased tree law with its spine erased:

* `treeKernel_marginal_trim` identifies `P̂|Fₙ = (P|Fₙ).withDensity(Mₙ)`,
  where `Mₙ = totalWeight B n Hₙ`.
* `rnDeriv_treeKernel_marginal_trim` identifies the native local RN derivatives
  with `Mₙ`, almost everywhere under both complete laws (`P̂ + P`).
* `martingale_totalWeight` derives the real density martingale from the general
  RN martingale, with no second moments or global absolute continuity.
* `ae_tendsto_totalWeight` gives extended convergence under `P̂+P` to
  `(dP̂/d(P̂+P))/(dP/d(P̂+P))`, permitting infinity under the changed law.
* `uniformIntegrable_totalWeight_iff` identifies UI with global AC.
* `absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one` characterizes
  global AC by `E_P[limsup Mₙ]=1`;
  `mutuallySingular_iff_limsup_totalWeight_eq_zero` characterizes singularity
  by a zero limit under the original law.
* `withDensity_limsup_totalWeight_add_restrict` proves the complete decomposition
  `P̂ = (P).withDensity(limsup Mₙ) + (P̂).restrict {limsup Mₙ=∞}`.

Only the admissible local family bias and countable measurable child slots are
required. In particular there is no harmonic-function or UI hypothesis.
The finite-history argument is Shi, *Branching Random Walks* (2015),
Theorem 4.3, DOI 10.1007/978-3-319-25372-5; the terminal step uses the generic
finite-measure decomposition formalized from the supplied Fudan *Branching
random walk* notes (Fall 2023), p. 14. No second tree law is constructed.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Filter
open scoped _root_.ENNReal _root_.Topology

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]
  (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
  (B : LocalBias S ι) (hB : B.IsAdmissible Q) (s : B.domain)

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "P" => State.treeKernel Q (some s.1)
local notation "P̂" => (treeKernel Q B hB (some (Sum.inr s))).map
  (fun (t : List ι → Option (S ⊕ B.domain)) (u : List ι) =>
    (t u).map (Sum.elim (id : S → S) (Subtype.val : B.domain → S)))
local notation "F" => State.treeFiltration (S := S) (ι := ι)
local notation "M" => fun n t => totalWeight B n (State.treeHistory n t)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private lemma measurable_erase : Measurable
    (fun t : List ι → Option (S ⊕ B.domain) =>
      fun u => (t u).map (Sum.elim id Subtype.val)) :=
  Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)

/-- Finite-history densities pulled back to the original tree's history sigma algebra. -/
theorem treeKernel_marginal_trim (n : ℕ) :
    (P̂).trim ((F).le n) = ((P).trim ((F).le n)).withDensity (M n) := by
  have hm : (P̂).map (State.treeHistory n) =
      ((P).map (State.treeHistory n)).withDensity (totalWeight B n) := by
    rw [Measure.map_map (State.measurable_treeHistory n) (measurable_erase B)]
    exact treeKernel_finiteHistory Q B hB s n
  exact Measure.trim_comap_eq_withDensity_of_map_eq (State.measurable_treeHistory n)
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n) hm

private lemma marginal_local_ac (n : ℕ) : (P̂).trim ((F).le n) ≪ (P).trim ((F).le n) := by
  rw [treeKernel_marginal_trim Q B hB s n]
  exact withDensity_absolutelyContinuous _ _

/-- The concrete weight and the native RN density agree under both full tree laws. -/
theorem rnDeriv_treeKernel_marginal_trim (n : ℕ) :
    ((P̂).trim ((F).le n)).rnDeriv ((P).trim ((F).le n)) =ᵐ[P̂ + P] M n := by
  have hw : Measurable[F n] (M n) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (Measurable.of_comap_le le_rfl)
  have he : ((P̂).trim ((F).le n)).rnDeriv ((P).trim ((F).le n)) =ᵐ[(P).trim ((F).le n)] M n := by
    rw [treeKernel_marginal_trim Q B hB s n]
    exact Measure.rnDeriv_withDensity _ hw
  exact ae_add_measure_iff.mpr
    ⟨ae_eq_of_ae_eq_trim ((marginal_local_ac Q B hB s n).ae_le he),
      ae_eq_of_ae_eq_trim he⟩

include hB in
/-- The arbitrary local-bias mass is the canonical density martingale. -/
theorem martingale_totalWeight :
    Martingale (fun n t => (M n t).toReal) F P := by
  have hm := martingale_rnDeriv_trim (fun n => marginal_local_ac Q B hB s n)
  apply hm.congr
  · intro n
    exact ((measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (Measurable.of_comap_le le_rfl)).ennreal_toReal.stronglyMeasurable
  · intro n
    filter_upwards [(ae_add_measure_iff.mp
      (rnDeriv_treeKernel_marginal_trim Q B hB s n)).2] with t ht
    exact congrArg ENNReal.toReal ht

private lemma ae_limsup_rnDeriv_eq_totalWeight : (fun t => limsup (fun n =>
      ((P̂).trim ((F).le n)).rnDeriv ((P).trim ((F).le n)) t) atTop) =ᵐ[P̂ + P]
      (fun t => limsup (fun n => M n t) atTop) := by
  filter_upwards [ae_all_iff.mpr (rnDeriv_treeKernel_marginal_trim Q B hB s)] with t ht
  simp only [ht]

/-- The concrete densities converge under both laws, allowing an infinite
limit on the singular part of the biased marginal. -/
theorem ae_tendsto_totalWeight :
    ∀ᵐ t ∂P̂ + P, Tendsto (fun n => M n t) atTop
      (𝓝 ((P̂).rnDeriv (P̂ + P) t / (P).rnDeriv (P̂ + P) t)) := by
  have hi := ae_tendsto_rnDeriv_trim_add (μ := P) (ν := P̂) (ℱ := F)
    (State.iSup_treeFiltration (S := S) (ι := ι))
    (fun n => marginal_local_ac Q B hB s n)
  filter_upwards [hi, ae_all_iff.mpr (rnDeriv_treeKernel_marginal_trim Q B hB s)] with t ht he
  simpa only [he] using ht

/-- Uniform integrability of the concrete density martingale is equivalent
to global absolute continuity of the existing complete biased marginal. -/
theorem uniformIntegrable_totalWeight_iff :
    UniformIntegrable (fun n t => (M n t).toReal) 1 P ↔ P̂ ≪ P := by
  have he (n : ℕ) : (fun t =>
      (((P̂).trim ((F).le n)).rnDeriv ((P).trim ((F).le n)) t).toReal) =ᵐ[P]
      (fun t => (M n t).toReal) := by
    filter_upwards [(ae_add_measure_iff.mp
      (rnDeriv_treeKernel_marginal_trim Q B hB s n)).2] with t ht
    exact congrArg ENNReal.toReal ht
  exact (uniformIntegrable_congr_ae he).symm.trans
    (uniformIntegrable_rnDeriv_trim_iff (μ := P) (ν := P̂) (ℱ := F)
      (State.iSup_treeFiltration (S := S) (ι := ι))
      (fun n => marginal_local_ac Q B hB s n))

/-- The complete marginal includes its singular mass, with no assumption that
finite-generation densities are uniformly integrable. -/
theorem withDensity_limsup_totalWeight_add_restrict :
    let W := fun t => limsup (fun n => M n t) atTop
    (P).withDensity W + (P̂).restrict {t | W t = ∞} = P̂ := by
  have he := ae_limsup_rnDeriv_eq_totalWeight Q B hB s
  have hi := withDensity_limsup_rnDeriv_trim_add_restrict
    (μ := P) (ν := P̂) (ℱ := F)
    (State.iSup_treeFiltration (S := S) (ι := ι)) (fun n => marginal_local_ac Q B hB s n)
  dsimp only at hi ⊢
  have hμ := (ae_add_measure_iff.mp he).2
  have hν := (ae_add_measure_iff.mp he).1
  have hw := withDensity_congr_ae hμ
  have hs : {t | limsup (fun n =>
      ((P̂).trim ((F).le n)).rnDeriv ((P).trim ((F).le n)) t) atTop = ∞} =ᵐ[P̂]
      {t | limsup (fun n => M n t) atTop = ∞} := by
    filter_upwards [hν] with t ht
    simp only [ht]
  have hr := Measure.restrict_congr_set hs
  exact (congrArg₂ (fun a b : Measure (List ι → Option S) => a + b)
    hw hr).symm.trans hi

/-- No mass is lost by the terminal density precisely when the complete
biased marginal is absolutely continuous with respect to the original law. -/
theorem absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one :
    P̂ ≪ P ↔ (∫⁻ t, limsup (fun n => M n t) atTop ∂P) = 1 := by
  have hi := absolutelyContinuous_iff_lintegral_limsup_rnDeriv_trim_eq
    (μ := P) (ν := P̂) (ℱ := F)
    (State.iSup_treeFiltration (S := S) (ι := ι)) (fun n => marginal_local_ac Q B hB s n)
  have he := lintegral_congr_ae (ae_add_measure_iff.mp
    (ae_limsup_rnDeriv_eq_totalWeight Q B hB s)).2
  exact hi.trans (he ▸ (measure_univ (μ := P̂) ▸ Iff.rfl))

/-- Divergence of the density under the complete biased marginal is equivalent
to singularity. This is the native RN criterion behind Lyons (1997), (5). -/
theorem mutuallySingular_iff_limsup_totalWeight_eq_top :
    P̂ ⟂ₘ P ↔ ∀ᵐ t ∂P̂, limsup (fun n => M n t) atTop = ∞ := by
  rw [mutuallySingular_iff_limsup_rnDeriv_trim_eq_top
    (μ := P) (ν := P̂) (ℱ := F)
    (State.iSup_treeFiltration (S := S) (ι := ι))
    (fun n => marginal_local_ac Q B hB s n)]
  have he := (ae_add_measure_iff.mp (ae_limsup_rnDeriv_eq_totalWeight Q B hB s)).1
  constructor <;> intro h
  · filter_upwards [h, he] with t ht het
    exact het ▸ ht
  · filter_upwards [h, he] with t ht het
    exact het.symm ▸ ht

/-- Vanishing mass under the original tree law is equivalent to singularity
of the complete biased marginal. -/
theorem mutuallySingular_iff_limsup_totalWeight_eq_zero :
    P̂ ⟂ₘ P ↔ (fun t => limsup (fun n => M n t) atTop) =ᵐ[P] 0 := by
  rw [mutuallySingular_iff_limsup_rnDeriv_trim_eq_zero
    (μ := P) (ν := P̂) (ℱ := F)
    (State.iSup_treeFiltration (S := S) (ι := ι))]
  have he := (ae_add_measure_iff.mp (ae_limsup_rnDeriv_eq_totalWeight Q B hB s)).2
  exact ⟨fun h => Filter.EventuallyEq.trans (Filter.EventuallyEq.symm he) h,
    fun h => Filter.EventuallyEq.trans he h⟩

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
