/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Coverage
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Escape
import BranchProc.MeasureTheory.Integral.Convergence.LowerApproximation

namespace BranchProc

/-!
# UI generation densities and convergence along covering lines

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_and_tendsto_eLpNorm_one_mass_of_uniformIntegrable`:
  increasing generation-observable optional lines covering all realized rays,
  with original-law weighted node escape, converge a.s. and in `L¹` to the
  ordinary generation limit whenever its density martingale is UI.

This is the sufficient limiting step of A. E. Kyprianou, *Martingale convergence
and the stopped branching random walk* (2000), Theorem 9, p. 414,
DOI 10.1007/s004409900036. It uses general admissible local bias; homogeneity,
finite families and logarithmic moments are unnecessary once ordinary UI is
established. The ordinary a.s. limit is an arbitrary representative, not an
assumed line limit. Its integrability and unit mean and all line means are
derived. Generation observability remains explicit for the existing limit
identification; no unrestricted source-convention equivalence is asserted.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x
set_option backward.isDefEq.respectTransparency false

/-- The ordinary UI criterion supplies mean preservation; weighted escape
identifies the line limit, and nonnegative Scheffé gives `L¹` convergence. -/
theorem ae_tendsto_and_tendsto_eLpNorm_one_mass_of_uniformIntegrable
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance))
      (fun x => L j (readTree x)))
    (hs : ∀ j (a : Unit × List α),
      MeasurableSet[State.treeFiltration a.2.length] {t | a ∈ L j t})
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hcover : ∀ j, ∀ᵐ t ∂State.treeKernel Q (some s.1),
      MeetsEveryRay {a | t a ≠ none} {a | ((), a) ∈ L j t})
    (hesc : ∀ a : List α, ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => if ((), a) ∈ L j (readTree x) then
        (addressWeight B a.length a.get (frestrictLe a.length x)).toReal else 0)
        atTop (𝓝 0))
    (hui : UniformIntegrable (fun n t => (totalWeight B n
      (State.treeHistory n t)).toReal) 1 (State.treeKernel Q (some s.1)))
    {u : (List α → Option S) → ℝ}
    (hu : ∀ᵐ t ∂State.treeKernel Q (some s.1), Tendsto
      (fun n => (totalWeight B n (State.treeHistory n t)).toReal) atTop (𝓝 (u t))) :
    (∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun j => (mass B (L j) (readTree x)).toReal) atTop (𝓝 (u (readTree x)))) ∧
    Tendsto (fun j => eLpNorm (fun x => (mass B (L j) (readTree x)).toReal -
      u (readTree x)) 1 (State.pathKernel Q (some s.1))) atTop (𝓝 0) := by
  let P := State.pathKernel Q (some s.1)
  let T := State.treeKernel Q (some s.1)
  have hr : Measurable readTree := by simp only [State.stateAt]; fun_prop
  have hmap : T = P.map readTree := by
    dsimp only [T, P]
    rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)]; rfl
  have hhist x n : State.treeHistory n (readTree x) = frestrictLe n x := by
    funext k p
    exact State.stateAt_ofFn x k.1 p
  have hiu : Integrable u T := hui.integrable_of_ae_tendsto hu
  have hinu : Integrable (fun x => u (readTree x)) P := by
    rw [hmap] at hiu
    exact hiu.comp_measurable hr
  have hgen n : Measurable (fun t => totalWeight B n (State.treeHistory n t)) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hgenMean n : (∫ t, (totalWeight B n (State.treeHistory n t)).toReal ∂T) = 1 := by
    have hi : (∫⁻ t, totalWeight B n (State.treeHistory n t) ∂T) = 1 :=
      lintegral_totalWeight Q B hB s n
    rw [integral_toReal (hgen n).aemeasurable (ae_lt_top (hgen n)
      (hi.trans_ne ENNReal.one_ne_top)), hi, ENNReal.toReal_one]
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (memLp_one_iff_integrable.mpr hiu) hui.unifIntegrable hu
  have huMean : (∫ t, u t ∂T) = 1 := by
    have ht := tendsto_integral_of_L1' u (Eventually.of_forall fun n => (memLp_one_iff_integrable.mp (hui.memLp one_ne_zero n))) hL1
    change Tendsto (fun n => ∫ t, (totalWeight B n (State.treeHistory n t)).toReal ∂T)
      atTop (𝓝 (∫ t, u t ∂T)) at ht
    simp only [hgenMean] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hmean j := lintegral_mass_eq_one_of_uniformIntegrable_of_meetsEveryRay
    Q B hB s (hL j) hui (hcover j)
  have hmeanP j : (∫⁻ x, mass B (L j) (readTree x) ∂P) = 1 := by
    have hm := measurable_mass B hB.measurableSet_domain hB.measurable_density
      (fun a => ((State.treeFiltration (S := S) (ι := α)).le a.length) _ (hs j ((), a)))
    have h : (∫⁻ t, mass B (L j) t ∂T) = 1 := hmean j
    rw [hmap, lintegral_map hm hr] at h
    exact h
  have huP : ∀ᵐ x ∂P, Tendsto (fun n => (totalWeight B n (frestrictLe n x)).toReal)
      atTop (𝓝 (u (readTree x))) := by
    change ∀ᵐ t ∂T, Tendsto _ atTop (𝓝 (u t)) at hu
    rw [hmap] at hu
    simpa only [hhist] using ae_of_ae_map hr.aemeasurable hu
  have hv := ae_tendsto_optionalMass Q B hB s hL hmono
  have heq := ae_eq_limits_of_weighted_escape Q B hB s hL hs hmono hmean hesc huP hv
  have hz : ∀ᵐ x ∂P, Tendsto (fun j => (mass B (L j) (readTree x)).toReal)
      atTop (𝓝 (u (readTree x))) := by
    filter_upwards [hv, heq] with x hx he
    exact he.symm ▸ hx
  refine ⟨hz, ?_⟩
  let Z j x := (mass B (L j) (readTree x)).toReal
  let U x := u (readTree x)
  have hZ := (supermartingale_optionalMass Q B hB s hL hmono).integrable
  have hpos : ∀ᵐ x ∂P, 0 ≤ U x := by
    filter_upwards [hz] with x hx
    exact ge_of_tendsto' hx (fun j => ENNReal.toReal_nonneg)
  apply tendsto_eLpNorm_one_of_lower_approximation (X := Z) (Y := U)
    (A := fun j x => min (Z j x) (U x)) hZ hinu
    (fun j => (((hZ j).aestronglyMeasurable.aemeasurable.min
      hinu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable))
  · intro j
    filter_upwards [hpos] with x hx
    exact ⟨le_min ENNReal.toReal_nonneg hx, min_le_left _ _, min_le_right _ _⟩
  · filter_upwards [hz] with x hx
    change Tendsto (fun j => min (Z j x) (U x)) atTop (𝓝 (U x))
    have ht : Tendsto (fun j => Z j x) atTop (𝓝 (U x)) := hx
    simpa only [min_self] using ht.min (tendsto_const_nhds (x := U x))
  · have hI j : (∫ x, Z j x ∂P) = 1 := by
      have hm := (measurable_optionalMass B hB.measurableSet_domain
        hB.measurable_density (hL j)).mono (hL j).measurableSpace_le le_rfl
      rw [integral_toReal hm.aemeasurable (ae_lt_top hm
        ((hmeanP j).trans_ne ENNReal.one_ne_top)), hmeanP j, ENNReal.toReal_one]
    have hU : (∫ x, U x ∂P) = 1 := by
      have him : AEStronglyMeasurable u (P.map readTree) := hmap ▸ hiu.aestronglyMeasurable
      rw [hmap, integral_map hr.aemeasurable him] at huMean
      exact huMean
    change Tendsto (fun j => ∫ x, Z j x ∂P) atTop (𝓝 (∫ x, U x ∂P))
    simp only [hI, hU]
    exact tendsto_const_nhds

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
