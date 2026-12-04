/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.State.Observation.Ancestral
public import BranchProc.MeasureTheory.BranchingWalk.State
public import BranchProc.Probability.BranchingProcess.State.FieldLaw
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace BranchProc
/-!
# Nonnegative marked path counts on the canonical state tree

## Public declarations

In `ProbabilityTheory.BranchingProcess.State`:

* `markedPathCount` sums a nonnegative payoff of ancestral states and the
  offspring-family observation at each chosen child, over present depth-`n` nodes.
* `markedPathCount_measurable` observes this count in generation `n` information;
  only fixed-slot measurability of the family observation is needed.
* `markedPathCount_stateTree` identifies the count in the existing raw-field
  realization, for an arbitrary update map, without probabilistic assumptions.
* `map_markedPathCount_offspringFieldLaw` identifies its complete distribution
  under the independent mark field and the canonical state-tree kernel.

These are observations of the existing state tree, not a new family process or
law. Nonnegative payoffs may be unbounded; no moment, finite-family or injective
update assumption is used. This supplies the observation/law step for the count
in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, pp.10–11. The subsequent conditional
second-moment estimate is a separate obligation.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingProcess.State
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def markedPathCount {ι S M : Type*} (d : S)
    (mark : Step ι S × ι → M) (n : ℕ)
    (F : (Fin (n + 1) → S) × (Fin n → M) → ℝ≥0∞)
    (tree : List ι → Option S) : ℝ≥0∞ :=
  ∑' z : Fin n → ι, if survive tree (List.ofFn z) then
    F (ancestralHistory d n (List.ofFn z) tree,
      fun j => mark ((fun i => tree ((List.ofFn z).take j ++ [i])), z j)) else 0

theorem markedPathCount_measurable {ι S M : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace M] (d : S)
    (mark : Step ι S × ι → M)
    (hm : ∀ i, Measurable (fun ξ : Step ι S => mark (ξ,i)))
    (n : ℕ) {F : (Fin (n + 1) → S) × (Fin n → M) → ℝ≥0∞} (hF : Measurable F) :
    Measurable[treeFiltration (S := S) (ι := ι) n] (markedPathCount d mark n F) := by
  let : MeasurableSpace (List ι → Option S) := treeFiltration (S := S) (ι := ι) n
  apply Measurable.tsum
  intro z
  have hH : Measurable[treeFiltration n] (ancestralHistory d n (List.ofFn z)) := by
    apply measurable_pi_iff.mpr
    intro j
    apply (measurable_optionGetD d).comp
    exact measurable_tree_apply (n := n) ((List.ofFn z).take j)
      (by simp only [List.length_take, List.length_ofFn]; omega)
  have hM : Measurable[treeFiltration n] (fun tree : List ι → Option S =>
      fun j : Fin n => mark ((fun i => tree ((List.ofFn z).take j ++ [i])), z j)) := by
    apply measurable_pi_iff.mpr
    intro j
    apply (hm (z j)).comp
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_tree_apply
    simp only [List.length_append, List.length_take, List.length_ofFn, List.length_singleton]
    omega
  have he := measurable_tree_apply (S := S) (List.ofFn z) (by simp : (List.ofFn z).length ≤ n)
  have hS : MeasurableSet[treeFiltration n] {tree : List ι → Option S | survive tree (List.ofFn z)} := by
    rw [show {tree : List ι → Option S | survive tree (List.ofFn z)} =
        (fun tree => tree (List.ofFn z)) ⁻¹' ({none}ᶜ) by
      ext tree
      simp [survive_iff_ne_none]]
    exact he measurableSet_option_none.compl
  exact (hF.comp (hH.prodMk hM)).ite hS measurable_const

theorem markedPathCount_stateTree {ι E S M : Type*}
    (update : S → E → S) (s d : S) (mark : Step ι S × ι → M)
    (n : ℕ) (F : (Fin (n + 1) → S) × (Fin n → M) → ℝ≥0∞)
    (field : StepField ι E) :
    markedPathCount d mark n F (stateTree update s field) =
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong update field s [] ((List.ofFn z).take j)),
          fun j => mark ((field ((List.ofFn z).take j)).map
            (update (stateAlong update field s [] ((List.ofFn z).take j))), z j)) else 0 := by
  classical
  unfold markedPathCount
  apply tsum_congr
  intro z
  let u := List.ofFn z
  by_cases hs : surviveAlong field [] u
  · have hs' : survive (stateTree update s field) u := by simp [stateTree, stateAlong?, survive, hs]
    rw [ite_eq_left hs, ite_eq_left hs']
    congr 1
    apply Prod.ext
    · funext j
      have hp : surviveAlong field [] (u.take j) := by
        apply surviveAlong_prefix field (u.take j) (u.drop j)
        simpa only [List.take_append_drop] using hs
      simp only [ancestralHistory, stateTree, stateAlong?, show List.ofFn z = u from rfl,
        hp, ite_true, Option.getD_some]
    · funext j
      have hp : surviveAlong field [] (u.take j) := by
        apply surviveAlong_prefix field (u.take j) (u.drop j)
        simpa only [List.take_append_drop] using hs
      have he : (fun i => stateTree update s field (u.take j ++ [i])) =
          (field (u.take j)).map (update (stateAlong update field s [] (u.take j))) := by
        funext i
        rw [stateTree_append_singleton]
        simp only [stateTree, stateAlong?, hp, ite_true, Option.bind_some]
        rfl
      change mark ((fun i => stateTree update s field (u.take j ++ [i])), z j) = _
      rw [he]
  · have hs' : ¬survive (stateTree update s field) u := by
      simp [stateTree, stateAlong?, survive, hs]
    rw [ite_eq_right hs, ite_eq_right hs']

/-- The marked count on the raw independent field has exactly the canonical
state-tree distribution, for arbitrary measurable updates and nonnegative payoffs. -/
theorem map_markedPathCount_offspringFieldLaw {ι E S M : Type*} [Countable ι]
    [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace M]
    (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (update : S → E → S) (hu : Measurable (Function.uncurry update))
    (s d : S) (mark : Step ι S × ι → M)
    (hm : ∀ i, Measurable (fun ξ : Step ι S => mark (ξ, i)))
    (n : ℕ) {F : (Fin (n + 1) → S) × (Fin n → M) → ℝ≥0∞} (hF : Measurable F) :
    (offspringFieldLaw μ).map (fun field =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong update field s [] ((List.ofFn z).take j)),
          fun j => mark ((field ((List.ofFn z).take j)).map
            (update (stateAlong update field s [] ((List.ofFn z).take j))), z j)) else 0) =
      (treeKernel (offspringStateKernel update hu (Kernel.const S μ)) (some s)).map
        (markedPathCount d mark n F) := by
  have hc : Measurable (markedPathCount d mark n F) :=
    (markedPathCount_measurable d mark hm n hF).mono (treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree update s : StepField ι E → List ι → Option S) :=
    (stateTree_measurable update hu).comp (measurable_const.prodMk measurable_id)
  rw [← map_stateTree_offspringFieldLaw μ update hu s, Measure.map_map hc ht]
  congr 1
  funext field
  exact (markedPathCount_stateTree update s d mark n F field).symm

end ProbabilityTheory.BranchingProcess.State
end
