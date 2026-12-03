/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.FixedFamily
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.RootBatch
public import Mathlib.MeasureTheory.Measure.Prod

namespace BranchProc

/-!
# Fresh offspring in each actual selected-population cell

## Public declarations

- `RootIndexed.selectedPopulationTotalized_batchLaw_on_cell`: on any
  generation-`n` past event and population cell `population n = s`, the joint
  law of an arbitrary past observation and all active parents' offspring is
  the restricted past law times `μ^{⊗s}`. The population is the actual
  full-candidate totalized process, with no full-capacity or nonempty premise.
  This includes `s = ∅` and infinitely many child slots. No batch repair or
  truncation to the first `N` old slots is used.

The identity is a finite-population conditional form of the existing strong
branching property, obtained by taking the root steps of the independent
subtree family. Restriction retains the cell's probability; no division by a
possibly zero cell probability or regular conditional distribution is needed.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris

/-- The actual active-parent batch, jointly with any past observation, has
its fresh finite product law on every selected-population cell. -/
theorem selectedPopulationTotalized_batchLaw_on_cell
    {Root α Mark S : Type*} [Countable Root] [Countable α]
    [MeasurableSpace Mark] [MeasurableSpace S]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (d : Mark → ℝ) (hd : Measurable d) (n : ℕ)
    (s : Finset (RootIndexed.TreeNode Root α))
    (hdepth : ∀ p ∈ s, p.2.length = n)
    (past : RootIndexed.StepField Root α Mark → S)
    (hpast : Measurable[stepFiltration (Root := Root) (α := α) (X := Mark) n] past)
    (A : Set (RootIndexed.StepField Root α Mark))
    (hA : MeasurableSet[stepFiltration (Root := Root) (α := α) (X := Mark) n] A) :
    ((stepFieldLaw (Root := Root) μ).restrict
        (A ∩ {field | selectedPopulationTotalized N roots initial d id n field = s})).map
        (fun field => (past field, fun p : s => field p.1.1 p.1.2)) =
      (((stepFieldLaw (Root := Root) μ).restrict
        (A ∩ {field | selectedPopulationTotalized N roots initial d id n field = s})).map past).prod
          (Measure.pi fun _ : s => μ) := by
  let : MeasurableSpace (RootIndexed.TreeNode Root α) := ⊤
  let F := stepFiltration (Root := Root) (α := α) (X := Mark)
  let P := stepFieldLaw (Root := Root) μ
  let E : Set (RootIndexed.StepField Root α Mark) := A ∩ {field | selectedPopulationTotalized N roots initial d id n field = s}
  let r : s → Root × TreeNode α := fun p => p.1
  let batch : RootIndexed.StepField Root α Mark → s → Step α Mark :=
    fun field p => field p.1.1 p.1.2
  have hE : MeasurableSet[F n] E :=
    hA.inter ((selectedPopulationTotalized_adapted (α := α) N roots initial d hd id measurable_id n)
      (measurableSet_singleton s))
  have hpastFull : Measurable past := hpast.mono (F.le n) le_rfl
  have hbatch : Measurable batch := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  have hpair : Measurable (fun field => (past field, batch field)) := hpastFull.prodMk hbatch
  have hlen : ∀ p, (r p).2.length = n := fun p => hdepth p.1 p.2
  have hinj : Function.Injective r := Subtype.val_injective
  change (P.restrict E).map (fun field => (past field, batch field)) =
    ((P.restrict E).map past).prod (Measure.pi fun _ : s => μ)
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hpair (hU.prod hV), Measure.restrict_apply (hpair (hU.prod hV)),
    Measure.prod_prod, Measure.map_apply hpastFull hU, Measure.restrict_apply (hpastFull hU)]
  have hfactor := subtreeStepFieldVector_event_factorization μ r hlen hinj
    (past ⁻¹' U ∩ E) (rootStepBatch ⁻¹' V) ((hpast hU).inter hE)
    (measurable_rootStepBatch hV)
  have hroot : stepFieldLaw (Root := s) μ (rootStepBatch ⁻¹' V) =
      (Measure.pi fun _ : s => μ) V := by
    rw [← Measure.map_apply measurable_rootStepBatch hV,
      stepFieldLaw_map_rootStepBatch, Measure.infinitePi_eq_pi]
  rw [hroot] at hfactor
  have heq : subtreeStepFieldVector r ⁻¹' (rootStepBatch ⁻¹' V) = batch ⁻¹' V := by
    ext field
    change (fun p : s => field p.1.1 (p.1.2 ++ [])) ∈ V ↔ batch field ∈ V
    simp only [List.append_nil]
    rfl
  rw [heq] at hfactor
  convert hfactor using 1
  congr 1
  ext field
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
  tauto

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
