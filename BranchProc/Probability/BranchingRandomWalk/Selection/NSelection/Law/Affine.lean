/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Affine
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Map
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.ParameterizedRootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Nonempty
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Ordering

namespace BranchProc

/-!
# Actual selected endpoints under affine increment changes

## Public declarations

- `RootIndexed.selectedPopulationEndpointWithParameter_affine`: the endpoint of
  the actual process with roots `a * initial` and increments `a * x + b` is
  `a * endpoint + n * b` whenever its generation-n population is nonempty,
  and zero otherwise, consistently with the existing endpoint definition.
- `RootIndexed.selectedPopulationEndpointWithParameter_ae_affine`: with
  nonempty offspring, finite left sublevels and positive root count/capacity,
  the actual affine endpoint identity holds at all generations, simultaneously
  for every initial vector and positive affine map, on one probability-one event.
- `RootIndexed.endpointTrajectoryLaw_affine_of_nonempty`: the same full
  trajectory-law covariance has no extinction indicator under these hypotheses.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.endpointTrajectoryLaw_affine_sorted`:
  after any valid local ordering, positive affine normalization of the actual
  endpoint path has law `a * M_n + n * b` under the original raw law.
- `RootIndexed.endpointTrajectoryLaw_affine`: the full endpoint trajectory law
  under the mapped offspring law is the corresponding pushforward of the
  original actual trajectory, including its empty-population indicator.

Both processes use the original selected-population recursion, not a newly
inverse-defined endpoint. No offspring-ordering, moment or normalization
assumption is used. This mark map preserves slots; it is not a local sorting
permutation or a claim about recursively relabeled descendant trees.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris

/-- Exact endpoint covariance, with the existing zero convention on extinction. -/
theorem selectedPopulationEndpointWithParameter_affine
    (m N n : ℕ) [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (initial : Fin m → ℝ) (a b : ℝ) (ha : 0 < a)
    (field : RootIndexed.StepField (Fin m) ℕ ℝ) :
    selectedPopulationEndpointWithParameter m N n
        ((fun r => a * initial r), fun r => (field r).map (fun x => a * x + b)) =
      if (selectedPopulationWithParameter m N n (initial, field)).Nonempty then
        a * selectedPopulationEndpointWithParameter m N n (initial, field) + (n : ℝ) * b
      else 0 := by
  classical
  have hpop : selectedPopulationWithParameter m N n
        ((fun r => a * initial r), fun r => (field r).map (fun x => a * x + b)) =
      selectedPopulationWithParameter m N n (initial, field) := by
    unfold selectedPopulationWithParameter
    rw [selectedPopulationTotalized_map]
    exact selectedPopulationTotalized_affine N Finset.univ initial id a b ha field n
  unfold selectedPopulationEndpointWithParameter
  simp only [hpop]
  split_ifs with hne
  · have hvalues (p) (hp : p ∈ selectedPopulationWithParameter m N n (initial, field)) :
        observedPositionAtGeneration (fun r => a * initial r) id id n
            (fun r => (field r).map (fun x => a * x + b)) p =
          a * observedPositionAtGeneration initial id id n field p + (n : ℝ) * b := by
      have hd := selectedPopulationTotalized_depth N Finset.univ initial id id n field p hp
      have hs := selectedPopulationTotalized_surviveAlong N Finset.univ initial id id n field p hp
      simp only [observedPositionAtGeneration, positionAtGeneration, hd, ite_true, id_eq]
      have hm : position (fun r => a * initial r) id
            (fun r => (field r).map (fun x => a * x + b)) p.1 p.2 =
          position (fun r => a * initial r) (fun x => a * x + b) field p.1 p.2 := by
        simp [position, RootIndexed.displace, displaceWith, StepField.map_map]
      rw [hm]
      simpa only [hd, id_eq] using position_affine initial id a b field p hs
    let g : ℝ → ℝ := fun x => a * x + (n : ℝ) * b
    have hmin (x y : ℝ) : g (min x y) = min (g x) (g y) := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (by dsimp [g]; nlinarith)]
      · rw [min_eq_right h, min_eq_right (by dsimp [g]; nlinarith)]
    calc
      _ = (selectedPopulationWithParameter m N n (initial, field)).inf' hne
          (g ∘ observedPositionAtGeneration initial id id n field) :=
        Finset.inf'_congr hne rfl hvalues
      _ = _ := (Finset.apply_inf'_eq_inf'_comp hne g hmin).symm
  · rfl

/-- Full trajectory-law covariance for the actual finite-root selected process. -/
theorem endpointTrajectoryLaw_affine
    (m N : ℕ)
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (initial : Fin m → ℝ) (a b : ℝ) (ha : 0 < a) :
    (finiteRootStepFieldLaw (μ.map (Step.map (fun x => a * x + b))) m).map
        (fun field n => selectedPopulationEndpointWithParameter m N n
          ((fun r => a * initial r), field)) =
      (finiteRootStepFieldLaw μ m).map
        (fun field n => if (selectedPopulationWithParameter m N n (initial, field)).Nonempty
          then a * selectedPopulationEndpointWithParameter m N n (initial, field) + (n : ℝ) * b
          else 0) := by
  let _ : MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ) := ⊤
  have hf : Measurable (fun x : ℝ => a * x + b) := by fun_prop
  have hm : Measurable (fun field : RootIndexed.StepField (Fin m) ℕ ℝ =>
      fun r => (field r).map (fun x => a * x + b)) :=
    Measurable.of_eval fun r => (StepField.map_measurable hf).comp (measurable_pi_apply r)
  have he : Measurable (fun field : RootIndexed.StepField (Fin m) ℕ ℝ => fun n =>
      selectedPopulationEndpointWithParameter m N n ((fun r => a * initial r), field)) :=
    Measurable.of_eval fun n => (measurable_selectedPopulationEndpointWithParameter m N n).comp
      (measurable_const.prodMk measurable_id)
  have hfield := RootIndexed.stepFieldLaw_mapMarks (Root := Fin m) μ
    (fun x => a * x + b) hf
  change (RootIndexed.stepFieldLaw _).map _ = (RootIndexed.stepFieldLaw μ).map _
  rw [← hfield, Measure.map_map he hm]
  congr 1
  funext field n
  exact selectedPopulationEndpointWithParameter_affine m N n initial a b ha field

/-- On the nonextinct actual process, positive affine changes give a linear
endpoint identity at every generation on one probability-one event. -/
theorem selectedPopulationEndpointWithParameter_ae_affine
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N)
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hnonempty : μ nonemptySupport = 1) :
    ∀ᵐ field ∂finiteRootStepFieldLaw μ m,
      ∀ (initial : Fin m → ℝ) (a b : ℝ), 0 < a → ∀ n,
      selectedPopulationEndpointWithParameter m N n
          ((fun r => a * initial r), fun r => (field r).map (fun x => a * x + b)) =
        a * selectedPopulationEndpointWithParameter m N n (initial, field) + (n : ℝ) * b := by
  have hroots : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  filter_upwards [selectedPopulationTotalized_ae_nonempty μ hfinite hnonempty
    N hN Finset.univ hroots] with field hf
  intro initial a b ha n
  rw [selectedPopulationEndpointWithParameter_affine m N n initial a b ha field]
  have hn : (selectedPopulationWithParameter m N n (initial, field)).Nonempty := hf initial n
  exact ite_eq_left hn

/-- Under nonempty offspring, the actual complete endpoint-law covariance
has its usual linear form. Left local finiteness suffices for valid selection;
no boundary, exponential-moment or full-capacity initial-state premise is used. -/
theorem endpointTrajectoryLaw_affine_of_nonempty
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N)
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hnonempty : μ nonemptySupport = 1)
    (initial : Fin m → ℝ) (a b : ℝ) (ha : 0 < a) :
    (finiteRootStepFieldLaw (μ.map (Step.map (fun x => a * x + b))) m).map
        (fun field n => selectedPopulationEndpointWithParameter m N n
          ((fun r => a * initial r), field)) =
      (finiteRootStepFieldLaw μ m).map
        (fun field n => a * selectedPopulationEndpointWithParameter m N n (initial, field) +
          (n : ℝ) * b) := by
  rw [endpointTrajectoryLaw_affine m N μ initial a b ha]
  apply Measure.map_congr
  have hroots : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  filter_upwards [selectedPopulationTotalized_ae_nonempty μ hfinite hnonempty
    N hN Finset.univ hroots] with field hf
  funext n
  have hn : (selectedPopulationWithParameter m N n (initial, field)).Nonempty := hf initial n
  exact ite_eq_left hn

/-- Complete raw-model endpoint law after local ordering and positive affine
normalization. This composes the two existing actual-process law transfers. -/
theorem endpointTrajectoryLaw_affine_sorted
    (m N : ℕ) (hm : 0 < m) (hcapacity : m ≤ N)
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite)
    (hnonempty : L.raw nonemptySupport = 1)
    (initial : Fin m → ℝ) (a b : ℝ) (ha : 0 < a) :
    (finiteRootStepFieldLaw (L.sorted.map (Step.map (fun x => a * x + b))) m).map
        (fun field n => selectedPopulationEndpointWithParameter m N n
          ((fun r => a * initial r), field)) =
      (finiteRootStepFieldLaw L.raw m).map
        (fun field n => a * selectedPopulationEndpointWithParameter m N n
          (initial, field) + (n : ℝ) * b) := by
  let _ : LinearOrder (Fin N × ℕ) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  rw [endpointTrajectoryLaw_affine_of_nonempty m N hm (lt_of_lt_of_le hm hcapacity)
    L.sorted (L.sorted_ae_isLeftLocallyFinite hfinite)
    (by rw [L.sorted_nonemptySupport, hnonempty]) initial a b ha]
  let transform : (ℕ → ℝ) → ℕ → ℝ := fun v n => a * v n + (n : ℝ) * b
  have ht : Measurable transform := Measurable.of_eval fun n =>
    (measurable_const.mul (measurable_pi_apply n)).add measurable_const
  have he : Measurable (fun (field : StepField (Fin m) ℕ ℝ) n =>
      selectedPopulationEndpointWithParameter m N n (initial, field)) :=
    Measurable.of_eval fun n => (measurable_selectedPopulationEndpointWithParameter m N n).comp
      (measurable_const.prodMk measurable_id)
  have h := congrArg (fun η : Measure (ℕ → ℝ) => η.map transform)
    (endpointTrajectoryLaw_sorted m N L hfinite hcapacity initial)
  simpa only [Measure.map_map ht he, Function.comp_def, transform] using h

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
