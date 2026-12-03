/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Observation.PathLaw

namespace BranchProc

/-!
# Local offspring sorting preserves the actual complete position law

## Public declarations

- `RootIndexed.endpointTrajectoryLaw_sorted`: the existing endpoint trajectory
  under either presentation has the same law, including its zero convention
  at extinction. Capacities and initial sizes may be zero.

- `RootIndexed.selectedPopulationPositionsByRank_law_sorted`: for a raw
  offspring law and its `StepLaw` sorted presentation, the actual complete
  N-selected ordered-position trajectories have the same distribution. The
  initial finite family may have any size at most N. Ties, empty populations
  and infinite offspring are included. Only a.s. finite physical left
  sublevels are assumed; the ordering potential need not equal position.

Each side is the existing full-candidate pre-sampled population process.
Their equality follows from the common position kernel and native trajectory
uniqueness. Sorting the offspring at unchanged old addresses is not asserted
as a pathwise identity, and no recursive tree reindexing is presumed.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

private theorem sorted_leftFinite {ι κ : Type*} [Countable ι] [Countable κ] [LT κ]
    (L : StepLaw ι κ ℝ) (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite) :
    ∀ᵐ ξ ∂L.sorted, ξ.IsLeftLocallyFinite := by
  rw [StepLaw.sorted, ae_map_iff L.ordering.measurable_ordered.aemeasurable
    (Step.measurableSet_isLeftLocallyFinite (ι := κ))]
  filter_upwards [L.ae_domain, hfinite] with ξ hdom hξ
  apply (Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top _).mpr
  intro a
  rw [L.sorted_pointMeasure ξ hdom]
  exact (Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top _).mp hξ a

/-- Local sorting preserves the joint law of all generations and all ordered
positions of the actual selected process, under only left local finiteness. -/
theorem selectedPopulationPositionsByRank_law_sorted
    {Root ι κ : Type*} [Countable Root] [Countable ι] [Countable κ] [LT κ]
    [DecidableEq (RootIndexed.TreeNode Root ι)] [LinearOrder (RootIndexed.TreeNode Root ι)]
    [DecidableEq (RootIndexed.TreeNode Root κ)] [LinearOrder (RootIndexed.TreeNode Root κ)]
    (L : StepLaw ι κ ℝ) [IsProbabilityMeasure L.raw]
    (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite)
    (N : ℕ) [LinearOrder (Fin N × ι)] [LinearOrder (Fin N × κ)]
    (roots : Finset Root) (hroots : roots.card ≤ N) (initial : Root → ℝ) :
    (stepFieldLaw (Root := Root) L.sorted).map
        (fun field n => fun i : Fin N => selectedPopulationPositionsByRank N roots initial n field i.val) =
      (stepFieldLaw (Root := Root) L.raw).map
        (fun field n => fun i : Fin N => selectedPopulationPositionsByRank N roots initial n field i.val) := by
  let _ : LinearOrder Root := LinearOrder.lift'
    (fun r : Root => (r, ([] : List ι))) (fun _ _ h => congrArg Prod.fst h)
  rw [selectedPopulationPositionsByRank_law L.sorted (sorted_leftFinite L hfinite) N roots hroots initial,
    selectedPopulationPositionsByRank_law L.raw hfinite N roots hroots initial]
  simp only [transitionKernel_sorted N L hfinite]

/-- The actual endpoint trajectory has the same law under the original
and locally sorted offspring presentations, including the extinction fallback. -/
theorem endpointTrajectoryLaw_sorted
    (m N : ℕ) [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (Fin N × ℕ)]
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite)
    (hcapacity : m ≤ N) (initial : Fin m → ℝ) :
    (finiteRootStepFieldLaw L.sorted m).map
        (fun field n => selectedPopulationEndpointWithParameter m N n (initial, field)) =
      (finiteRootStepFieldLaw L.raw m).map
        (fun field n => selectedPopulationEndpointWithParameter m N n (initial, field)) := by
  by_cases hN : 0 < N
  · let project : (ℕ → Fin N → Option ℝ) → ℕ → ℝ := fun v n => (v n ⟨0, hN⟩).getD 0
    have hp : Measurable project := Measurable.of_eval fun n =>
      (measurable_optionGetD 0).comp
        ((measurable_pi_apply (⟨0, hN⟩ : Fin N)).comp (measurable_pi_apply n))
    have hpositions : Measurable (fun (field : StepField (Fin m) ℕ ℝ) n => fun i : Fin N =>
        selectedPopulationPositionsByRank N Finset.univ initial n field i.val) :=
      Measurable.of_eval fun n => Measurable.of_eval fun i =>
        (measurable_pi_apply i.val).comp
          (selectedPopulationPositionsByRank_measurable (α := ℕ) N Finset.univ initial n)
    have h := congrArg (fun η : Measure (ℕ → Fin N → Option ℝ) => η.map project)
      (selectedPopulationPositionsByRank_law_sorted L hfinite N Finset.univ
        (by simpa using hcapacity) initial)
    rw [Measure.map_map hp hpositions, Measure.map_map hp hpositions] at h
    have heq : project ∘ (fun (field : StepField (Fin m) ℕ ℝ) n => fun i : Fin N =>
        selectedPopulationPositionsByRank N Finset.univ initial n field i.val) =
          fun field n => selectedPopulationEndpointWithParameter m N n (initial, field) := by
      funext field n
      exact (selectedPopulationEndpointWithParameter_eq_rankZero m N n initial field).symm
    rw [heq] at h
    exact h
  · have hn : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    have hm : m = 0 := Nat.eq_zero_of_le_zero hcapacity
    subst m
    have hend (field : StepField (Fin 0) ℕ ℝ) (n : ℕ) :
        selectedPopulationEndpointWithParameter 0 0 n (initial, field) = 0 := by
      have he : ¬ (selectedPopulationWithParameter 0 0 n (initial, field)).Nonempty := by
        rintro ⟨q, _⟩
        exact Fin.elim0 q.1
      simp only [selectedPopulationEndpointWithParameter, he, ↓reduceDIte]
    have heq : (fun field n => selectedPopulationEndpointWithParameter 0 0 n (initial, field)) =
        fun _ : StepField (Fin 0) ℕ ℝ => fun _ : ℕ => (0 : ℝ) :=
      funext fun field => funext (hend field)
    rw [heq]
    simp

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
