/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Population.Candidates.RootIndexed.RealPosition
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic

namespace BranchProc

/-!
# Nonextinction of the actual selected population

## Public declarations

- `RootIndexed.selectedPopulationTotalized_ae_nonempty`: with positive
  capacity and a nonempty finite initial family, a probability offspring law
  supported on nonempty steps with finite physical left sublevels gives
  `P(∀ initial, ∀ n, Zₙ.Nonempty)=1`. Initial size need not equal or be
  bounded by capacity.
  No offspring ordering, slot-zero survival, boundary normalization or moment
  assumption is used. The population is the existing full-candidate process.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Branching.Population

/-- Nonempty offspring and left-finite candidate positions prevent extinction
of the actual N-selection process, without requiring a designated first child. -/
theorem selectedPopulationTotalized_ae_nonempty
    {Root α : Type*} [Countable Root] [Countable α]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hnonempty : μ nonemptySupport = 1)
    (N : ℕ) (hN : 0 < N) (roots : Finset Root) (hroots : roots.Nonempty) :
    ∀ᵐ field ∂stepFieldLaw (Root := Root) μ, ∀ (initial : Root → ℝ) (n : ℕ),
      (selectedPopulationTotalized N roots initial id id n field).Nonempty := by
  have hμ : μ {ξ | ξ.IsLeftLocallyFinite} = 1 := by
    simpa using (ae_mem_iff_measure_eq
      (Step.measurableSet_isLeftLocallyFinite (ι := α)).nullMeasurableSet).mp hfinite
  have hf := stepFieldLaw_ae_all_of_measure_one (Root := Root)
    (Step.measurableSet_isLeftLocallyFinite (ι := α)) μ hμ
  have he := stepFieldLaw_ae_all_of_measure_one (Root := Root)
    nonemptySupport_measurable μ hnonempty
  filter_upwards [hf, he] with field hfield hchild
  intro initial n
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := hroots
    exact ⟨(r, []), mem_initialPopulation_iff.mpr ⟨r, hr, rfl⟩⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨i, hi⟩ := hchild p.1 p.2
    have hcandidate : (childrenAtGeneration n
        (selectedPopulationTotalized N roots initial id id n field) field).Nonempty :=
      ⟨RootIndexed.childAddress p i,
        childAddress_mem_childrenAtGeneration n _ field p hp
          (selectedPopulationTotalized_depth N roots initial id id n field p hp) i hi⟩
    have hgood := childrenAtGeneration_isLowerFiniteBy_of_leftLocallyFinite n
      (selectedPopulationTotalized N roots initial id id n field) field initial
      (fun q _ => hfield q.1 q.2)
    have hspec := selectedPopulationTotalized_succ_spec N roots initial id id n field hgood
    exact hspec.nonempty_of_nonempty_candidates hN hcandidate

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
