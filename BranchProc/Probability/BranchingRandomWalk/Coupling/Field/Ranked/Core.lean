/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.Rank.Field
public import BranchProc.Probability.BranchingRandomWalk.Step.Field.Update
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.GenerationUpdate

namespace BranchProc

/-!
# Recursive rank-matched step fields

At stage `n + 1`, the selected-BRW steps are installed at equal-rank
n-selected-BRW particles of generation `n`, and only coordinates of address
depth `n` are changed. Earlier coordinates therefore remain stable.
Population and order-key functionals stay abstract; the selected branching
walk is one application.

Writing `F_n` for `rankInstalledField`, its recursion is

\[
F_0(\omega)=\mathrm{fallback}(\omega),\qquad
F_{n+1}(\omega)=\mathrm{updateGeneration}_n
  (\mathrm{rankInstalledStepField}_n(F_n,\omega),F_n(\omega)).
\]

## Public declarations

* `RootIndexed.rankInstalledField` recursively constructs the field obtained
  by installing selected-BRW steps at equal-rank n-selected-BRW particles,
  generation by generation.
* `RootIndexed.rankInstalledField_succ_apply_of_lt` states that a coordinate
  of depth less than `n` is unchanged at stage `n + 1`.
* `RootIndexed.rankInstalledField_succ_apply_matchByRankOrSelf` identifies
  the stage-`n + 1` coordinate at a matched parent and child slot with the
  selected-BRW field's coordinate.
* `RootIndexed.rankInstalledField_apply_stable` and
  `RootIndexed.rankInstalledField_apply_of_le_length` give the resulting
  stabilization identities for a fixed coordinate and for every stage at
  or beyond its address depth.
* `RootIndexed.selectedPopulation_rankInstalledField_succ` proves that the
  selected population through generation `n` is unchanged by the next
  installation step.
* `RootIndexed.rankInstalledField_measurable` proves stagewise field
  measurability, `Measurable(F_n)`, from the recursive support and coordinate hypotheses;
  `RootIndexed.rankInstalledField_measurable_of_stages` assembles those
  hypotheses over all stages.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Coupling
open _root_.ProbabilityTheory


open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection

variable {Ω Root α X Value : Type*}

/-- Recursively install selectedBRWPopulation steps at equal-rank nSelectedBRWPopulation particles.  The
population and nSelectedBRWPopulation-value arguments are evaluated on the field constructed
at the preceding stage. -/
noncomputable def RootIndexed.rankInstalledField
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X) :
    ℕ → Ω → RootIndexed.StepField Root α X
  | 0 => fallback
  | n + 1 => fun ω =>
      let prior := RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
        selectedBRWPopulation nSelectedBRWPopulation selectedBRWStepField fallback n
      let installed := RootIndexed.rankInstalledStepField
        (selectedBRWPopulationOrderKey n) (fun sample => nSelectedBRWPopulationOrderKey n sample (prior sample))
        (selectedBRWPopulation n) (fun sample => nSelectedBRWPopulation n sample (prior sample))
        selectedBRWStepField prior ω
      Combinatorics.Branching.RootIndexed.StepField.updateGeneration
        n installed (prior ω)

@[simp] theorem RootIndexed.rankInstalledField_zero
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (ω : Ω) :
    RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
      selectedBRWStepField fallback 0 ω = fallback ω :=
  rfl

@[simp] theorem RootIndexed.rankInstalledField_succ
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (n : ℕ) (ω : Ω) :
    RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback (n + 1) ω =
      Combinatorics.Branching.RootIndexed.StepField.updateGeneration n
        (RootIndexed.rankInstalledStepField
          (selectedBRWPopulationOrderKey n)
          (fun sample => nSelectedBRWPopulationOrderKey n sample
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              selectedBRWStepField fallback n sample))
          (selectedBRWPopulation n)
          (fun sample => nSelectedBRWPopulation n sample
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              selectedBRWStepField fallback n sample))
          selectedBRWStepField
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            selectedBRWStepField fallback n) ω)
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback n ω) :=
  rfl

/-- A successor stage agrees with the preceding stage at every earlier
address depth. -/
theorem RootIndexed.rankInstalledField_succ_apply_of_lt
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (n : ℕ) (ω : Ω) (r : Root) (u : TreeNode α)
    (hu : u.length < n) :
    RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback (n + 1) ω r u =
      RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω r u := by
  rw [RootIndexed.rankInstalledField_succ]
  exact Combinatorics.Branching.StepField.updateGeneration_of_lt n _ _ u hu

/-- The successor stage contains the exact selectedBRWPopulation step at the equal-rank
nSelectedBRWPopulation parent. -/
theorem RootIndexed.rankInstalledField_succ_apply_matchByRankOrSelf
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (n : ℕ) (ω : Ω)
    (hcard : (selectedBRWPopulation n ω).card ≤
      (nSelectedBRWPopulation n ω (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω)).card)
    (hnSelectedBRWPopulationDepth : ∀ q ∈ nSelectedBRWPopulation n ω
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback n ω), q.2.length = n)
    {p : RootIndexed.TreeNode Root α} (hp : p ∈ selectedBRWPopulation n ω) :
    let prior := RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
      selectedBRWStepField fallback n ω
    let q := matchByRankOrSelf (selectedBRWPopulationOrderKey n ω) (nSelectedBRWPopulationOrderKey n ω prior)
      (selectedBRWPopulation n ω) (nSelectedBRWPopulation n ω prior) hcard p
    RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback (n + 1) ω q.1 q.2 =
      selectedBRWStepField ω p.1 p.2 := by
  dsimp only
  let prior := RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
    selectedBRWStepField fallback n ω
  let q := matchByRankOrSelf (selectedBRWPopulationOrderKey n ω) (nSelectedBRWPopulationOrderKey n ω prior)
    (selectedBRWPopulation n ω) (nSelectedBRWPopulation n ω prior) hcard p
  have hqmem : q ∈ nSelectedBRWPopulation n ω prior := by
    exact matchByRankOrSelf_mem (selectedBRWPopulationOrderKey n ω) (nSelectedBRWPopulationOrderKey n ω prior)
      (selectedBRWPopulation n ω) (nSelectedBRWPopulation n ω prior) hcard hp
  have hqdepth : q.2.length = n := hnSelectedBRWPopulationDepth q hqmem
  rw [RootIndexed.rankInstalledField_succ]
  change (if q.2.length = n then
      RootIndexed.rankInstalledStepField
        (selectedBRWPopulationOrderKey n)
        (fun sample => nSelectedBRWPopulationOrderKey n sample
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            selectedBRWStepField fallback n sample))
        (selectedBRWPopulation n)
        (fun sample => nSelectedBRWPopulation n sample
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            selectedBRWStepField fallback n sample))
        selectedBRWStepField
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback n) ω q.1 q.2
    else prior q.1 q.2) = selectedBRWStepField ω p.1 p.2
  rw [ite_eq_left hqdepth]
  exact RootIndexed.rankInstalledStepField_matchByRankOrSelf
    (selectedBRWPopulationOrderKey n)
    (fun sample => nSelectedBRWPopulationOrderKey n sample
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n sample))
    (selectedBRWPopulation n)
    (fun sample => nSelectedBRWPopulation n sample
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n sample))
    ω hcard
    selectedBRWStepField
    (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
      selectedBRWStepField fallback n) hp

/-- All stages after `m` retain the coordinate installed at depth below `m`.
This is the persistence property needed to pass from finite-stage fields to a
single recursively coupled field. -/
theorem RootIndexed.rankInstalledField_apply_stable
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (ω : Ω) (r : Root) (u : TreeNode α) {m n : ℕ}
    (hmn : m ≤ n) (hu : u.length < m) :
    RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω r u =
      RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback m ω r u := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [RootIndexed.rankInstalledField_succ_apply_of_lt
        selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation selectedBRWStepField fallback n ω r u
        (lt_of_lt_of_le hu hmn), ih]

/-- Before stage `n` is installed, every coordinate at depth at least `n`
still comes from the original fallback field. -/
theorem RootIndexed.rankInstalledField_apply_of_le_length
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (n : ℕ) (ω : Ω) (r : Root) (u : TreeNode α)
    (hu : n ≤ u.length) :
    RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω r u =
      fallback ω r u := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [RootIndexed.rankInstalledField_succ]
      have hne : u.length ≠ n := by omega
      rw [Combinatorics.Branching.RootIndexed.StepField.updateGeneration_apply,
        ite_eq_right hne]
      exact ih (Nat.le_trans (Nat.le_succ n) hu)

/-- A generation-local rank installation does not change the nSelectedBRWPopulation selected
population that supplied its parent generation. -/
theorem RootIndexed.selectedPopulation_rankInstalledField_succ
    {Position : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : X → Position) (φ : Position → Value)
    (hadmits : ∀ (k : ℕ) (β : RootIndexed.StepField Root α X)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (RootIndexed.observedPositionAtGeneration initial d φ (k + 1) β)
        (Combinatorics.Branching.Population.childrenAtGeneration k parents β))
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (n : ℕ) (ω : Ω) :
    RootIndexed.selectedPopulation N roots initial d φ hadmits n
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback (n + 1) ω) =
      RootIndexed.selectedPopulation N roots initial d φ hadmits n
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback n ω) := by
  rw [RootIndexed.rankInstalledField_succ]
  exact RootIndexed.selectedPopulation_updateGeneration N roots initial d φ
    hadmits n _ _

/-- Every finite stage of the recursively rank-installed field is measurable.
Countability is localized to the actual ranges of the two random finite
populations used at each stage. -/
theorem RootIndexed.rankInstalledField_measurable
    [MeasurableSpace Ω] [MeasurableSpace X]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (hselectedBRWPopulationFiber : ∀ n s, MeasurableSet {ω | selectedBRWPopulation n ω = s})
    (hselectedBRWPopulationRange : ∀ n, (Set.range (selectedBRWPopulation n)).Countable)
    (hnSelectedBRWPopulationFiber : ∀ n (prior : Ω → RootIndexed.StepField Root α X),
      Measurable prior → ∀ s, MeasurableSet {ω | nSelectedBRWPopulation n ω (prior ω) = s})
    (hnSelectedBRWPopulationRange : ∀ n (prior : Ω → RootIndexed.StepField Root α X),
      Measurable prior → (Set.range fun ω => nSelectedBRWPopulation n ω (prior ω)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ n p q, Measurable fun ω =>
      valueKey (selectedBRWPopulationOrderKey n ω) q < valueKey (selectedBRWPopulationOrderKey n ω) p)
    (hnSelectedBRWPopulationOrderKeyMeasurable : ∀ n (prior : Ω → RootIndexed.StepField Root α X),
      Measurable prior → ∀ p q, Measurable fun ω =>
        valueKey (nSelectedBRWPopulationOrderKey n ω (prior ω)) q <
          valueKey (nSelectedBRWPopulationOrderKey n ω (prior ω)) p)
    (hselectedBRWStepMeasurable : Measurable selectedBRWStepField)
    (hfallback : Measurable fallback) :
    ∀ n, Measurable fun ω =>
      RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω := by
  intro n
  induction n with
  | zero => simpa using hfallback
  | succ n ih =>
      rw [show n + 1 = Nat.succ n by rfl]
      change Measurable fun ω =>
        Combinatorics.Branching.RootIndexed.StepField.updateGeneration n
          (RootIndexed.rankInstalledStepField
            (selectedBRWPopulationOrderKey n)
            (fun sample => nSelectedBRWPopulationOrderKey n sample
              (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
                selectedBRWStepField fallback n sample))
            (selectedBRWPopulation n)
            (fun sample => nSelectedBRWPopulation n sample
              (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
                selectedBRWStepField fallback n sample))
            selectedBRWStepField
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              selectedBRWStepField fallback n) ω)
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            selectedBRWStepField fallback n ω)
      apply RootIndexed.StepField.updateGeneration_measurable
      · apply RootIndexed.rankInstalledStepField_measurable
        · exact hselectedBRWPopulationFiber n
        · exact hselectedBRWPopulationRange n
        · exact hnSelectedBRWPopulationFiber n _ ih
        · exact hnSelectedBRWPopulationRange n _ ih
        · exact hselectedBRWPopulationOrderKeyMeasurable n
        · exact hnSelectedBRWPopulationOrderKeyMeasurable n _ ih
        · intro p
          fun_prop
        · intro q
          fun_prop
      · exact ih

/-- A recursively matched field is measurable when the population and key
data needed at each actual preceding stage are measurable.  Unlike
`rankInstalledField_measurable`, this interface does not quantify over unrelated
candidate preceding fields. -/
theorem RootIndexed.rankInstalledField_measurable_of_stages
    [MeasurableSpace Ω] [MeasurableSpace X]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (selectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (nSelectedBRWPopulationOrderKey : ℕ → Ω → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (nSelectedBRWPopulation : ℕ → Ω → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α))
    (selectedBRWStepField fallback : Ω → RootIndexed.StepField Root α X)
    (hselectedBRWPopulationFiber : ∀ n s, MeasurableSet {ω | selectedBRWPopulation n ω = s})
    (hselectedBRWPopulationRange : ∀ n, (Set.range (selectedBRWPopulation n)).Countable)
    (hnSelectedBRWPopulationFiber : ∀ n s, MeasurableSet {ω | nSelectedBRWPopulation n ω
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω) = s})
    (hnSelectedBRWPopulationRange : ∀ n, (Set.range fun ω => nSelectedBRWPopulation n ω
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ n p q, Measurable fun ω =>
      valueKey (selectedBRWPopulationOrderKey n ω) q < valueKey (selectedBRWPopulationOrderKey n ω) p)
    (hnSelectedBRWPopulationOrderKeyMeasurable : ∀ n p q, Measurable fun ω =>
      valueKey (nSelectedBRWPopulationOrderKey n ω
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback n ω)) q <
      valueKey (nSelectedBRWPopulationOrderKey n ω
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          selectedBRWStepField fallback n ω)) p)
    (hselectedBRWStepMeasurable : Measurable selectedBRWStepField)
    (hfallback : Measurable fallback) :
    ∀ n, Measurable fun ω =>
      RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        selectedBRWStepField fallback n ω := by
  intro n
  induction n with
  | zero => simpa using hfallback
  | succ n ih =>
      rw [show n + 1 = Nat.succ n by rfl]
      change Measurable fun ω =>
        Combinatorics.Branching.RootIndexed.StepField.updateGeneration n
          (RootIndexed.rankInstalledStepField
            (selectedBRWPopulationOrderKey n)
            (fun sample => nSelectedBRWPopulationOrderKey n sample
              (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
                selectedBRWStepField fallback n sample))
            (selectedBRWPopulation n)
            (fun sample => nSelectedBRWPopulation n sample
              (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
                selectedBRWStepField fallback n sample))
            selectedBRWStepField
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              selectedBRWStepField fallback n) ω)
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            selectedBRWStepField fallback n ω)
      apply RootIndexed.StepField.updateGeneration_measurable
      · apply RootIndexed.rankInstalledStepField_measurable
        · exact hselectedBRWPopulationFiber n
        · exact hselectedBRWPopulationRange n
        · exact hnSelectedBRWPopulationFiber n
        · exact hnSelectedBRWPopulationRange n
        · exact hselectedBRWPopulationOrderKeyMeasurable n
        · exact hnSelectedBRWPopulationOrderKeyMeasurable n
        · intro p
          fun_prop
        · intro q
          fun_prop
      · exact ih

end ProbabilityTheory.BranchingRandomWalk.Coupling
