/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Lineage.PreSampled
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.Filtration

namespace BranchProc

/-!
# Pre-sampled lineages in a root-indexed marked forest

## Public declarations

The root, trial, child-slot, and mark types are independent parameters.  Each
root/trial pair carries a pre-sampled causal lineage in the common product
field.

Writing `p_{r,i,n}` for that path, its defining recursion and declaration-time
shift are

\[
|p_{r,i,n}(\omega)|=n,
\qquad
p_{r,i,n+1}(\omega)
=\operatorname{step}_{r,i}\bigl(p_{r,i,n}(\omega),
  \omega(r,p_{r,i,n}(\omega))\bigr),
\qquad
\sigma_{r,i}(\omega)=\tau_{r,i}(\omega)+1.
\]

- `RootIndexed.PreSampledLineages` assigns to each root and trial a causal path
  in the common root-indexed step field; `path_adapted` and
  `path_adapted_of_countable_range` give its generation measurability.
- `RootIndexed.splitDeclaration` records that the mark read at the lineage's
  generation-`n` parent belongs to a specified set. `tau` is the raw candidate
  time and `sigma` is the declaration completion time; they satisfy
  `sigma = tau + 1`.
- `RootIndexed.PreSampledLineages.sigma_eq_tau_add_one` states the time shift
  pointwise:
  `sigma splitMark r i = fun ω => tau splitMark r i ω + 1`.
- `sigma_isStoppingTime`, `sigma_isStoppingTime_of_countable_range`, and
  `all_sigma_isStoppingTime` prove stopping-time measurability of declaration
  times. `tau` itself is the one-generation look-ahead candidate time.
- `first_success_within_isStoppingTime` identifies the first successful
  candidate trial as a stopping time; `successfulWithin_measurable` and
  `failureWithin_measurable` give the generation-measurable success/failure
  events.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

structure RootIndexed.PreSampledLineages
    (Root Trial α X : Type*) [MeasurableSpace X] where
  path : Root → Trial → ℕ → RootIndexed.StepField Root α X → TreeNode α
  step : Root → Trial → TreeNode α × Step α X → TreeNode α
  measurable_step : ∀ r i, Measurable (step r i)
  measurable_root : ∀ r i,
    Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) 0] (path r i 0)
  depth : ∀ r i n ω, (path r i n ω).length = n
  recursion : ∀ r i n ω,
    path r i (n + 1) ω =
      step r i (path r i n ω, ω r (path r i n ω))

theorem RootIndexed.PreSampledLineages.path_adapted_of_countable_range
    {Root Trial α X : Type*} [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (r : Root) (i : Trial)
    (hcount : ∀ n, (Set.range (lineages.path r i n)).Countable) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] (lineages.path r i n) := by
  intro n
  induction n with
  | zero => exact lineages.measurable_root r i
  | succ n ih =>
      have hold : Measurable[RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) (n + 1)]
          (lineages.path r i n) :=
        ih.mono (RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) |>.mono (Nat.le_succ n)) le_rfl
      let chosen : RootIndexed.StepField Root α X → Root × TreeNode α :=
        fun ω => (r, lineages.path r i n ω)
      have hfiber : ∀ p, MeasurableSet[RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) (n + 1)]
          {ω | chosen ω = p} := by
        intro p
        by_cases hp : p.1 = r
        · have heq : {ω | chosen ω = p} =
              {ω | lineages.path r i n ω = p.2} := by
            ext ω
            simp [chosen, Prod.ext_iff, hp, eq_comm]
          rw [heq]
          exact hold (measurableSet_singleton p.2)
        · have heq : {ω | chosen ω = p} = ∅ := by
            ext ω
            simp [chosen, Prod.ext_iff, hp, eq_comm]
          rw [heq]
          exact (RootIndexed.stepFiltration
            (Root := Root) (α := α) (X := X) (n + 1)).measurableSet_empty
      have hmark : Measurable[RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) (n + 1)]
          (fun ω : RootIndexed.StepField Root α X =>
            ω r (lineages.path r i n ω)) := by
        exact RootIndexed.selectedStep_measurable chosen hfiber
          (fun ω => by
            change (lineages.path r i n ω).length < n + 1
            rw [lineages.depth r i n ω]
            omega)
          (by
            apply (hcount n).image (fun u => (r, u)) |>.mono
            rintro p ⟨ω, rfl⟩
            exact ⟨lineages.path r i n ω, ⟨ω, rfl⟩, rfl⟩)
      have hpair : Measurable[RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) (n + 1)]
          (fun ω : RootIndexed.StepField Root α X =>
            (lineages.path r i n ω, ω r (lineages.path r i n ω))) :=
        hold.prodMk hmark
      convert (lineages.measurable_step r i).comp hpair using 1
      funext ω
      exact lineages.recursion r i n ω

theorem RootIndexed.PreSampledLineages.path_adapted
    {Root Trial α X : Type*} [Countable α] [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (r : Root) (i : Trial) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] (lineages.path r i n) :=
  lineages.path_adapted_of_countable_range r i
    (fun n => Set.to_countable (Set.range (lineages.path r i n)))

def RootIndexed.splitDeclaration
    {Root α X : Type*} [MeasurableSpace X]
    (r : Root) (path : ℕ → RootIndexed.StepField Root α X → TreeNode α)
    (splitMark : Set (Step α X)) : ℕ → Set (RootIndexed.StepField Root α X)
  | 0 => ∅
  | n + 1 => {ω | ω r (path n ω) ∈ splitMark}

/-- The raw candidate generation of the first split along a pre-sampled
pre-sampled lineage. At generation `n` this reads the outgoing step at the
generation-`n` parent, so it is a one-generation look-ahead under the domain
flow and is not claimed to be a stopping time. -/
noncomputable def RootIndexed.PreSampledLineages.tau
    {Root Trial α X : Type*} [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (r : Root) (i : Trial) :
    RootIndexed.StepField Root α X → WithTop ℕ :=
  firstDeclaredSuccess (fun n =>
    {ω | ω r (lineages.path r i n ω) ∈ splitMark})

/-- The observable completion generation: a split mark on a parent at
generation `n` is declared at generation `n + 1`. -/
noncomputable def RootIndexed.PreSampledLineages.sigma
    {Root Trial α X : Type*} [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (r : Root) (i : Trial) :
    RootIndexed.StepField Root α X → WithTop ℕ :=
  firstDeclaredSuccess
    (RootIndexed.splitDeclaration r (lineages.path r i) splitMark)

/-- The declared completion time is exactly one generation after the raw
candidate time. Both are evaluated on the same pre-sampled field and the same
pre-sampled lineage, independent of the outcomes of earlier trials. -/
theorem RootIndexed.PreSampledLineages.sigma_eq_tau_add_one
    {Root Trial α X : Type*} [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (r : Root) (i : Trial) :
    lineages.sigma splitMark r i = fun ω => lineages.tau splitMark r i ω + 1 := by
  funext ω
  change firstDeclaredSuccess
      (RootIndexed.splitDeclaration r (lineages.path r i) splitMark) ω =
    firstDeclaredSuccess
      (fun n => {ω | ω r (lineages.path r i n ω) ∈ splitMark}) ω + 1
  have hdecl : RootIndexed.splitDeclaration r (lineages.path r i) splitMark =
      shiftDeclarationByOne
        (fun n => {ω | ω r (lineages.path r i n ω) ∈ splitMark}) := by
    funext n
    cases n <;> rfl
  rw [hdecl]
  exact firstDeclaredSuccess_shiftDeclarationByOne _ _

theorem RootIndexed.PreSampledLineages.sigma_isStoppingTime_of_countable_range
    {Root Trial α X : Type*} [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (hsplit : MeasurableSet splitMark)
    (r : Root) (i : Trial)
    (hcount : ∀ n, (Set.range (lineages.path r i n)).Countable) :
    IsStoppingTime (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X))
      (lineages.sigma splitMark r i) := by
  apply firstDeclaredSuccess_isStoppingTime
  intro n
  cases n with
  | zero => exact (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) 0).measurableSet_empty
  | succ n =>
      have hold :=
        (lineages.path_adapted_of_countable_range r i hcount n).mono
        (RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) |>.mono (Nat.le_succ n)) le_rfl
      let chosen : RootIndexed.StepField Root α X → Root × TreeNode α :=
        fun ω => (r, lineages.path r i n ω)
      have hfiber : ∀ p, MeasurableSet[RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) (n + 1)]
          {ω | chosen ω = p} := by
        intro p
        by_cases hp : p.1 = r
        · have heq : {ω | chosen ω = p} =
              {ω | lineages.path r i n ω = p.2} := by
            ext ω
            simp [chosen, Prod.ext_iff, hp, eq_comm]
          rw [heq]
          exact hold (measurableSet_singleton p.2)
        · have heq : {ω | chosen ω = p} = ∅ := by
            ext ω
            simp [chosen, Prod.ext_iff, hp, eq_comm]
          rw [heq]
          exact (RootIndexed.stepFiltration
            (Root := Root) (α := α) (X := X) (n + 1)).measurableSet_empty
      exact (RootIndexed.selectedStep_measurable chosen hfiber
        (fun ω => by
          change (lineages.path r i n ω).length < n + 1
          rw [lineages.depth r i n ω]
          omega)
        (by
          apply (hcount n).image (fun u => (r, u)) |>.mono
          rintro p ⟨ω, rfl⟩
          exact ⟨lineages.path r i n ω, ⟨ω, rfl⟩, rfl⟩)) hsplit

theorem RootIndexed.PreSampledLineages.sigma_isStoppingTime
    {Root Trial α X : Type*} [Countable α] [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (hsplit : MeasurableSet splitMark)
    (r : Root) (i : Trial) :
    IsStoppingTime (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X))
      (lineages.sigma splitMark r i) :=
  lineages.sigma_isStoppingTime_of_countable_range splitMark hsplit r i
    (fun n => Set.to_countable (Set.range (lineages.path r i n)))

/-- Every root/trial pre-sampled lineage has a stopping-time completion.  The
root and trial indices may range over arbitrary types; countability is needed
only for the child-slot type used to prove path measurability. -/
theorem RootIndexed.PreSampledLineages.all_sigma_isStoppingTime
    {Root Trial α X : Type*} [Countable α] [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (hsplit : MeasurableSet splitMark) :
    ∀ p : Root × Trial,
      IsStoppingTime (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := X))
        (lineages.sigma splitMark p.1 p.2) := by
  rintro ⟨r, i⟩
  exact lineages.sigma_isStoppingTime splitMark hsplit r i

/-- The first successful completion among a countable collection of
root/trial candidates is a stopping time in the common domain filtration.
Each pre-sampled lineage is sampled in advance on the same marked forest, so the
candidate family does not depend on earlier trial outcomes. -/
theorem RootIndexed.PreSampledLineages.first_success_within_isStoppingTime
    {Root Trial α X : Type*} [Countable α] [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (hsplit : MeasurableSet splitMark)
    (test : Root → Trial → ℕ → Set (RootIndexed.StepField Root α X))
    (htest : ∀ r i n, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] (test r i n))
    (candidates : Set (Root × Trial)) (hcandidates : candidates.Countable) :
    IsStoppingTime (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X))
    (firstDeclaredSuccess
        (ProbabilityTheory.Trial.candidateDeclarationWithin
          (fun p => lineages.sigma splitMark p.1 p.2)
          (fun p => ProbabilityTheory.Trial.successAtCompletion
            (lineages.sigma splitMark p.1 p.2) (test p.1 p.2))
          candidates)) := by
  exact @ProbabilityTheory.Trial.first_successful_candidate_within_isStoppingTime
    (RootIndexed.StepField Root α X) _ (Root × Trial)
    (RootIndexed.stepFiltration (Root := Root) (α := α) (X := X))
    (fun p => lineages.sigma splitMark p.1 p.2)
    (fun p n => test p.1 p.2 n)
    (lineages.all_sigma_isStoppingTime splitMark hsplit)
    (fun p n => htest p.1 p.2 n) candidates hcandidates

/-- Success by generation `T` among a countable family of root/trial
pre-sampled lineages is measurable at generation `T`. -/
theorem RootIndexed.PreSampledLineages.successfulWithin_measurable
    {Root Trial α X : Type*} [Countable α] [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (hsplit : MeasurableSet splitMark)
    (test : Root → Trial → ℕ → Set (RootIndexed.StepField Root α X))
    (htest : ∀ r i n, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] (test r i n))
    (candidates : Set (Root × Trial)) (hcandidates : candidates.Countable)
    (T : ℕ) :
    MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) T]
      (ProbabilityTheory.Trial.successfulCandidateWithin
        (fun p => lineages.sigma splitMark p.1 p.2)
        (fun p => ProbabilityTheory.Trial.successAtCompletion
          (lineages.sigma splitMark p.1 p.2) (test p.1 p.2))
        candidates T) :=
  ProbabilityTheory.Trial.successfulCandidateWithin_measurable
    (F := RootIndexed.stepFiltration (Root := Root) (α := α) (X := X))
    (completion := fun p => lineages.sigma splitMark p.1 p.2)
    (success := fun (p : Root × Trial) => ProbabilityTheory.Trial.successAtCompletion
      (lineages.sigma splitMark p.1 p.2) (fun n => test p.1 p.2 n))
    (h := ProbabilityTheory.Trial.successAtCompletion_observable
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := X))
      (fun p => lineages.sigma splitMark p.1 p.2)
      (fun (p : Root × Trial) n => test p.1 p.2 n)
      (lineages.all_sigma_isStoppingTime splitMark hsplit)
      (fun p n => htest p.1 p.2 n))
    (candidates := candidates) (hcandidates := hcandidates) T

/-- Failure of every candidate by generation `T` is measurable at generation
`T` as well. -/
theorem RootIndexed.PreSampledLineages.failureWithin_measurable
    {Root Trial α X : Type*} [Countable α] [MeasurableSpace X]
    (lineages : RootIndexed.PreSampledLineages Root Trial α X)
    (splitMark : Set (Step α X)) (hsplit : MeasurableSet splitMark)
    (test : Root → Trial → ℕ → Set (RootIndexed.StepField Root α X))
    (htest : ∀ r i n, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] (test r i n))
    (candidates : Set (Root × Trial)) (hcandidates : candidates.Countable)
    (T : ℕ) :
    MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) T]
      (ProbabilityTheory.Trial.successfulCandidateWithin
        (fun p => lineages.sigma splitMark p.1 p.2)
        (fun p => ProbabilityTheory.Trial.successAtCompletion
          (lineages.sigma splitMark p.1 p.2) (test p.1 p.2))
        candidates T)ᶜ :=
  (lineages.successfulWithin_measurable splitMark hsplit test htest
    candidates hcandidates T).compl

end ProbabilityTheory.BranchingRandomWalk

end
