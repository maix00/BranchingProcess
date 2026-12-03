/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SplitTime.Basic
public import BranchProc.Combinatorics.BranchingWalk.Step.Selection.Split
public import BranchProc.MeasureTheory.BranchingWalk.Step.Selection.Split
public import BranchProc.MeasureTheory.BranchingWalk.Step.Selection.Slot

namespace BranchProc


/-!
# Finite selected-population growth trials

This module defines split marks and the event for a finite trial of the
recursively selected population. Ordered selected-slot operations belong to
`BranchProc.Combinatorics.Branching.Step.FiniteSelection`.

## Public declarations

Writing \(P_j(\omega)=\operatorname{population}(R,j,\omega)\), a finite
growth trial succeeds when its endpoint population is in the prescribed
window and every earlier positive-age population remains nonempty and below
the upper threshold:

\[\ell\le |P_T(\omega)|\le u,\qquad
  0<|P_j(\omega)|<u\quad(1\le j<T).\]

* `Combinatorics.Branching.Step.FiniteSelection.splitBy R =
  {ξ | 2 ≤ (R ξ).card}` records split marks; its combinatorial definition and
  measurability interface are owned by branching-step selection modules.
* `growthTrialSuccess R lower upper duration ω` states that the endpoint
  population size lies in `[lower, upper]` and each earlier positive-age size
  lies in `(0, upper)`. `growthTrialSuccess_measurable` places this event in the
  generation-`duration` domain filtration. Under binary reproduction and
  nonempty selected families, `growthTrialSuccess_of_population_ge_lower`
  derives this event from `lower ≤ (Selection.Stepwise.population R duration ω).card`
  and `2 ^ duration ≤ upper`.
* `growthTrialSuccess_of_positive_terminal_population`: if offspring
  counts are at most two, $0<m\le |P_d|$, and $2^d\le U$, then
  $0<|P_j|<U$ for $0<j<d$ and $|P_d|\le U$.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.MeasureTheory

attribute [local instance] Classical.propDecidable Classical.decEq

/-- The event for a finite growth trial. The endpoint has population in
`[lower, upper]`; at every earlier positive age the process is nonempty and
has population strictly below `upper`. -/
def growthTrialSuccess {α X : Type*} (R : Step.FiniteSelection α X)
    (lower upper duration : ℕ) (ω : Mark α (Step α X)) : Prop :=
    lower ≤ (Selection.Stepwise.population R duration ω).card ∧
    (Selection.Stepwise.population R duration ω).card ≤ upper ∧
    ∀ k : Fin (duration - 1),
      0 < (Selection.Stepwise.population R (k.val + 1) ω).card ∧
        (Selection.Stepwise.population R (k.val + 1) ω).card < upper

theorem growthTrialSuccess_measurable {α X : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace X] (R : Step.FiniteSelection α X)
    (hR : Measurable R.select) (lower upper duration : ℕ) :
    MeasurableSet[generationFiltration (M := Step α X) duration]
      {ω | growthTrialSuccess R lower upper duration ω} := by
  have hcard (k : ℕ) : Measurable[generationFiltration (M := Step α X) k]
      (fun ω => (Selection.Stepwise.population R k ω).card) := by
    exact (measurable_of_countable fun s : Finset (TreeNode α) => s.card).comp
      (Selection.Stepwise.population_adapted R hR k)
  have hend := hcard duration
  have hendlo : MeasurableSet[generationFiltration (M := Step α X) duration]
      {ω | lower ≤ (Selection.Stepwise.population R duration ω).card} :=
    hend measurableSet_Ici
  have hendhi : MeasurableSet[generationFiltration (M := Step α X) duration]
      {ω | (Selection.Stepwise.population R duration ω).card ≤ upper} :=
    hend measurableSet_Iic
  have hinterEq :
      {ω | ∀ k : Fin (duration - 1),
        0 < (Selection.Stepwise.population R (k.val + 1) ω).card ∧
          (Selection.Stepwise.population R (k.val + 1) ω).card < upper} =
        ⋂ k : Fin (duration - 1),
          {ω | 0 < (Selection.Stepwise.population R (k.val + 1) ω).card ∧
            (Selection.Stepwise.population R (k.val + 1) ω).card < upper} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  have hinter : MeasurableSet[generationFiltration (M := Step α X) duration]
      {ω | ∀ k : Fin (duration - 1),
        0 < (Selection.Stepwise.population R (k.val + 1) ω).card ∧
          (Selection.Stepwise.population R (k.val + 1) ω).card < upper} := by
    rw [hinterEq]
    apply MeasurableSet.iInter
    intro k
    have hlocal := hcard (k.val + 1)
    have hle : k.val + 1 ≤ duration := by omega
    have hglobal : Measurable[generationFiltration (M := Step α X) duration]
        (fun ω => (Selection.Stepwise.population R (k.val + 1) ω).card) :=
      hlocal.mono (generationFiltration (M := Step α X) |>.mono hle) le_rfl
    have hpos : MeasurableSet[generationFiltration (M := Step α X) duration]
        {ω | 0 < (Selection.Stepwise.population R (k.val + 1) ω).card} :=
      hglobal measurableSet_Ioi
    have hcap : MeasurableSet[generationFiltration (M := Step α X) duration]
        {ω | (Selection.Stepwise.population R (k.val + 1) ω).card < upper} :=
      hglobal measurableSet_Iio
    exact hpos.inter hcap
  exact hendlo.inter (hendhi.inter hinter)

private lemma growthTrialSuccess_of_nonempty_generations
    {α X : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    [OrderBot α] [NoMaxOrder α]
    (S : Step.FiniteSelection α X) (hcapacity : ∀ ξ, (S ξ).card ≤ 2)
    (ω : Mark α (Step α X))
    (lower duration upper : ℕ) (hupper : 2 ^ duration ≤ upper)
    (hpop : ∀ n ≤ duration, (Selection.Stepwise.population S n ω).Nonempty)
    (hlower : lower ≤ (Selection.Stepwise.population S duration ω).card) :
    growthTrialSuccess S lower upper duration ω := by
  have hcardBound : ∀ n, (Selection.Stepwise.population S n ω).card ≤ 2 ^ n := by
    intro n
    exact Selection.Stepwise.population_card_le S 2 hcapacity ω n
  have hendpointUpper :
      (Selection.Stepwise.population S duration ω).card ≤ upper :=
    (hcardBound duration).trans hupper
  refine ⟨hlower, hendpointUpper, ?_⟩
  intro k
  have hage : k.val + 1 < duration := by omega
  have hpow : 2 ^ (k.val + 1) < 2 ^ duration :=
    Nat.pow_lt_pow_right (by decide) hage
  have hsmall :
      (Selection.Stepwise.population S (k.val + 1) ω).card < upper := by
    exact (hcardBound (k.val + 1)).trans_lt (hpow.trans_le hupper)
  exact ⟨Finset.card_pos.mpr (hpop _ hage.le), hsmall⟩

/-- If every one-step selected family is nonempty and reproduction is binary,
then an endpoint lower bound makes the entire finite growth trial successful.
-/
theorem growthTrialSuccess_of_population_ge_lower
    {α X : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    [OrderBot α] [NoMaxOrder α]
    (S : Step.FiniteSelection α X) (hcapacity : ∀ ξ, (S ξ).card ≤ 2)
    (ω : Mark α (Step α X))
    (hmarks : ∀ u : TreeNode α, (S (ω u)).Nonempty)
    (lower duration upper : ℕ) (hupper : 2 ^ duration ≤ upper)
    (hlower : lower ≤ (Selection.Stepwise.population S duration ω).card) :
    growthTrialSuccess S lower upper duration ω := by
  exact growthTrialSuccess_of_nonempty_generations S hcapacity ω lower duration upper hupper
    (fun _ _ => Selection.Stepwise.population_nonempty_of_all_selected_marks_nonempty S ω hmarks _)
    hlower

/-- Reaching a positive terminal population implies nonextinction at all
earlier ages, including for selectors that may have zero offspring. -/
theorem growthTrialSuccess_of_positive_terminal_population
    {α X : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    [OrderBot α] [NoMaxOrder α]
    (S : Step.FiniteSelection α X) (hcapacity : ∀ ξ, (S ξ).card ≤ 2)
    (ω : Mark α (Step α X)) (lower duration upper : ℕ)
    (hlower : 0 < lower) (hupper : 2 ^ duration ≤ upper)
    (hterminal : lower ≤ (Selection.Stepwise.population S duration ω).card) :
    growthTrialSuccess S lower upper duration ω := by
  apply growthTrialSuccess_of_nonempty_generations S hcapacity ω lower duration upper hupper
    _ hterminal
  intro n hn
  have hfinal := Finset.card_pos.mp (hlower.trans_le hterminal)
  have hback (k : ℕ) :
      (Selection.Stepwise.population S (n + k) ω).Nonempty →
        (Selection.Stepwise.population S n ω).Nonempty := by
    induction k with
    | zero => simpa
    | succ k ih =>
      intro hk
      exact ih (Selection.Stepwise.population_nonempty_of_succ_nonempty S ω (n + k) hk)
  apply hback (duration - n)
  simpa only [Nat.add_sub_of_le hn] using hfinal


end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial
