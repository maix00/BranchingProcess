/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Selection.Finite.Basic

namespace BranchProc

/-!
# Causal finite-input selection mechanisms

Domain-flow adaptations of finite candidate selection, including the capacity-
`N` interface.

## Public declarations

- The causal finite-input selection is a measurable family
  $R_t(\omega,S)\subseteq S$ for finite candidate sets $S$.
- Its capacity-$N$ version satisfies
  $|R_t(\omega,S)|\le N$ and returns $S$ unchanged when $|S|\le N$.
- Deterministic finite and first-$N$ mechanisms embed into the corresponding
  causal interfaces when their selectors are measurable.
-/

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

@[expose] public section

namespace MeasureTheory.Selection
open _root_.MeasureTheory

open _root_.BranchProc.Combinatorics.Selection

/-- A causal time-dependent selection rule. At each time, the random rule is
measurable for exactly the information domain available at that time. -/
structure CausalFiniteMechanism (Time Ω ι : Type*)
    [MeasurableSpace ι] (ℱ : Time → MeasurableSpace Ω) where
  rule : ∀ t, @RandomFiniteMechanism Ω ι (ℱ t) inferInstance

namespace CausalFiniteMechanism
open _root_.MeasureTheory

variable {Time Ω ι : Type*} [MeasurableSpace ι]
    {ℱ : Time → MeasurableSpace Ω}

/-- The retained candidates at time `t`. -/
def select (R : CausalFiniteMechanism Time Ω ι ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) : Finset ι :=
  @RandomFiniteMechanism.select Ω ι (ℱ t) inferInstance (R.rule t) ω s

theorem select_subset (R : CausalFiniteMechanism Time Ω ι ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) : R.select t ω s ⊆ s :=
  @RandomFiniteMechanism.subset Ω ι (ℱ t) inferInstance (R.rule t) ω s

/-- A causal rule sends an observable candidate population to an observable
retained population in the same information domain. -/
theorem measurable_select (R : CausalFiniteMechanism Time Ω ι ℱ)
    (t : Time) (candidates : Ω → Finset ι)
    (hcandidates : @Measurable Ω (Finset ι) (ℱ t) inferInstance candidates) :
    @Measurable Ω (Finset ι) (ℱ t) inferInstance
      (fun ω => R.select t ω (candidates ω)) :=
  by
    let _ : MeasurableSpace Ω := ℱ t
    exact (R.rule t).measurable_apply candidates hcandidates

/-- A fixed deterministic mechanism is causal for every information domain. -/
def ofDeterministic (M : FiniteMechanism ι) (hM : Measurable M.select) :
  CausalFiniteMechanism Time Ω ι ℱ where
  rule t := @RandomFiniteMechanism.ofDeterministic Ω ι (ℱ t) _ M hM

end CausalFiniteMechanism

/-- A causal random selection rule with the uniform population cap `N`. -/
structure CausalFiniteCapacitySelection (Time Ω ι : Type*) (N : ℕ)
    [MeasurableSpace ι] (ℱ : Time → MeasurableSpace Ω) where
  rule : ∀ t, @RandomFiniteCapacitySelection Ω ι N (ℱ t) inferInstance

namespace CausalFiniteCapacitySelection
open _root_.MeasureTheory

variable {Time Ω ι : Type*} {N : ℕ} [MeasurableSpace ι]
    {ℱ : Time → MeasurableSpace Ω}

def select (R : CausalFiniteCapacitySelection Time Ω ι N ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) : Finset ι :=
  @RandomFiniteMechanism.select Ω ι (ℱ t) inferInstance
    (@RandomFiniteCapacitySelection.toRandomFiniteMechanism Ω ι N (ℱ t) inferInstance
      (R.rule t)) ω s

theorem select_subset (R : CausalFiniteCapacitySelection Time Ω ι N ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) : R.select t ω s ⊆ s :=
  @RandomFiniteMechanism.subset Ω ι (ℱ t) inferInstance
    (@RandomFiniteCapacitySelection.toRandomFiniteMechanism Ω ι N (ℱ t) inferInstance
      (R.rule t)) ω s

theorem select_card_le (R : CausalFiniteCapacitySelection Time Ω ι N ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) :
    (R.select t ω s).card ≤ N :=
  @RandomFiniteCapacitySelection.select_card_le Ω ι N (ℱ t) inferInstance (R.rule t) ω s

@[simp] theorem select_card (R : CausalFiniteCapacitySelection Time Ω ι N ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) :
    (R.select t ω s).card = min N s.card :=
  @RandomFiniteCapacitySelection.card_eq Ω ι N (ℱ t) inferInstance (R.rule t) ω s

theorem select_eq_self_of_card_le (R : CausalFiniteCapacitySelection Time Ω ι N ℱ)
    (t : Time) (ω : Ω) (s : Finset ι) (h : s.card ≤ N) :
    R.select t ω s = s :=
  @RandomFiniteCapacitySelection.select_eq_self_of_card_le Ω ι N (ℱ t) inferInstance
    (R.rule t) ω s h

theorem measurable_select (R : CausalFiniteCapacitySelection Time Ω ι N ℱ)
    (t : Time) (candidates : Ω → Finset ι)
    (hcandidates : @Measurable Ω (Finset ι) (ℱ t) inferInstance candidates) :
    @Measurable Ω (Finset ι) (ℱ t) inferInstance
      (fun ω => R.select t ω (candidates ω)) := by
  let _ : MeasurableSpace Ω := ℱ t
  simpa [select] using
    (@RandomFiniteCapacitySelection.toRandomFiniteMechanism Ω ι N (ℱ t) inferInstance
      (R.rule t)).measurable_apply candidates hcandidates

/-- A deterministic `NSelection` is causal for every information domain. -/
def ofDeterministic (M : FiniteNSelection ι N) (hM : Measurable M.select) :
    CausalFiniteCapacitySelection Time Ω ι N ℱ where
  rule t := @RandomFiniteCapacitySelection.ofDeterministic Ω ι N (ℱ t) _ M hM

end CausalFiniteCapacitySelection

end MeasureTheory.Selection

end
