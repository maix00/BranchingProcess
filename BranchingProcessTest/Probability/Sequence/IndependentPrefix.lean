/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.IID.Basic
public import BranchProc.Probability.Sequence.Filtration
public import BranchProc.Probability.Sequence.IndependentPrefix

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

example {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n k : ℕ) (hnk : n ≤ k) :
    Indep (MeasurableSpace.comap
        (fun sequence : ℕ → E => sequence k) inferInstance)
      (sequencePrefixFiltration (E := E) n) (iidSequenceLaw ν) := by
  change Indep (MeasurableSpace.comap
      (fun sequence : ℕ → E => sequence k) inferInstance)
    (⨆ j : Fin n,
      MeasurableSpace.comap (fun sequence : ℕ → E => sequence j) inferInstance)
    (iidSequenceLaw ν)
  exact BranchProc.ProbabilityTheory.iIndepFun.indep_coordinatePrefixFiltration_of_le (hindep := (iidSequenceLaw_independent ν))
    (fun j => measurable_pi_apply j) hnk

example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {coordinate : ℕ → Ω → E}
    (hindep : iIndepFun coordinate μ)
    (hmeasurable : ∀ k, Measurable (coordinate k))
    {n k : ℕ} (hnk : n ≤ k) :
    Indep (MeasurableSpace.comap (coordinate k) inferInstance)
      (⨆ j : Fin n, MeasurableSpace.comap (coordinate j) inferInstance) μ :=
  BranchProc.ProbabilityTheory.iIndepFun.indep_coordinatePrefixFiltration_of_le (hindep := hindep) hmeasurable hnk

#print axioms BranchProc.ProbabilityTheory.iIndepFun.indep_coordinatePrefixFiltration_of_le
