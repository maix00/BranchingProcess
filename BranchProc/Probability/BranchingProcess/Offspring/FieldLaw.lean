/-
Copyright (c) 2026 WANG Yiyang.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Combinatorics.BranchingWalk.StepField
public import Mathlib.Probability.Independence.InfinitePi
public import BranchProc.Probability.BranchingProcess.Offspring.Map

namespace BranchProc

/-!
# Independent fields of offspring configurations

The generic branching-process construction samples one complete child-slot
configuration independently at every Ulam--Harris address. It is independent
of spatial positions and applies to marked and unmarked configurations alike.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw`:
  the product measure $\bigotimes_{u\in\mathcal U_\alpha}\mu$ on fields of
  offspring configurations indexed by Ulam--Harris addresses.
- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw.isProbabilityMeasure`:
  this field law is a probability measure whenever its one-address law is.
- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw_coordinate`:
  each address coordinate has marginal law $\mu$.
- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw_independent`:
  the coordinate family is mutually independent under the product law.
- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw_injective_coordinates_independent`:
  coordinates selected by an injective address map remain mutually
  independent.
- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw_injective_coordinates_comp_independent`:
  measurable observations of those injectively selected coordinates remain
  mutually independent.
- `BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw_mapMarks`:
  the pushforward of the field law by the coordinatewise mark map equals the
  field law built from the one-configuration pushforward.
- `BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.fieldLaw`:
  the probability-measure version of the independently sampled field.
- `BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.fieldLaw_toMeasure`:
  its underlying measure is `offspringFieldLaw`.
- `BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.fieldLaw_coordinate`:
  every address has the original configuration law as its marginal.
- `BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.fieldLaw_mapMarks`:
  mapping child marks commutes with forming the probability-measure field law.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingProcess
open _root_.ProbabilityTheory

/-- The law of an independently sampled offspring configuration at every
Ulam--Harris address. -/
noncomputable def offspringFieldLaw {α Mark : Type*} [MeasurableSpace Mark]
    (μ : Measure (Combinatorics.Branching.Step α Mark)) :
    Measure (Combinatorics.Branching.StepField α Mark) :=
  Measure.infinitePi (fun _ : Combinatorics.UlamHarris.TreeNode α => μ)

instance offspringFieldLaw.isProbabilityMeasure {α Mark : Type*}
    [MeasurableSpace Mark] (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (offspringFieldLaw μ) := by
  unfold offspringFieldLaw
  infer_instance

/-- Every address has the prescribed offspring-configuration marginal. -/
theorem offspringFieldLaw_coordinate {α Mark : Type*} [MeasurableSpace Mark]
    (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ] (u : Combinatorics.UlamHarris.TreeNode α) :
    (offspringFieldLaw μ).map (fun field => field u) = μ := by
  unfold offspringFieldLaw
  exact Measure.infinitePi_map_eval (fun _ : Combinatorics.UlamHarris.TreeNode α => μ) u

/-- Configurations sampled at distinct addresses are mutually independent. -/
theorem offspringFieldLaw_independent {α Mark : Type*}
    [MeasurableSpace Mark]
    (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ] :
    iIndepFun
      (fun u (field : Combinatorics.Branching.StepField α Mark) => field u)
      (offspringFieldLaw μ) := by
  unfold offspringFieldLaw
  simpa using (iIndepFun_infinitePi
    (P := fun _ : Combinatorics.UlamHarris.TreeNode α => μ)
    (X := fun _ => id) (fun _ => measurable_id))

/-- Restricting an independent offspring field to distinct addresses preserves
independence. The index type of the selected addresses needs no measurable
structure: only injectivity matters. -/
theorem offspringFieldLaw_injective_coordinates_independent
    {α Mark ι : Type*} [MeasurableSpace Mark]
    (μ : Measure (Combinatorics.Branching.Step α Mark)) [IsProbabilityMeasure μ]
    (f : ι → Combinatorics.UlamHarris.TreeNode α)
    (hf : Function.Injective f) :
    iIndepFun (fun i (field : Combinatorics.Branching.StepField α Mark) =>
      field (f i)) (offspringFieldLaw μ) :=
  (offspringFieldLaw_independent μ).precomp hf

/-- Measurable observations of an injectively selected family of offspring
configurations remain independent. -/
theorem offspringFieldLaw_injective_coordinates_comp_independent
    {α Mark ι : Type*} [MeasurableSpace Mark]
    (μ : Measure (Combinatorics.Branching.Step α Mark)) [IsProbabilityMeasure μ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (f : ι → Combinatorics.UlamHarris.TreeNode α)
    (hf : Function.Injective f)
    (g : ∀ i, Combinatorics.Branching.Step α Mark → β i)
    (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (field : Combinatorics.Branching.StepField α Mark) =>
      g i (field (f i))) (offspringFieldLaw μ) :=
  (offspringFieldLaw_injective_coordinates_independent μ f hf).comp
    (fun i => g i) hg

/-- Mapping child marks commutes with the independent product construction. -/
theorem offspringFieldLaw_mapMarks {α Mark Mark' : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Mark']
    (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ] (f : Mark → Mark') (hf : Measurable f) :
    (offspringFieldLaw μ).map (Combinatorics.Branching.StepField.map f) =
      offspringFieldLaw (μ.map (Combinatorics.Branching.Step.map f)) := by
  unfold offspringFieldLaw
  rw [← Measure.infinitePi_map_pi
    (μ := fun _ : Combinatorics.UlamHarris.TreeNode α => μ)
    (f := fun _ => Combinatorics.Branching.Step.map f)
    (hf := fun _ => Combinatorics.Branching.Step.map_measurable hf)]
  rfl

namespace OffspringConfigurationLaw
open _root_.ProbabilityTheory

/-- Independently sample one offspring configuration at every Ulam--Harris
address. -/
noncomputable def fieldLaw {ι Mark : Type*} [MeasurableSpace Mark]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark) :
    ProbabilityMeasure (Combinatorics.Branching.StepField ι Mark) :=
  ⟨ProbabilityTheory.BranchingProcess.offspringFieldLaw
    (μ : Measure (Combinatorics.Branching.Step ι Mark)), inferInstance⟩

@[simp] theorem fieldLaw_toMeasure {ι Mark : Type*} [MeasurableSpace Mark]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark) :
    (μ.fieldLaw : Measure (Combinatorics.Branching.StepField ι Mark)) =
      ProbabilityTheory.BranchingProcess.offspringFieldLaw
        (μ : Measure (Combinatorics.Branching.Step ι Mark)) := rfl

/-- The configuration at every address has the prescribed offspring law. -/
theorem fieldLaw_coordinate {ι Mark : Type*} [MeasurableSpace Mark]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark)
    (u : Combinatorics.UlamHarris.TreeNode ι) :
    (μ.fieldLaw : Measure (Combinatorics.Branching.StepField ι Mark)).map
      (fun field => field u) =
        (μ : Measure (Combinatorics.Branching.Step ι Mark)) := by
  rw [fieldLaw_toMeasure]
  exact ProbabilityTheory.BranchingProcess.offspringFieldLaw_coordinate
    (μ : Measure (Combinatorics.Branching.Step ι Mark)) u

/-- Mapping child marks commutes with the independent configuration-field
construction. -/
theorem fieldLaw_mapMarks {ι Mark Mark' : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Mark']
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark)
    (f : Mark → Mark') (hf : Measurable f) :
    (μ.mapMarks f hf).fieldLaw =
      (μ.fieldLaw).map (Combinatorics.Branching.StepField.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ProbabilityTheory.BranchingProcess.offspringFieldLaw
      (μ.mapMarks f hf : Measure (Combinatorics.Branching.Step ι Mark')) =
    (ProbabilityTheory.BranchingProcess.offspringFieldLaw
      (μ : Measure (Combinatorics.Branching.Step ι Mark))).map
      (Combinatorics.Branching.StepField.map f)
  rw [mapMarks_toMeasure]
  exact (ProbabilityTheory.BranchingProcess.offspringFieldLaw_mapMarks
    (μ : Measure (Combinatorics.Branching.Step ι Mark)) f hf).symm

end OffspringConfigurationLaw

end ProbabilityTheory.BranchingProcess

end
