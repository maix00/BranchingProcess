/-
Copyright (c) 2026 WANG Yiyang.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Combinatorics.BranchingWalk.Basic.BranchingWalk

namespace BranchProc

/-!
# Branching as the unmarked branching-walk specialization

The unmarked process is the branching-walk model with singleton root marks,
child marks, and positions. Packaging a singleton-mark step field preserves
that field at the unique root:

\[
\operatorname{RootIndexed.Process}(Root,\alpha)
=\operatorname{BranchingWalk}(Root,\alpha,\mathrm{PUnit},\mathrm{PUnit}),
\qquad
\operatorname{Process}(\alpha)
=\operatorname{RootIndexed.Process}(\mathrm{PUnit},\alpha),
\]
\[
(\operatorname{branchingOfStepField}(\beta)).\operatorname{step}(*)=\beta,
\qquad
(\operatorname{branchingOfStepField}(\beta)).\operatorname{initial}(*)=*.
\]

## Public declarations

* `Combinatorics.Branching.RootIndexed.Process Root α` and
  `Combinatorics.Branching.Process α` are the root-indexed and single-root
  specializations of `BranchingWalk` with both mark types equal to `PUnit`.
* `Combinatorics.Branching.branchingOfStepField β` packages a unit-marked step
  field as a single-root process;
  `BranchProc.Combinatorics.Branching.branchingOfStepField_step` recovers its step field,
  and `BranchProc.Combinatorics.Branching.measurable_branchingOfStepField` proves the
  packaging map measurable.

`RootIndexed.Process Root α` is exactly a root-indexed branching walk whose
mark type is `PUnit`. Thus it retains child presence and genealogy and carries
no spatial displacement. `Process α` is its single-root case. Trees are a
further projection of these objects onto their surviving address sets.
-/

@[expose] public section

namespace Combinatorics.Branching

namespace RootIndexed

/-- A root-indexed branching object with no spatial marks. -/
abbrev Process (Root α : Type*) :=
  BranchingWalk Root α PUnit.{1} PUnit.{1}

end RootIndexed

/-- A single-root branching object with no spatial marks. -/
abbrev Process (α : Type*) := RootIndexed.Process PUnit.{1} α

/-- Regard a raw unit-marked step field as a single-root branching object. -/
def branchingOfStepField {α : Type*} (β : StepField α PUnit.{1}) :
    Process α where
  step _ := β
  initial _ := PUnit.unit

@[simp] theorem branchingOfStepField_step {α : Type*}
    (β : StepField α PUnit) :
    (branchingOfStepField β).step PUnit.unit = β := rfl

/-- Packaging a unit-marked step field as a branching process is measurable. -/
theorem measurable_branchingOfStepField {α : Type*} :
    Measurable (branchingOfStepField (α := α)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap branchingOfStepField
      (MeasurableSpace.comap
        (fun β : Process α => (β.step, β.initial)) _) ≤
    (inferInstance : MeasurableSpace (StepField α PUnit.{1}))
  rw [MeasurableSpace.comap_comp]
  have hstep : Measurable
      (fun β : StepField α PUnit.{1} => fun _ : PUnit.{1} => β) := by
    rw [measurable_pi_iff]
    intro r
    exact measurable_id
  have hinitial : Measurable
      (fun _ : StepField α PUnit.{1} =>
        fun _ : PUnit.{1} => PUnit.unit.{1}) :=
    measurable_const
  have hfun :
      (fun β : Process α => (β.step, β.initial)) ∘ branchingOfStepField =
        (fun β : StepField α PUnit.{1} =>
          (fun _ : PUnit.{1} => β, fun _ : PUnit.{1} => PUnit.unit.{1})) := by
    rfl
  rw [hfun]
  exact (hstep.prodMk hinitial).comap_le

end Combinatorics.Branching

end
