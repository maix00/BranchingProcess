/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Marked
public import BranchProc.Probability.Sequence.IID.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Basic
public import Mathlib.Probability.Independence.InfinitePi

namespace BranchProc

/-!
# The independent tilted increment process

Under boundary normalization the integrated tilted potential law is a
probability measure.  Its countable product is the canonical spine increment
process.  This file records the coordinate laws, independence, and measurable
partial-sum positions used in the path form of the many-to-one formula.

With `\widetilde μ_φ = tiltedPotentialLaw φ (-1) μ`, the increment field law
is the countable product

\[
P_{\varphi,\mu}
=\operatorname{Measure.infinitePi}(k\mapsto\widetilde μ_\varphi),
\qquad
P_{\varphi,\mu}\circ\operatorname{eval}_n^{-1}
=\widetilde μ_\varphi.
\]

Under boundary normalization, the coordinate maps `ω ↦ ω n` are independent
under `P_{φ,μ}`.  Thus its finite partial sums
`S_n(ω)=∑_{k<n}ω_k` use precisely the increment law in the endpoint
recursion.

## Public declarations

- `tiltedIncrementFieldLaw`: the countable product law of independent
  increments with the boundary-normalized tilted potential distribution.
- `tiltedIncrementFieldLaw_isProbability`,
  `tiltedIncrementFieldLaw_coordinate`, and
  `tiltedIncrementFieldLaw_independent`: establish its probability, coordinate
  marginal, and independent-increment properties.
- `tiltedIncrementFieldLaw_eq_iidSequenceLaw_map_fst`:
  `tiltedIncrementFieldLaw φ μ` is the joint tilted displacement/mark IID law
  projected coordinatewise to the displacement, at every time `n` taking the
  first coordinate `(s n).1`.
- `tiltedIncrementFieldLaw_apply_eq_iidSequenceLaw`: the measure of an
  increment-field event is the joint marked law of the event that every time
  coordinate's displacement lies in that event.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.BigOperators

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

noncomputable def tiltedIncrementFieldLaw {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X)) :
    Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => tiltedPotentialLaw φ (-1) μ)

theorem tiltedIncrementFieldLaw_isProbability {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (hboundary : HasBoundaryNormalization φ μ) :
    IsProbabilityMeasure (tiltedIncrementFieldLaw φ μ) := by
  let _ : IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ) :=
    tiltedPotentialLaw_isProbability φ μ hboundary
  unfold tiltedIncrementFieldLaw
  infer_instance

theorem tiltedIncrementFieldLaw_coordinate {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ) :
    (tiltedIncrementFieldLaw φ μ).map (fun increment => increment n) =
      tiltedPotentialLaw φ (-1) μ := by
  let _ : IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ) :=
    tiltedPotentialLaw_isProbability φ μ hboundary
  unfold tiltedIncrementFieldLaw
  exact Measure.infinitePi_map_eval
    (fun _ : ℕ => tiltedPotentialLaw φ (-1) μ) n

theorem tiltedIncrementFieldLaw_independent {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (hboundary : HasBoundaryNormalization φ μ) :
    iIndepFun (fun n (increment : ℕ → ℝ) => increment n)
      (tiltedIncrementFieldLaw φ μ) := by
  let _ : IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ) :=
    tiltedPotentialLaw_isProbability φ μ hboundary
  unfold tiltedIncrementFieldLaw
  simpa using (iIndepFun_infinitePi
    (P := fun _ : ℕ => tiltedPotentialLaw φ (-1) μ)
    (X := fun _ : ℕ => id) (fun _ => measurable_id))


/-- The tilted increment field law is the joint tilted displacement/mark law
projected coordinatewise to the displacement: at each time `n` the first
coordinate `(s n).1` is the displacement and the second is the reproductive
mark. -/
theorem tiltedIncrementFieldLaw_eq_iidSequenceLaw_map_fst
    {ι X M : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace X] [MeasurableSpace M]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (hboundary : HasBoundaryNormalization φ μ)
    {mark : Combinatorics.Branching.Step ι X × ι → M} (hm : Measurable mark) :
    tiltedIncrementFieldLaw φ μ =
      (iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ mark)).map
        (fun s : ℕ → ℝ × M => fun n => (s n).1) := by
  haveI : IsProbabilityMeasure (tiltedMarkedPotentialLaw φ (-1) μ mark) :=
    tiltedMarkedPotentialLaw_isProbability φ μ hboundary hm
  rw [show tiltedIncrementFieldLaw φ μ =
      iidSequenceLaw (tiltedPotentialLaw φ (-1) μ) from rfl]
  rw [← tiltedMarkedPotentialLaw_fst φ (-1) μ hm]
  exact (iidSequenceLaw_map_coordinatewise
    (tiltedMarkedPotentialLaw φ (-1) μ mark) Prod.fst measurable_fst).symm

/-- Measure of an increment-field event under the joint marked law: it is the
joint law of the event that the displacement projection of every time
coordinate lies in the increment event. -/
theorem tiltedIncrementFieldLaw_apply_eq_iidSequenceLaw
    {ι X M : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace X] [MeasurableSpace M]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (hboundary : HasBoundaryNormalization φ μ)
    {mark : Combinatorics.Branching.Step ι X × ι → M} (hm : Measurable mark)
    (S : Set (ℕ → ℝ)) (hS : MeasurableSet S) :
    tiltedIncrementFieldLaw φ μ S =
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ mark)
        {s : ℕ → ℝ × M | (fun n => (s n).1) ∈ S} := by
  rw [tiltedIncrementFieldLaw_eq_iidSequenceLaw_map_fst φ μ hboundary hm]
  exact Measure.map_apply
    (measurable_pi_iff.mpr fun n => measurable_fst.comp (measurable_pi_apply n)) hS

end ProbabilityTheory.BranchingRandomWalk.Spine
