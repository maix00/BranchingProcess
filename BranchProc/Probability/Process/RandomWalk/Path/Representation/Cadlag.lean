/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Representation.Scaling
public import Mathlib.Topology.Order.Cadlag
public import BranchProc.Topology.Cadlag.Basic
public import BranchProc.Topology.Order.FloorCadlag

namespace BranchProc

/-!
# Càdlàg random-walk paths

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepPath_isCadlag`:
  the normalized step path is càdlàg on \(\mathbb R\).
- `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepCadlagPath` and
  `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepCadlagPath_apply`:
  bundle that path in \(D(\mathbb R,\mathbb R)\) and identify its values
  with the normalized partial sums.
- `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepCadlagPathIcc` and
  `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepCadlagPathIcc_apply`:
  restrict and bundle the path on \([0,1]\), with the same pointwise formula.

The normalized step path used in Mogulskii's theorem is a genuine càdlàg
path.  The proof reuses mathlib's `IsCadlag` predicate; no competing path
regularity structure is introduced.
-/

open _root_.Filter _root_.Set
open scoped _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk

/-- Every normalized random-walk step path is càdlàg on real time. -/
theorem normalizedStepPath_isCadlag (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) :
    IsCadlag (normalizedStepPath scale n increment) := by
  have htime : IsCadlag (fun t : ℝ => ⌊(n : ℝ) * t⌋₊) := by
    have hmono : Monotone (fun t : ℝ => (n : ℝ) * t) :=
      fun _ _ h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
    have h := BranchProc.IsCadlag.comp_monotone_continuous (hf := IsCadlag.floor_nat)
      hmono (continuous_const.mul continuous_id)
    change IsCadlag ((fun x : ℝ => ⌊x⌋₊) ∘
      fun t : ℝ => (n : ℝ) * t)
    exact h
  have hsum : IsCadlag (fun t : ℝ =>
      AdditivePath.displacement ⌊(n : ℝ) * t⌋₊ increment) :=
    htime.continuous_comp
      (show Continuous (fun k : ℕ => AdditivePath.displacement k increment) from
        continuous_of_discreteTopology)
  have hscaled := hsum.continuous_comp
    (show Continuous (fun x : ℝ => (scale n)⁻¹ * x) from
      continuous_const.mul continuous_id)
  change IsCadlag ((fun x : ℝ => (scale n)⁻¹ * x) ∘
    fun t : ℝ => AdditivePath.displacement ⌊(n : ℝ) * t⌋₊ increment)
  exact hscaled

/-- The normalized step path as an element of the càdlàg path space. -/
noncomputable def normalizedStepCadlagPath (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) : CadlagPath ℝ ℝ :=
  ⟨normalizedStepPath scale n increment,
    normalizedStepPath_isCadlag scale n increment⟩

@[simp] theorem normalizedStepCadlagPath_apply (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) (t : ℝ) :
    normalizedStepCadlagPath scale n increment t =
      normalizedStepPath scale n increment t := rfl

/-- The normalized step path restricted to the compact time interval
`[0, 1]`, the state space used by the Skorokhod functional limit theorem. -/
noncomputable def normalizedStepCadlagPathIcc (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) : CadlagPath (Set.Icc (0 : ℝ) 1) ℝ :=
  (normalizedStepCadlagPath scale n increment).compMonotoneContinuous
    Subtype.val (fun _ _ h => h) continuous_subtype_val

@[simp] theorem normalizedStepCadlagPathIcc_apply
    (scale : ℕ → ℝ) (n : ℕ) (increment : ℕ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    normalizedStepCadlagPathIcc scale n increment t =
      normalizedStepPath scale n increment t := rfl

end ProbabilityTheory.RandomWalk
