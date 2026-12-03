/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Scaling
public import Mathlib.Topology.UnitInterval

namespace BranchProc

/-!
# Time prefixes of càdlàg paths

## Public declarations

- `Skorokhod.prefixPath r f` is the path `u ↦ f(ru)` on `[0,1]`.
- `BranchProc.Skorokhod.prefixPath_apply`, `prefixPath_one`, `prefixPath_zero`, and
  `prefixPath_prefixPath` give evaluation, the full and constant prefixes,
  and composition `prefix r (prefix s f) = prefix (sr) f`.
- `BranchProc.Skorokhod.prefixPath_scalePath`: time prefix and real spatial scaling commute.

This is the existing continuous monotone time-change construction. It does
not replace the terminal value by a left limit. At a jump at `r`, the prefix
retains `f(r)`; terminal-left modification is a separate operation. No claim
of J₁ continuity of restriction at such a jump is made.
-/

@[expose] public section

namespace Skorokhod

/-- The prefix through `r`, reparameterized on the closed unit interval. -/
noncomputable def prefixPath {E : Type*} [TopologicalSpace E] (r : unitInterval)
    (f : CadlagPath unitInterval E) : CadlagPath unitInterval E :=
  f.compMonotoneContinuous (fun u => r * u)
    (fun _ _ h => mul_le_mul_of_nonneg_left h r.property.1)
    (by apply Continuous.subtype_mk; exact continuous_const.mul continuous_subtype_val)

@[simp] theorem prefixPath_apply {E : Type*} [TopologicalSpace E]
    (r : unitInterval) (f : CadlagPath unitInterval E) (u : unitInterval) :
    prefixPath r f u = f (r * u) := rfl

@[simp] theorem prefixPath_one {E : Type*} [TopologicalSpace E]
    (f : CadlagPath unitInterval E) : prefixPath 1 f = f := by
  ext u
  simp

@[simp] theorem prefixPath_zero {E : Type*} [TopologicalSpace E]
    (f : CadlagPath unitInterval E) :
    prefixPath 0 f = ⟨fun _ => f 0, IsCadlag.const⟩ := by
  ext u
  simp

@[simp] theorem prefixPath_prefixPath {E : Type*} [TopologicalSpace E]
    (r s : unitInterval) (f : CadlagPath unitInterval E) :
    prefixPath r (prefixPath s f) = prefixPath (s * r) f := by
  ext u
  simp only [prefixPath_apply, mul_assoc]

/-- Time restriction commutes with every real spatial factor, including zero
and negative factors. -/
theorem prefixPath_scalePath (r : unitInterval) (q : ℝ)
    (f : CadlagPath unitInterval ℝ) :
    prefixPath r (scalePath q f) = scalePath q (prefixPath r f) := by
  ext u
  rfl

end Skorokhod

end
