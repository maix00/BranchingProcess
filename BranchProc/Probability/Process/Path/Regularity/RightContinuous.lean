/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Process.Indistinguishable
public import BranchProc.Topology.Order.RightContinuous

namespace BranchProc

/-!
# Indistinguishability of right-continuous modifications

## Public declarations

- `BranchProc.ProbabilityTheory.indist_of_ae_eq_of_rightContinuous`: right-continuous
  modifications are indistinguishable on a separable first-countable densely
  ordered time space with no maximum, with values in a Hausdorff space.
- `BranchProc.ProbabilityTheory.ae_isCadlag_of_rightContinuous_modification`: a
  right-continuous process with a coordinatewise càdlàg modification is itself
  almost surely càdlàg.

The coordinatewise exceptional null set may depend on time. A countable dense
observation set and deterministic right continuity give one common null set.
No measurability, moment, independence or probability-measure premise is needed.
The second result transports regularity; it does not assert existence of a
càdlàg modification for an arbitrary right-continuous process.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {T Ω E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
  [DenselyOrdered T] [FirstCountableTopology T] [NoMaxOrder T]
  [TopologicalSpace.SeparableSpace T] [TopologicalSpace E] [T2Space E]
  [MeasurableSpace Ω] {P : Measure Ω} {X Y : T → Ω → E}

/-- Countably many observations suffice to compare right-continuous
modifications simultaneously at every time. -/
theorem indist_of_ae_eq_of_rightContinuous
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω))
    (h : ∀ t, X t =ᵐ[P] Y t) : X ≡ᵐ[P] Y := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  let : Countable D := hDc.to_subtype
  have hd : ∀ᵐ ω ∂P, ∀ t : D, X t ω = Y t ω :=
    ae_all_iff.2 (fun t => h t)
  filter_upwards [hX, hY, hd] with ω hx hy heq
  have heq' : (fun t => X t ω) = (fun t => Y t ω) :=
    BranchProc.IsRightContinuous.eq_of_eqOn_dense (hf := hx) hy hDd (fun t ht => heq ⟨t, ht⟩)
  exact fun t => congrFun heq' t

/-- A càdlàg modification of a right-continuous process has the same entire
sample paths outside one null set, so its left limits belong to the original
process as well. Modification existence is not inferred by this transport. -/
theorem ae_isCadlag_of_rightContinuous_modification
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (h : ∀ t, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  have hi := indist_of_ae_eq_of_rightContinuous hX
    (hY.mono fun _ hy => hy.isRightContinuous) h
  filter_upwards [hi, hY] with ω hω hy
  have heq : (fun t => X t ω) = (fun t => Y t ω) := funext hω
  rwa [heq]

end ProbabilityTheory

end
