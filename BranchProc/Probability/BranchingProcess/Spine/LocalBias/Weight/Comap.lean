/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight

namespace BranchProc

/-!
# Local weights pulled back along a state observation

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `comap B f` pulls back the eligible domain and local density along a state
  observation `f`, applying it also to the child-state family.
* `measurableSet_domain_comap`, `measurable_density_comap` give measurable data.
* `stepWeight_comap` and `addressWeight_comap` identify the pulled-back products
  with the existing products on observed states, including zero/infinite factors.
* `totalWeight_comap` gives the same coherence for the total generation weight.

This is a deterministic operation on existing local bias data, not another
kernel or law. Admissibility under a changed reproduction kernel is not claimed.
In particular erasing spinal roles pulls back original weights without asserting
that they normalize under biased reproduction.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset
open scoped _root_.ENNReal

/-- Pull back local weights through a state observation, including the entire
observed offspring family in a family-dependent density. -/
def comap {S T α : Type*} (B : LocalBias S α) (f : T → S) : LocalBias T α where
  domain := f ⁻¹' B.domain
  density t ξ i := B.density (f t) (fun j => (ξ j).map f) i

theorem measurableSet_domain_comap
    {S T α : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (B : LocalBias S α) {f : T → S} (hf : Measurable f)
    (hD : MeasurableSet B.domain) : MeasurableSet (B.comap f).domain := hD.preimage hf

@[fun_prop] theorem measurable_density_comap
    {S T α : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (B : LocalBias S α) {f : T → S} (hf : Measurable f)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i))) (i : α) :
    Measurable (Function.uncurry (fun t ξ => (B.comap f).density t ξ i)) := by
  exact (hr i).comp ((hf.comp measurable_fst).prodMk
    ((Step.map_measurable hf).comp measurable_snd))

/-- Pullback preserves the eligibility guard as well as the density. -/
theorem stepWeight_comap {S T α : Type*}
    (B : LocalBias S α) (f : T → S) (o : Option T) (ξ : Step α T) (i : α) :
    stepWeight (B.comap f) o ξ i =
      stepWeight B (o.map f) (fun j => (ξ j).map f) i := by
  cases o <;> rfl

/-- Finite ancestral products commute with state observation without any
measurability, probability or normalization assumption. -/
theorem addressWeight_comap {S T α : Type*}
    (B : LocalBias S α) (f : T → S) (n : ℕ) (z : Fin n → α)
    (x : Π k : Iic n, (Unit × (Fin k.1 → α)) → Option T) :
    addressWeight (B.comap f) n z x =
      addressWeight B n z (fun k p => (x k p).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [addressWeight, ih, stepWeight_comap]

/-- Summing address weights also commutes with state observation. -/
theorem totalWeight_comap {S T α : Type*}
    (B : LocalBias S α) (f : T → S) (n : ℕ)
    (x : Π k : Iic n, (Unit × (Fin k.1 → α)) → Option T) :
    totalWeight (B.comap f) n x =
      totalWeight B n (fun k p => (x k p).map f) := by
  unfold totalWeight
  exact tsum_congr fun z => addressWeight_comap B f n z x

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
