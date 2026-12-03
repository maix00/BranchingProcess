/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Basic
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Generation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.Kernel.IonescuTulcea.Map
public import BranchProc.Probability.Kernel.IonescuTulcea.Independent
public import BranchProc.Probability.Sequence.IID.Basic

namespace BranchProc

/-!
# The actual homogeneous spinal family/index product law

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `treeKernel_spineFamilyPath` identifies the actual successive spinal families
  and chosen indices with the native iid product of their one-step joint law.

This derives independence from the original homogeneous reproduction law,
not as a premise on spinal observations. It follows the independent spinal
family construction of Russell Lyons, *A Simple Path to Biggins' Martingale
Convergence for Branching Random Walk* (1997), pp. 3–5, corrected version of
20 April 2012, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. All path laws
are the existing native state tree, trajectory and product measure.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- Lyons (1997), independent spinal family construction, corrected version
pp. 3–4: actual spinal families and selected indices have their iid joint law. -/
theorem treeKernel_spineFamilyPath (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (s : S) (d : ι) :
    (treeKernel (Kernel.const S μ) (ofFamilyDensity r)
      (ofFamilyDensity_isAdmissible μ r hr hmass hs) (some (Sum.inr ⟨s, Set.mem_univ s⟩))).map
      (fun t n => generationFamilyChild Subtype.val d n
        (fun p => t (List.ofFn p.2))) =
      iidSequenceLaw (familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) := by
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  let := reproductionKernel_isMarkovKernel Q B hB
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  let E := S ⊕ B.domain
  let K := reproductionKernel Q B
  let P := State.pathKernel K (some (Sum.inr v))
  let ν := familyChildKernel Q B s
  let f := fun n => generationFamilyChild (S := S) (T := B.domain) Subtype.val d n
  have hgood := ae_pathKernel_unique_distinguished Q B hB v
  have hstep : ∀ n, ∀ᵐ history ∂P.map (frestrictLe (n+1)),
      (State.generationHistoryKernel K (n+1) history).map (f (n+1)) = ν := by
    intro n
    have hg := (ae_map_iff (measurable_frestrictLe (n+1)).aemeasurable
      (measurableSet_unique_distinguished.preimage (measurable_pi_apply
        (⟨n+1, by simp⟩ : Iic (n+1))))).mpr (hgood.mono fun x hx => hx (n+1))
    filter_upwards [hg] with history ht
    obtain ⟨p, hp, hu⟩ := ht
    obtain ⟨w, hw⟩ : ∃ w, history ⟨n+1, by simp⟩ p = some (Sum.inr w) := by
      cases he : history ⟨n+1, by simp⟩ p with
      | none => simp [he] at hp
      | some a => cases a with
        | inl a => simp [he] at hp
        | inr w => exact ⟨w, rfl⟩
    exact (generationKernel_generationFamilyChild Q B hB d (n+1) _ p w hw
      (fun q hqp hq => hqp (hu q hq))).trans (familyChildKernel_const μ r hr w s)
  have hpath := Kernel.map_eq_trajMeasure (X := fun n =>
      (Unit × (Fin n → ι)) → Option E) (Y := fun _ => Step ι S × ι)
    (fun n => n+1) (fun _ _ h => Nat.add_le_add_right h 1)
    (fun n => State.generationHistoryKernel K (n+1))
    (fun n => Kernel.const (Iic n → Step ι S × ι) ν) P f
    (fun n => measurable_generationFamilyChild measurable_subtype_coe d n)
    hstep (fun n => State.pathKernel_oneStep K _ (n+1))
  have hfirst : P.map (fun x => x 1) =
      State.generationKernel K 0 (fun _ => some (Sum.inr v)) := by
    have hm := congrArg (fun L => L (fun (_k : Iic 0)
      (_p : Unit × (Fin _k.1 → ι)) => (some (Sum.inr v) : Option E)))
      (Kernel.map_traj_succ_self
        (X := fun n : ℕ => (Unit × (Fin n → ι)) → Option E)
        (κ := State.generationHistoryKernel K) (a := 0))
    rw [Kernel.map_apply _ (by fun_prop)] at hm
    exact hm
  have hi : (P.map (fun x => x 1)).map (f 0) = ν := by
    rw [hfirst]
    exact (generationKernel_generationFamilyChild Q B hB d 0 _
      ((), fun i : Fin 0 => i.elim0) v rfl
      (fun q hq => False.elim (hq (Subsingleton.elim _ _)))).trans
        (familyChildKernel_const μ r hr s s)
  rw [hi, Kernel.trajMeasure_const (X := fun _ => Step ι S × ι) (fun _ => ν)] at hpath
  have htree := State.treeKernel_generations K (some (Sum.inr v))
  have hobs := congrArg (Measure.map (fun x n => f n (x (n+1)))) htree
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hobs
  exact hobs.trans hpath

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
