/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.Survival.Return.Basic

namespace BranchProc

/-!
# Finite sequences of return blocks

## Public declarations

- `returnKernelSequence` composes the return kernels for the
  finite list of block lengths, in list order; `returnKernelSequenceLength`
  is their sum, as stated by `returnKernelSequenceLength_eq_sum`.
- If every listed block has mass at least $p$ from every state in $A$,
  `pow_le_returnKernelSequence_apply_univ` gives total mass at least
  $p^{\operatorname{length}(lengths)}$.
- `mul_pow_mul_le_pow_of_returnKernelSequence` includes an entrance and
  a terminal transition, at the exact sum of all elapsed block lengths.
- For a sub-Markov kernel, `returnKernelSequence_apply_preimage_le` and
  `remainingMass_returnKernelSequence_le` show that imposing a return to $A$
  after every block can only reduce mass relative to the ambient kernel run
  for the sum of the block lengths.

This is the finite-list interface for return kernels with possibly different
block lengths.
-/

public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- The transition kernel obtained by running a finite list of return blocks
in order. The head block is run first. -/
@[expose] noncomputable def returnKernelSequence (K : Kernel S S)
    (returnSet : Set S) (hreturn : MeasurableSet returnSet) :
    List ℕ → Kernel returnSet returnSet
  | [] => Kernel.id
  | length :: lengths =>
      returnKernelSequence K returnSet hreturn lengths ∘ₖ
        returnKernel K returnSet hreturn length

/-- The total number of ambient steps in a finite list of block lengths. -/
@[expose] def returnKernelSequenceLength : List ℕ → ℕ
  | [] => 0
  | length :: lengths => length + returnKernelSequenceLength lengths

/-- The elapsed length of a return-kernel sequence is the sum of its block
lengths. -/
theorem returnKernelSequenceLength_eq_sum (lengths : List ℕ) :
    returnKernelSequenceLength lengths = lengths.sum := by
  induction lengths with
  | nil => rfl
  | cons length lengths ih => simp [returnKernelSequenceLength, ih]

/-- If each return block has mass at least `lowerBound` from every return
state, then a finite sequence of possibly different block lengths has the
product lower bound. -/
theorem pow_le_returnKernelSequence_apply_univ
    (K : Kernel S S) (returnSet : Set S) (hreturn : MeasurableSet returnSet)
    (lengths : List ℕ) (lowerBound : ℝ≥0∞)
    (hblock : ∀ length ∈ lengths, ∀ x : returnSet,
      lowerBound ≤ returnKernel K returnSet hreturn length x Set.univ) :
    ∀ x : returnSet,
      lowerBound ^ lengths.length ≤
        returnKernelSequence K returnSet hreturn lengths x Set.univ := by
  induction lengths with
  | nil =>
      intro x
      simp [returnKernelSequence]
  | cons length lengths ih =>
      intro x
      have htail : ∀ length' ∈ lengths, ∀ y : returnSet,
          lowerBound ≤ returnKernel K returnSet hreturn length' y Set.univ := by
        intro length' hmem y
        exact hblock length' (List.mem_cons_of_mem _ hmem) y
      have hhead := hblock length (List.mem_cons_self ..) x
      calc
        lowerBound ^ (lengths.length + 1) =
            lowerBound ^ lengths.length * lowerBound := by rw [pow_succ]
        _ ≤ lowerBound ^ lengths.length *
            returnKernel K returnSet hreturn length x Set.univ := by
          calc
            lowerBound ^ lengths.length * lowerBound =
                lowerBound * lowerBound ^ lengths.length := by ac_rfl
            _ ≤ returnKernel K returnSet hreturn length x Set.univ *
                lowerBound ^ lengths.length :=
              mul_le_mul_left hhead _
            _ = lowerBound ^ lengths.length *
                returnKernel K returnSet hreturn length x Set.univ := by ac_rfl
        _ = ∫⁻ _ : returnSet, lowerBound ^ lengths.length ∂
            returnKernel K returnSet hreturn length x := by
          rw [MeasureTheory.lintegral_const]
        _ ≤ ∫⁻ y, returnKernelSequence K returnSet hreturn lengths y Set.univ ∂
            returnKernel K returnSet hreturn length x := by
          apply lintegral_mono
          intro y
          exact ih htail y
        _ = (returnKernelSequence K returnSet hreturn (length :: lengths))
            x Set.univ := by
          rw [returnKernelSequence, Kernel.comp_apply' _ _ _ MeasurableSet.univ]

/-- Requiring returns after every block can only decrease the probability of
surviving the ambient kernel for the sum of their lengths. -/
theorem returnKernelSequence_apply_preimage_le
    (K : Kernel S S) [IsSubMarkovKernel K]
    (returnSet : Set S) (hreturn : MeasurableSet returnSet)
    (lengths : List ℕ) :
    ∀ x : returnSet, ∀ target : Set S, MeasurableSet target →
      returnKernelSequence K returnSet hreturn lengths x
          (Subtype.val ⁻¹' target) ≤
        (K ^ returnKernelSequenceLength lengths) (x : S) target := by
  induction lengths with
  | nil =>
      classical
      intro x target htarget
      simp only [returnKernelSequence, returnKernelSequenceLength]
      change Kernel.id x (Subtype.val ⁻¹' target) ≤ Kernel.id (x : S) target
      rw [Kernel.id_apply, Kernel.id_apply,
        Measure.dirac_apply' _ (htarget.preimage measurable_subtype_coe),
        Measure.dirac_apply' _ htarget]
      rfl
  | cons length lengths ih =>
      intro x target htarget
      have hpreimage : MeasurableSet
          ((fun y : returnSet => (y : S)) ⁻¹' target) :=
        htarget.preimage measurable_subtype_coe
      rw [returnKernelSequence, Kernel.comp_apply' _ _ _ hpreimage]
      calc
        (∫⁻ y, returnKernelSequence K returnSet hreturn lengths y
              (Subtype.val ⁻¹' target)
            ∂returnKernel K returnSet hreturn length x) ≤
            ∫⁻ y, (K ^ returnKernelSequenceLength lengths) (y : S) target
              ∂returnKernel K returnSet hreturn length x := by
          apply lintegral_mono
          intro y
          exact ih y target htarget
        _ = ∫⁻ z, (K ^ returnKernelSequenceLength lengths) z target ∂
            Measure.map Subtype.val
              (returnKernel K returnSet hreturn length x) := by
          rw [MeasureTheory.lintegral_map
            (Kernel.measurable_coe (K ^ returnKernelSequenceLength lengths)
              htarget) measurable_subtype_coe]
        _ ≤ ∫⁻ z, (K ^ returnKernelSequenceLength lengths) z target ∂
            (K ^ length) (x : S) := by
          apply lintegral_mono'
          · apply Measure.le_iff.2
            intro measurableTarget hmeasurableTarget
            have hpreimageTarget : MeasurableSet
                ((fun y : returnSet => (y : S)) ⁻¹' measurableTarget) :=
              hmeasurableTarget.preimage measurable_subtype_coe
            rw [Measure.map_apply measurable_subtype_coe hmeasurableTarget,
              returnKernel_apply K returnSet hreturn length x _ hpreimageTarget]
            exact measure_mono (by
              rintro z ⟨y, hy, rfl⟩
              exact hy)
          · exact le_rfl
        _ = (K ^ (length + returnKernelSequenceLength lengths))
            (x : S) target := by
          symm
          exact Kernel.pow_add_apply_eq_lintegral
            K length (returnKernelSequenceLength lengths) (x : S) htarget

/-- An entrance, a finite sequence of possibly different return lengths,
and a terminal transition give a product bound at their exact total time. -/
theorem mul_pow_mul_le_pow_of_returnKernelSequence
    (K : Kernel S S) [IsSubMarkovKernel K]
    (core target : Set S) (hcore : MeasurableSet core) (htarget : MeasurableSet target)
    (first last : ℕ) (lengths : List ℕ) (start : S)
    (entrance returnMass terminalMass : ℝ≥0∞)
    (henter : entrance ≤ (K ^ first) start core)
    (hreturn : ∀ length ∈ lengths, ∀ x ∈ core, returnMass ≤ (K ^ length) x core)
    (hend : ∀ x ∈ core, terminalMass ≤ (K ^ last) x target) :
    entrance * returnMass ^ lengths.length * terminalMass ≤
      (K ^ (first + lengths.sum + last)) start target := by
  have hmiddle (x : S) (hx : x ∈ core) :
      returnMass ^ lengths.length ≤ (K ^ lengths.sum) x core := by
    have hprod := pow_le_returnKernelSequence_apply_univ K core hcore lengths returnMass
      (fun length hmem y => by
        simpa only [returnKernel_apply_univ] using hreturn length hmem y y.property) ⟨x, hx⟩
    have hcover := returnKernelSequence_apply_preimage_le K core hcore lengths
      ⟨x, hx⟩ core hcore
    have hpre : (Subtype.val ⁻¹' core : Set core) = Set.univ := by ext y; simp
    rw [hpre, returnKernelSequenceLength_eq_sum] at hcover
    exact hprod.trans hcover
  exact mul_mul_le_pow_add_add_apply_of_mem K first lengths.sum last start
    core target hcore htarget entrance _ terminalMass henter hmiddle hend

/-- Total survival mass after a sequence of variable-length return blocks is
bounded by survival for the same total number of steps. -/
theorem remainingMass_returnKernelSequence_le
    (K : Kernel S S) [IsSubMarkovKernel K]
    (returnSet : Set S) (hreturn : MeasurableSet returnSet)
    (lengths : List ℕ) (x : returnSet) :
    remainingMass (returnKernelSequence K returnSet hreturn lengths)
        1 x ≤
      remainingMass K (returnKernelSequenceLength lengths) (x : S) := by
  unfold remainingMass
  simpa using returnKernelSequence_apply_preimage_le
    K returnSet hreturn lengths x Set.univ MeasurableSet.univ

end ProbabilityTheory.Kernel

end
