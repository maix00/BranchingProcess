/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Tree.Line.Optional
public import Mathlib.Probability.Process.Filtration

namespace BranchProc

/-!
# Information at an optional random line

## Public declarations

In `ProbabilityTheory.Tree`:

* `IsOptionalLine.measurableSpace` defines the stopped sigma algebra by
  `A ∈ F_L ↔ A ∈ F ∧ ∀ ℓ, IsLine ℓ → A ∩ {L ≼ ℓ} ∈ past ℓ`.
* `IsOptionalLine.measurableSet` gives this defining equivalence;
  `IsOptionalLine.measurableSpace_le` states `F_L ≤ F`.
* `IsOptionalLine.measurableSpace_mono` states `L ≼ M` pointwise implies
  `F_L ≤ F_M`, for optional `L` and `M` with the same deterministic-line past.
* `IsOptionalLine.initial_le_measurableSpace` states `initial ≤ F_L` if
  `initial` is contained in the ambient space and every deterministic-line past.
* `IsOptionalLine.measurableSpace_const` identifies the stopped information
  of a constant line `ℓ` with `past ℓ`, assuming ancestry monotonicity of
  `past` and that `past ℓ` is contained in the ambient space.

* `IsOptionalLine.filtration` constructs the native filtration
  `Fᵢ = F_(Lᵢ)` for any preorder-indexed pointwise increasing family of optional
  lines; `IsOptionalLine.filtration_apply` gives this defining identity.
  Native conditional-expectation martingale and Lévy upward theorems apply
  to this object. The limiting information is `⨆ i, F_(Lᵢ)`, which need not
  equal the ambient sigma algebra for non-exhaustive lines.

This is the tree-order version of Mathlib's stopped-information construction
`MeasureTheory.IsStoppingTime.measurableSpace` in
`Mathlib.Probability.Process.Stopping`. It uses the optional-line condition
stated in A. E. Kyprianou, *Martingale convergence and the stopped branching
random walk* (2000), §2, p. 408,
[DOI:10.1007/s004409900036](https://doi.org/10.1007/s004409900036).
The ambient measurability requirement is explicit, so the resulting sigma
algebra is a sub-sigma-algebra of the ambient space even for a non-exhaustive line.
-/

@[expose] public section

namespace ProbabilityTheory.Tree
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris

variable {Ω Root α : Type*} [mΩ : MeasurableSpace Ω]
  {past : Set (RootIndexed.TreeNode Root α) → MeasurableSpace Ω}
  {L M : Ω → Set (RootIndexed.TreeNode Root α)}

/-- The information available at an optional random line. -/
@[instance_reducible]
protected def IsOptionalLine.measurableSpace (h : IsOptionalLine past L) :
    MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[mΩ] A ∧ ∀ ℓ, RootIndexed.IsLine ℓ →
    MeasurableSet[past ℓ] (A ∩ {ω | RootIndexed.Line.Precedes (L ω) ℓ})
  measurableSet_empty := by
    refine ⟨MeasurableSet.empty, fun ℓ _ => ?_⟩
    rw [Set.empty_inter]
    exact @MeasurableSet.empty Ω (past ℓ)
  measurableSet_compl A hA := by
    refine ⟨hA.1.compl, fun ℓ hℓ => ?_⟩
    have heq : Aᶜ ∩ {ω | RootIndexed.Line.Precedes (L ω) ℓ} =
        {ω | RootIndexed.Line.Precedes (L ω) ℓ} \
          (A ∩ {ω | RootIndexed.Line.Precedes (L ω) ℓ}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [heq]
    exact (h.measurableSet_precedes ℓ hℓ).diff (hA.2 ℓ hℓ)
  measurableSet_iUnion A hA := by
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1), fun ℓ hℓ => ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion (fun n => (hA n).2 ℓ hℓ)

protected theorem IsOptionalLine.measurableSet (h : IsOptionalLine past L) (A : Set Ω) :
    MeasurableSet[h.measurableSpace] A ↔ MeasurableSet[mΩ] A ∧
      ∀ ℓ, RootIndexed.IsLine ℓ →
        MeasurableSet[past ℓ] (A ∩ {ω | RootIndexed.Line.Precedes (L ω) ℓ}) := Iff.rfl

theorem IsOptionalLine.measurableSpace_le (h : IsOptionalLine past L) :
    h.measurableSpace ≤ mΩ := fun _ hA => hA.1

theorem IsOptionalLine.measurableSpace_mono
    (hL : IsOptionalLine past L) (hM : IsOptionalLine past M)
    (hle : ∀ ω, RootIndexed.Line.Precedes (L ω) (M ω)) :
    hL.measurableSpace ≤ hM.measurableSpace := by
  intro A hA
  refine ⟨hA.1, fun ℓ hℓ => ?_⟩
  have heq : A ∩ {ω | RootIndexed.Line.Precedes (M ω) ℓ} =
      (A ∩ {ω | RootIndexed.Line.Precedes (L ω) ℓ}) ∩
        {ω | RootIndexed.Line.Precedes (M ω) ℓ} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨⟨hω.1, (hle ω).trans hω.2⟩, hω.2⟩
    · exact fun hω => ⟨hω.1.1, hω.2⟩
  rw [heq]
  exact (hA.2 ℓ hℓ).inter (hM.measurableSet_precedes ℓ hℓ)

/-- Information known before every deterministic cut is known at any optional cut. -/
theorem IsOptionalLine.initial_le_measurableSpace (h : IsOptionalLine past L)
    (initial : MeasurableSpace Ω) (hi : initial ≤ mΩ)
    (hp : ∀ ℓ, RootIndexed.IsLine ℓ → initial ≤ past ℓ) :
    initial ≤ @IsOptionalLine.measurableSpace Ω Root α mΩ past L h := by
  intro A hA
  exact ⟨hi _ hA, fun ℓ hℓ => (hp ℓ hℓ _ hA).inter
    (@IsOptionalLine.measurableSet_precedes Ω Root α mΩ past L h ℓ hℓ)⟩

/-- Stopping at a fixed line recovers its deterministic information. -/
theorem IsOptionalLine.measurableSpace_const
    (hmono : ∀ {a b}, RootIndexed.IsLine a → RootIndexed.IsLine b →
      RootIndexed.Line.Precedes a b → past a ≤ past b)
    {ℓ : Set (RootIndexed.TreeNode Root α)} (hℓ : RootIndexed.IsLine ℓ)
    (hp : past ℓ ≤ mΩ) :
    (IsOptionalLine.const past hℓ : IsOptionalLine past (fun _ : Ω => ℓ)).measurableSpace =
      past ℓ := by
  apply le_antisymm
  · intro A hA
    have hm := hA.2 ℓ hℓ
    simpa only [RootIndexed.Line.Precedes.refl, Set.ofPred_true, Set.inter_univ] using hm
  · intro A hA
    refine ⟨hp _ hA, fun q hq => ?_⟩
    by_cases hℓq : RootIndexed.Line.Precedes ℓ q
    · simpa only [hℓq, Set.ofPred_true, Set.inter_univ] using hmono hℓ hq hℓq _ hA
    · simp only [hℓq, Set.ofPred_false, Set.inter_empty]
      exact @MeasurableSet.empty Ω (past q)

/-- The information at an ordered family of optional lines forms a native filtration. -/
def IsOptionalLine.filtration {ι : Type*} [Preorder ι]
    {lines : ι → Ω → Set (RootIndexed.TreeNode Root α)}
    (h : ∀ i, IsOptionalLine past (lines i))
    (hmono : ∀ i j, i ≤ j → ∀ ω, RootIndexed.Line.Precedes (lines i ω) (lines j ω)) :
    Filtration ι mΩ where
  seq i := (h i).measurableSpace
  mono' := fun i j hij => (h i).measurableSpace_mono (h j) (hmono i j hij)
  le' i := (h i).measurableSpace_le

@[simp] theorem IsOptionalLine.filtration_apply {ι : Type*} [Preorder ι]
    {lines : ι → Ω → Set (RootIndexed.TreeNode Root α)}
    (h : ∀ i, IsOptionalLine past (lines i))
    (hmono : ∀ i j, i ≤ j → ∀ ω, RootIndexed.Line.Precedes (lines i ω) (lines j ω))
    (i : ι) : IsOptionalLine.filtration h hmono i = (h i).measurableSpace := rfl

end ProbabilityTheory.Tree

end
