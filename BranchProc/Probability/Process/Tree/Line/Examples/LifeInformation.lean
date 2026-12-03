/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Process.Tree.Line.Ancestral

namespace BranchProc

/-!
# Inclusive life decisions need not be optional

## Public declarations

* `BranchProc.ProbabilityTheory.Tree.exists_ancestral_life_line_not_optional` gives a
  ray-covering random line whose membership is observable from inclusive
  ancestral life coordinates, but which is not optional for the strict
  reproduction-complement line past.

This is the observation-convention boundary in A. E. Kyprianou, *Martingale
convergence and the stopped branching random walk* (2000), Definition 1,
p. 408, DOI 10.1007/s004409900036. On a unary tree take the life at depth `n`
to be coordinate `ω n`. Stop at depth one when `ω 1=true`, and at depth two
otherwise. The test cut at depth one sees only coordinate zero, so it cannot
decide which line precedes it. This is a deterministic measurable-space
counterexample to an information implication, not a claimed counterexample
to the source's homogeneous supercritical martingale theorem. There is no
new definition of a stopping line or independent branching-law interface.
-/

@[expose] public section
namespace ProbabilityTheory.Tree
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris
set_option backward.isDefEq.respectTransparency false
private abbrev Node := Unit × List Unit
private def first : Node := ((), [()])
private def second : Node := ((), [(), ()])
private def life (u : Node) (ω : ℕ → Bool) : Bool := ω u.2.length
private def cut (ω : ℕ → Bool) : Set Node := {if ω 1 then first else second}
@[instance_reducible] private def coord (u : Node) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (life u) inferInstance

private lemma cut_random : IsRandomLine cut := by
  have hm : MeasurableSet {ω : ℕ → Bool | ω 1 = true} := (measurableSet_singleton true).preimage (measurable_pi_apply 1)
  have h := (IsRandomLine.const (Root := Unit) (α := Unit)
    (Ω := ℕ → Bool) (ℓ := {first}) IsAntichain.singleton).ite
    (IsRandomLine.const (ℓ := {second}) IsAntichain.singleton) hm
  convert h using 1
  funext ω
  cases hω : ω 1 <;> simp [cut, hω]

private lemma first_ancestor_second : RootIndexed.IsAncestor first second :=
  ⟨rfl, by exact ⟨[()], rfl⟩⟩

private lemma cut_life_measurable (u : Node) :
    MeasurableSet[ancestralStateInformation ⊥ life u] {ω | u ∈ cut ω} := by
  classical
  by_cases h1 : u = first
  · subst u
    have hi : coord first ≤ ancestralStateInformation ⊥ life first :=
      le_sup_of_le_right (le_iSup_of_le first
        (le_iSup_of_le (RootIndexed.IsAncestor.refl first) le_rfl))
    apply hi
    change MeasurableSet[MeasurableSpace.comap (life first) inferInstance] _
    have he : {ω | first ∈ cut ω} = (life first) ⁻¹' {true} := by
      ext ω; cases hω : ω 1 <;> simp [cut, life, first, second, hω]
    rw [he]
    exact measurableSet_preimage (Measurable.of_comap_le le_rfl) (measurableSet_singleton true)
  by_cases h2 : u = second
  · subst u
    have hi : coord first ≤ ancestralStateInformation ⊥ life second :=
      le_sup_of_le_right (le_iSup_of_le first
        (le_iSup_of_le first_ancestor_second le_rfl))
    apply hi
    change MeasurableSet[MeasurableSpace.comap (life first) inferInstance] _
    have he : {ω | second ∈ cut ω} = (life first) ⁻¹' {false} := by
      ext ω; cases hω : ω 1 <;> simp [cut, life, first, second, hω]
    rw [he]
    exact measurableSet_preimage (Measurable.of_comap_le le_rfl) (measurableSet_singleton false)
  have he : {ω | u ∈ cut ω} = ∅ := by
    ext ω; cases hω : ω 1 <;> simp [cut, hω, h1, h2]
  rw [he]
  exact @MeasurableSet.empty (ℕ → Bool) (ancestralStateInformation ⊥ life u)

private lemma past_first : linePast ⊥ coord {first} = coord ((), []) := by
  apply le_antisymm
  · refine sup_le bot_le (iSup_le fun u => iSup_le fun hu => ?_)
    have hn : u.2 = [] := by
      cases he : u.2 with
      | nil => rfl
      | cons a v =>
        exfalso
        apply hu
        refine ⟨first, Set.mem_singleton first, ?_⟩
        refine ⟨Subsingleton.elim _ _, ?_⟩
        cases a
        rw [he]
        exact ⟨v, rfl⟩
    change MeasurableSpace.comap (life u) inferInstance ≤
      MeasurableSpace.comap (life ((), [])) inferInstance
    change MeasurableSpace.comap (fun ω : ℕ → Bool => ω u.2.length) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → Bool => ω 0) inferInstance
    rw [hn]; exact le_rfl
  · apply coordinate_le_linePast
    rintro ⟨u, hu, ha⟩
    have he := Set.mem_singleton_iff.mp hu
    subst u
    have hh := ha.2.length_le
    simp [first] at hh

private lemma cut_not_optional : ¬ IsOptionalLine (linePast ⊥ coord) cut := by
  intro h
  have hm := h.measurableSet_precedes {first} IsAntichain.singleton
  have he : {ω | RootIndexed.Line.Precedes (cut ω) {first}} =
      {ω : ℕ → Bool | ω 1 = true} := by
    ext ω
    change RootIndexed.Line.Precedes (cut ω) {first} ↔ ω 1 = true
    have hn : ¬RootIndexed.IsAncestor second first := by
      intro hh; have hl := hh.2.length_le; simp [second, first] at hl
    cases hω : ω 1 <;>
      simp [cut, hω, RootIndexed.Line.Precedes, hn, RootIndexed.IsAncestor.refl]
  rw [he, past_first] at hm
  obtain ⟨A, _hA, hA⟩ := hm
  have h0 : (fun _ : ℕ => false) ∈ (life ((), [])) ⁻¹' A ↔
      (fun n : ℕ => decide (n = 1)) ∈ (life ((), [])) ⁻¹' A := by rfl
  rw [hA] at h0
  simp at h0

/-- A full ray-covering line can use its own life coordinate and fail optionality.
Thus inclusive life information is not interchangeable with birth information. -/
theorem exists_ancestral_life_line_not_optional :
    ∃ L : (ℕ → Bool) → Set (Unit × List Unit), IsRandomLine L ∧
      (∀ u, MeasurableSet[ancestralStateInformation ⊥
        (fun u (ω : ℕ → Bool) => ω u.2.length) u] {ω | u ∈ L ω}) ∧
      (∀ ω, RootIndexed.MeetsEveryRay Set.univ (L ω)) ∧
      ¬ IsOptionalLine (linePast ⊥ (fun u => MeasurableSpace.comap
        (fun ω : ℕ → Bool => ω u.2.length) inferInstance)) L := by
  refine ⟨cut, cut_random, cut_life_measurable, ?_, cut_not_optional⟩
  intro ω r f _hf
  have hf (n : ℕ) : lineagePrefix f n = List.replicate n () := by
    induction n with
    | zero => rfl
    | succ n ih => simp [lineagePrefix_succ, ih, Subsingleton.elim (f n) (), List.replicate_succ']
  cases hω : ω 1
  · refine ⟨2, ?_⟩
    simp [cut, hω, hf, second, Subsingleton.elim r ()]
  · refine ⟨1, ?_⟩
    simp [cut, hω, hf, first, Subsingleton.elim r ()]

end ProbabilityTheory.Tree
