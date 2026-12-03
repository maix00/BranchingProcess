/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Tree.Line.Information.Localization
public import BranchProc.Probability.Process.Tree.Line.Information.Coordinates

namespace BranchProc

/-!
# Birth states observed on an optional line

## Public declarations

In `ProbabilityTheory.Tree`, for `past = linePast initial coordinate`:

* `IsOptionalLine.measurableSet_inter_mem_of_ancestralPast`: an event `A`
  observable at the birth of `u` satisfies `A ∩ {u ∈ L} ∈ F_L`.
* `IsOptionalLine.measurable_boundary_state`: `X_u` on `{u ∈ L}` and a
  fixed default elsewhere is measurable in `F_L`; the line may be empty.
* `IsOptionalLine.measurable_censored_no_strict_ancestor`: a birth-observable
  value censored off the event that no strict ancestor lies on the cut is
  stopped-observable; this includes the unexited generation mass.
* `IsOptionalLine.measurable_selected_state`: if `R ∈ L` is chosen measurably
  from `F_L`, with countable range, and each `X_u` is measurable at the birth
  of `u`, then `ω ↦ X_(R(ω))(ω)` is measurable in `F_L`.

The birth information is `ancestralPast`: it includes initial information and
strict ancestors' reproduction observations. It contains the node's inherited
state, without exposing its own reproduction or later descendants. The line
itself is merely optional; its membership need not be ancestrally determined.
Only the selected node needs countable range, not the entire optional line or
its node space. There is no probability law or standard-Borel assumption.

This is the boundary-state measurability needed in the conditional product
formula of P. Jagers and A. N. Lagerås, *General branching processes conditioned
on extinction are still branching processes* (2008), §2.2–2.3, pp. 542–543,
DOI 10.1214/ECP.v13-1419, following P. Jagers, *General branching processes as
Markov fields* (1989), Theorem 4.14, DOI 10.1016/0304-4149(89)90075-6.
It does not assume or establish conditional independence of descendant trees.
-/

@[expose] public section

namespace ProbabilityTheory.Tree
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris

variable {Ω Root α : Type*}
  (initial : MeasurableSpace Ω)
  (coordinate : RootIndexed.TreeNode Root α → MeasurableSpace Ω)
  [mΩ : MeasurableSpace Ω]
  (hi : initial ≤ mΩ) (hc : ∀ u, coordinate u ≤ mΩ)
  {L : Ω → Set (RootIndexed.TreeNode Root α)}

include hi hc in
/-- A birth-observable event restricted to membership in an optional line is known at that line. -/
theorem IsOptionalLine.measurableSet_inter_mem_of_ancestralPast
    (h : @IsOptionalLine Ω Root α mΩ (linePast initial coordinate) L)
    (u : RootIndexed.TreeNode Root α) {A : Set Ω}
    (hA : MeasurableSet[ancestralPast initial coordinate u] A) :
    MeasurableSet[h.measurableSpace] (A ∩ {ω | u ∈ L ω}) := by
  have hAm : MeasurableSet[mΩ] A := ancestralPast_le initial coordinate hi hc u _ hA
  refine ⟨hAm.inter (h.toIsRandomLine.measurableSet_mem u), fun q hq => ?_⟩
  by_cases hex : ∃ v ∈ q, RootIndexed.IsAncestor v u ∧ v ≠ u
  · obtain ⟨v, hv, hvu, hne⟩ := hex
    have heq : (A ∩ {ω | u ∈ L ω}) ∩
        {ω | RootIndexed.Line.Precedes (L ω) q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨⟨_, hu⟩, hp⟩
      obtain ⟨w, hw, hwv⟩ := hp v hv
      have hwu : w = u := (h.isLine ω).eq hw hu (hwv.trans hvu)
      subst w
      exact hne (hvu.antisymm hwv)
    rw [heq]
    exact @MeasurableSet.empty Ω (linePast initial coordinate q)
  · have hno : ∀ v ∈ q, RootIndexed.IsAncestor v u → v = u := by
      intro v hv hvu
      by_contra hne
      exact hex ⟨v, hv, hvu, hne⟩
    have hAq := ancestralPast_le_linePast_of_no_strict_ancestor initial coordinate hno _ hA
    have hm := h.measurableSet_subset_stopped
      (fun _ _ hp => linePast_mono initial coordinate hp) {u} (Set.countable_singleton u)
    have hmem : MeasurableSet[linePast initial coordinate q]
        ({ω | u ∈ L ω} ∩ {ω | RootIndexed.Line.Precedes (L ω) q}) := by
      simpa only [Set.singleton_subset_iff] using hm.2 q hq
    rw [Set.inter_assoc]
    exact hAq.inter hmem

include hi hc in
/-- A fixed node's birth state, censored outside the optional line, is observable
without an enumeration or a fixed cardinality of the random line. -/
theorem IsOptionalLine.measurable_boundary_state
    {S : Type*} [MeasurableSpace S]
    (h : @IsOptionalLine Ω Root α mΩ (linePast initial coordinate) L)
    (u : RootIndexed.TreeNode Root α) (state : Ω → S)
    (hstate : Measurable[ancestralPast initial coordinate u] state) (default : S) :
    Measurable[h.measurableSpace] (fun ω => if u ∈ L ω then state ω else default) := by
  classical
  have hmem : MeasurableSet[h.measurableSpace] {ω | u ∈ L ω} := by
    simpa only [Set.singleton_subset_iff] using h.measurableSet_subset_stopped
      (fun _ _ hp => linePast_mono initial coordinate hp) {u} (Set.countable_singleton u)
  intro B hB
  have hb := h.measurableSet_inter_mem_of_ancestralPast initial coordinate hi hc u (hstate hB)
  by_cases hdefault : default ∈ B
  · have heq : (fun ω => if u ∈ L ω then state ω else default) ⁻¹' B =
        (state ⁻¹' B ∩ {ω | u ∈ L ω}) ∪ {ω | u ∈ L ω}ᶜ := by
      ext ω
      by_cases hu : u ∈ L ω <;> simp [hu, hdefault]
    rw [heq]
    exact hb.union hmem.compl
  · have heq : (fun ω => if u ∈ L ω then state ω else default) ⁻¹' B =
        state ⁻¹' B ∩ {ω | u ∈ L ω} := by
      ext ω
      by_cases hu : u ∈ L ω <;> simp [hu, hdefault]
    rw [heq]
    exact hb

include hi hc in
/-- A birth-observable state is known at the optional line on the event that
no strict ancestor has reached it. On the remaining event it is censored to a
fixed default. The line need not be generation observable or exhaustive. -/
theorem IsOptionalLine.measurable_censored_no_strict_ancestor
    {Y : Type*} [MeasurableSpace Y]
    (h : @IsOptionalLine Ω Root α mΩ (linePast initial coordinate) L)
    (u : RootIndexed.TreeNode Root α) (f : Ω → Y)
    (hf : Measurable[ancestralPast initial coordinate u] f) (default : Y) :
    Measurable[h.measurableSpace] (fun ω =>
      if ∀ k < u.2.length, (u.1, u.2.take k) ∉ L ω then f ω else default) := by
  let E : Set Ω := {ω | ∀ k < u.2.length, (u.1, u.2.take k) ∉ L ω}
  have hmem (v : RootIndexed.TreeNode Root α) : MeasurableSet[h.measurableSpace]
      {ω | v ∈ L ω} := by
    simpa only [Set.singleton_subset_iff] using h.measurableSet_subset_stopped
      (fun _ _ hp => linePast_mono initial coordinate hp) {v} (Set.countable_singleton v)
  have hE : MeasurableSet[h.measurableSpace] E := by
    have heq : E = ⋂ k : ℕ, {ω | k < u.2.length → (u.1, u.2.take k) ∉ L ω} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : k < u.2.length
    · simpa only [hk, true_implies, Set.compl_ofPred] using (hmem (u.1, u.2.take k)).compl
    · simp only [hk, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ
  have hAE {A : Set Ω} (hA : MeasurableSet[ancestralPast initial coordinate u] A) :
      MeasurableSet[h.measurableSpace] (A ∩ E) := by
    refine ⟨(ancestralPast_le initial coordinate hi hc u _ hA).inter hE.1, fun q hq => ?_⟩
    by_cases hex : ∃ v ∈ q, RootIndexed.IsAncestor v u ∧ v ≠ u
    · obtain ⟨v, hv, hvu, hne⟩ := hex
      have heq : (A ∩ E) ∩ {ω | RootIndexed.Line.Precedes (L ω) q} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨⟨_, hω⟩, hp⟩
        obtain ⟨w, hw, hwv⟩ := hp v hv
        have hwu := hwv.trans hvu
        have hlt : w.2.length < u.2.length := by
          have hle := hwv.2.length_le
          have hvle := hvu.2.length_le
          have hvne : v.2.length ≠ u.2.length := by
            intro he
            exact hne (Prod.ext hvu.1 (hvu.2.eq_of_length he))
          omega
        apply hω w.2.length hlt
        have he : (u.1, u.2.take w.2.length) = w :=
          Prod.ext hwu.1.symm (List.prefix_iff_eq_take.mp hwu.2).symm
        exact he.symm ▸ hw
      rw [heq]
      exact @MeasurableSet.empty Ω (linePast initial coordinate q)
    · have hno : ∀ v ∈ q, RootIndexed.IsAncestor v u → v = u := by
        intro v hv hvu
        by_contra hne
        exact hex ⟨v, hv, hvu, hne⟩
      have hAq := ancestralPast_le_linePast_of_no_strict_ancestor initial coordinate hno _ hA
      rw [Set.inter_assoc]
      exact hAq.inter (hE.2 q hq)
  intro D hD
  have hm := hAE (hf hD)
  by_cases hd : default ∈ D
  · have heq : (fun ω => if ω ∈ E then f ω else default) ⁻¹' D =
        (f ⁻¹' D ∩ E) ∪ Eᶜ := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω, hd]
    change MeasurableSet[h.measurableSpace] ((fun ω => if ω ∈ E then f ω else default) ⁻¹' D)
    rw [heq]
    exact hm.union hE.compl
  · have heq : (fun ω => if ω ∈ E then f ω else default) ⁻¹' D = f ⁻¹' D ∩ E := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω, hd]
    change MeasurableSet[h.measurableSpace] ((fun ω => if ω ∈ E then f ω else default) ⁻¹' D)
    rw [heq]
    exact hm

include hi hc in
/-- A countable-range observed choice of a vertex on the optional line has its
inherited state observable in the stopped information. -/
theorem IsOptionalLine.measurable_selected_state
    {S : Type*} [MeasurableSpace S]
    (h : @IsOptionalLine Ω Root α mΩ (linePast initial coordinate) L)
    (state : RootIndexed.TreeNode Root α → Ω → S)
    (hstate : ∀ u, Measurable[ancestralPast initial coordinate u] (state u))
    (choice : Ω → RootIndexed.TreeNode Root α) (hcount : (Set.range choice).Countable)
    (hchoice : ∀ u, MeasurableSet[h.measurableSpace] {ω | choice ω = u})
    (hmem : ∀ ω, choice ω ∈ L ω) :
    Measurable[h.measurableSpace] (fun ω => state (choice ω) ω) := by
  intro B hB
  have hcell (u : RootIndexed.TreeNode Root α) : MeasurableSet[h.measurableSpace]
      ({ω | choice ω = u} ∩ (state u ⁻¹' B ∩ {ω | u ∈ L ω})) :=
    (hchoice u).inter (h.measurableSet_inter_mem_of_ancestralPast initial coordinate hi hc
      u ((hstate u) hB))
  have heq : (fun ω => state (choice ω) ω) ⁻¹' B =
      ⋃ u ∈ Set.range choice, {ω | choice ω = u} ∩ (state u ⁻¹' B ∩ {ω | u ∈ L ω}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨choice ω, ⟨ω, rfl⟩, rfl, hω, hmem ω⟩
    · rintro ⟨u, _, he, hB, _⟩
      simpa only [he] using hB
  rw [heq]
  exact MeasurableSet.biUnion hcount (fun u _ => hcell u)

end ProbabilityTheory.Tree

end
