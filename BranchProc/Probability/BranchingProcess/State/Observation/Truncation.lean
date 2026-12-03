/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.State.Observation.Line
public import BranchProc.Probability.Process.Tree.Line.Truncation

namespace BranchProc

/-!
# Generation truncations of simple optional lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.State`:

* `isOptionalLine_truncate_of_isSimple`: an optional line whose membership is
  generation-observable has optional generation truncations on the canonical
  state path space. The existing generic truncation theorem also preserves
  generation observability, so these cuts are simple optional lines.

This proves the classification assertion in Biggins–Kyprianou, *Measure change
in multitype branching* (2004), Lemma 14.3, p. 578,
DOI 10.1239/aap/1086957585. States and roots are arbitrary measurable types;
no countability, branching law, independence or integrability is required.
The proof fills generations after `n` with `none` solely to compare information:
this is a private deterministic observation map, not another random tree model.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.State
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
variable {Root α S : Type*} [MeasurableSpace S]
local notation "initialInformation" => MeasurableSpace.comap
  (rootStates (Root := Root) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : RootIndexed.TreeNode Root α =>
  MeasurableSpace.comap (offspringStates (S := S) u) inferInstance
local notation "past" => Tree.linePast initialInformation reproductionInformation
set_option backward.isDefEq.respectTransparency false

private def eraseAfter (n : ℕ) (x : (Π k : ℕ, (Root × (Fin k → α)) → Option S)) : (Π k : ℕ, (Root × (Fin k → α)) → Option S) := fun k p => if k ≤ n then x k p else none

private lemma eraseAfter_measurable (n : ℕ) (ℓ : Set (RootIndexed.TreeNode Root α)) :
    @Measurable (Π k : ℕ, (Root × (Fin k → α)) → Option S) (Π k : ℕ, (Root × (Fin k → α)) → Option S) (past ℓ) (past {u ∈ ℓ | u.2.length < n}) (eraseAfter n) := by
  rw [measurable_iff_comap_le]
  simp only [Tree.linePast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le ?_ (iSup_le fun u => iSup_le fun hu => ?_)
  · change (initialInformation).comap (eraseAfter n) ≤ past ℓ
    rw [MeasurableSpace.comap_comp]
    have he : rootStates ∘ eraseAfter (Root := Root) (α := α) (S := S) n = rootStates := by
      funext x r
      simp [rootStates, stateAt, eraseAfter]
    rw [he]
    exact le_sup_left
  · rw [MeasurableSpace.comap_comp]
    by_cases hd : u.2.length < n
    · have he : offspringStates u ∘ eraseAfter (S := S) n = offspringStates u := by
        funext x j
        simp [offspringStates, stateAt, eraseAfter, show u.2.length + 1 ≤ n by omega]
      rw [he]
      have hno : u ∉ RootIndexed.Line.descendantClosure ℓ := by
        rintro ⟨v, hv, hvu⟩
        exact hu ⟨v, ⟨hv, lt_of_le_of_lt hvu.2.length_le hd⟩, hvu⟩
      exact Tree.coordinate_le_linePast initialInformation reproductionInformation hno
    · have he : offspringStates u ∘ eraseAfter (S := S) n = fun _ _ => none := by
        funext x j
        simp [offspringStates, stateAt, eraseAfter, show ¬u.2.length + 1 ≤ n by omega]
      rw [he]
      exact measurable_const.comap_le

/-- Simple optional lines have simple optional generation truncations in the
canonical state observation model (Biggins–Kyprianou 2004, Lemma 14.3).
The information hypothesis is the ordinary generation filtration, not an
ancestral-only or probability-dependent condition. -/
theorem isOptionalLine_truncate_of_isSimple
    {L : (Π k : ℕ, (Root × (Fin k → α)) → Option S) → Set (RootIndexed.TreeNode Root α)}
    (hL : Tree.IsOptionalLine past L)
    (hs : hL.IsSimple (Filtration.piLE (X := fun k : ℕ => (Root × (Fin k → α)) → Option S)))
    (n : ℕ) : Tree.IsOptionalLine past (fun x => RootIndexed.Line.truncate (L x) n) := by
  refine ⟨hL.toIsRandomLine.truncate n, ?_⟩
  intro ℓ hℓ
  have hm := (hL.measurableSet_precedes {u ∈ ℓ | u.2.length < n}
    (hℓ.subset (fun _ h => h.1))).preimage (eraseAfter_measurable n ℓ)
  have hmem (x : (Π k : ℕ, (Root × (Fin k → α)) → Option S)) (u : RootIndexed.TreeNode Root α) (hu : u.2.length ≤ n) :
      u ∈ L (eraseAfter n x) ↔ u ∈ L x := by
    have hi := hs u
    rw [Filtration.piLE_eq_comap_frestrictLe] at hi
    obtain ⟨D, hD, hpre⟩ := hi
    have he : frestrictLe u.2.length (eraseAfter n x) = frestrictLe u.2.length x := by
      funext k p
      simp [frestrictLe, eraseAfter, (mem_Iic.mp k.2).trans hu]
    change eraseAfter n x ∈ {x | u ∈ L x} ↔ x ∈ {x | u ∈ L x}
    rw [← hpre]
    simp only [Set.mem_preimage, he]
  have he : {x : (Π k : ℕ, (Root × (Fin k → α)) → Option S) | RootIndexed.Line.Precedes
      (RootIndexed.Line.truncate (L x) n) ℓ} =
      eraseAfter n ⁻¹' {x | RootIndexed.Line.Precedes (L x) {u ∈ ℓ | u.2.length < n}} := by
    ext x
    change RootIndexed.Line.Precedes (RootIndexed.Line.truncate (L x) n) ℓ ↔
      RootIndexed.Line.Precedes (L (eraseAfter n x)) {u ∈ ℓ | u.2.length < n}
    rw [RootIndexed.Line.truncate_precedes_iff]
    simp only [RootIndexed.Line.precedes_iff_prefix]
    constructor <;> intro h v hv
    · have hvn : v.2.length < n := hv.2
      obtain ⟨k, hk, hu⟩ := h v hv
      exact ⟨k, hk, (hmem x (v.1, v.2.take k)
        (by simp only [List.length_take]; omega)).mpr hu⟩
    · have hvn : v.2.length < n := hv.2
      obtain ⟨k, hk, hu⟩ := h v hv
      exact ⟨k, hk, (hmem x (v.1, v.2.take k)
        (by simp only [List.length_take]; omega)).mp hu⟩
  rwa [he]

end ProbabilityTheory.BranchingProcess.State
