/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BranchProc.Probability.Process.IndepIncrements.FiniteObservations.Grid
import BranchProc.Probability.Process.IndepIncrements.FiniteObservations.BlockVectors

namespace BranchProc

/-!
# Independence of finite observations on adjacent blocks

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_finiteObservationQueries`:
  for a process `X` in an additive commutative group with measurable subtraction,
  independent increments, a.e.-measurable coordinates, finite nonempty time set
  `s`, and endpoints `a ≤ b ≤ c` in `s`,
  any query families `left : J → s` and `right : K → s` with
  `a ≤ left j ≤ b` and `b ≤ right k ≤ c` satisfy
  `(j ↦ X (left j)-X a) ⟂ᵢ[P] (k ↦ X (right k)-X b)`.

The result applies to arbitrary index types `J` and `K`; only the queried time
set is finite. Mathlib's `HasIndepIncrements.indepFun_sub_sub` gives the
single-increment case, while this theorem gives independence of the resulting
finite-time observation vectors.

For query families indexed by arbitrary `J` and `K`, with
`a≤left(j)≤b≤right(k)≤c`, the observed displacements from the shared endpoint
are independent:

\[
\operatorname{IndepFun}_P
  \left((X_{left(j)}-X_a)_{j\in J},
        (X_{right(k)}-X_b)_{k\in K}\right).
\]
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory

variable {Time Ω : Type*} [LinearOrder Time] [MeasurableSpace Ω]

private noncomputable def finiteTimeGridIndex (s : Finset Time) (hs : s.Nonempty)
    (x : s) : Fin ((s.card - 1) + 1) :=
  Fin.cast (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm
    ((s.orderIsoOfFin rfl).symm x)

@[simp]
private lemma finiteTimeGrid_index (s : Finset Time) (hs : s.Nonempty) (x : s) :
    finiteTimeGrid s hs (finiteTimeGridIndex s hs x) = x := by
  simp [finiteTimeGrid, finiteTimeGridIndex, Finset.orderEmbOfFin,
    Finset.orderIsoOfFin]

private lemma finiteTimeGridIndex_strictMono (s : Finset Time) (hs : s.Nonempty) :
    StrictMono (finiteTimeGridIndex s hs) := by
  intro x y hxy
  exact (Fin.castOrderIso
    (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm).strictMono
      ((s.orderIsoOfFin rfl).symm.strictMono hxy)

/-- Extend a finite sorted time grid constantly beyond its final point. -/
private noncomputable def finiteTimeGridNat (s : Finset Time) (hs : s.Nonempty) : ℕ → Time :=
  fun k => finiteTimeGrid s hs
    ⟨min k (s.card - 1), by
      have hcard := Nat.sub_add_cancel (Finset.card_pos.mpr hs)
      omega⟩

private lemma finiteTimeGridNat_monotone (s : Finset Time) (hs : s.Nonempty) :
    Monotone (finiteTimeGridNat s hs) := by
  intro i j hij
  apply finiteTimeGrid_monotone s hs
  exact Fin.mk_le_mk.mpr (by omega)

private lemma finiteTimeGridNat_eq (s : Finset Time) (hs : s.Nonempty)
    (i : Fin ((s.card - 1) + 1)) :
    finiteTimeGridNat s hs i.val = finiteTimeGrid s hs i := by
  simp only [finiteTimeGridNat]
  have hi : i.val ≤ s.card - 1 := Nat.le_of_lt_succ i.isLt
  simp [Nat.min_eq_left hi]

/-- Reading selected coordinates of a vector, with `none`
representing the zero coordinate at a block's initial time, is measurable. -/
private lemma measurable_optionalCoordinateProjection {I J E : Type*}
    [Zero E] [MeasurableSpace E] (query : J → Option I) :
    Measurable (fun v : I → E => fun j => (query j).elim 0 v) := by
  rw [measurable_pi_iff]
  intro j
  cases hq : query j with
  | none => simp
  | some i => simpa [hq] using (measurable_pi_apply i :
      Measurable (fun v : I → E => v i))

/-- A queried observation time in a block either is the initial time, or
corresponds to an elementary grid interval ending at that time. -/
private noncomputable def finiteBlockQueryIndex (s : Finset Time) (hs : s.Nonempty)
    (a b x : s) (hax : a ≤ x) (hxb : x ≤ b) :
    Option (Finset.Ico (finiteTimeGridIndex s hs a).val
      (finiteTimeGridIndex s hs b).val) := by
  classical
  by_cases hxa : x = a
  · exact none
  · have haxlt : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
    have hidxlt := finiteTimeGridIndex_strictMono s hs haxlt
    have hidxle := (finiteTimeGridIndex_strictMono s hs).monotone hxb
    exact some ⟨(finiteTimeGridIndex s hs x).val - 1,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩

omit [MeasurableSpace Ω] in
/-- Reading the coordinate selected by `finiteBlockQueryIndex` gives exactly
the observed process displacement. -/
private lemma finiteBlockQueryIndex_eval {E : Type*} [AddGroup E]
    (s : Finset Time) (hs : s.Nonempty)
    (a b x : s) (hax : a ≤ x) (hxb : x ≤ b)
    (X : Time → Ω → E) (ω : Ω) :
    (finiteBlockQueryIndex s hs a b x hax hxb).elim 0 (fun i =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω - X a ω) =
      X x ω - X a ω := by
  classical
  by_cases hxa : x = a
  · subst x
    simp [finiteBlockQueryIndex]
  · have haxlt : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
    have hidxlt := finiteTimeGridIndex_strictMono s hs haxlt
    have hpos : 0 < (finiteTimeGridIndex s hs x).val := by omega
    have hnat : (finiteTimeGridIndex s hs x).val - 1 + 1 =
        (finiteTimeGridIndex s hs x).val := by omega
    simp only [finiteBlockQueryIndex, dite_eq_right hxa, Option.elim_some]
    rw [hnat, finiteTimeGridNat_eq s hs (finiteTimeGridIndex s hs x),
      finiteTimeGrid_index s hs x]

/-- For arbitrary observation times on a common finite grid, all sampled
positions in two consecutive blocks form independent vectors. The positions
are measured relative to the left endpoint of their own block. -/
private theorem HasIndepIncrements.indepFun_finiteGridBlockPositions
    {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P)
    (hXmeas : ∀ t, AEMeasurable (X t) P)
    (s : Finset Time) (hs : s.Nonempty)
    (a b c : Fin ((s.card - 1) + 1)) :
    (fun ω (i : Finset.Ico a.val b.val) =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω -
        X (finiteTimeGrid s hs a) ω) ⟂ᵢ[P]
    (fun ω (i : Finset.Ico b.val c.val) =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω -
        X (finiteTimeGrid s hs b) ω) := by
  let t := finiteTimeGridNat s hs
  have ht : Monotone t := finiteTimeGridNat_monotone s hs
  have hXt : ∀ i, AEMeasurable (X (t i)) P := fun i => hXmeas (t i)
  have h := BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_adjacentBlockPositionVectors (hX := hX) t ht hXt a.val b.val c.val
  simpa [t, finiteTimeGridNat_eq s hs a,
    finiteTimeGridNat_eq s hs b] using h

/-- The same finite-dimensional independence statement with block endpoints
specified as observation times rather than grid indices. -/
private theorem HasIndepIncrements.indepFun_finiteObservationBlockPositions
    {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P)
    (hXmeas : ∀ t, AEMeasurable (X t) P)
    (s : Finset Time) (hs : s.Nonempty) (a b c : s) :
    (fun ω (i : Finset.Ico (finiteTimeGridIndex s hs a).val
        (finiteTimeGridIndex s hs b).val) =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω - X a ω) ⟂ᵢ[P]
    (fun ω (i : Finset.Ico (finiteTimeGridIndex s hs b).val
        (finiteTimeGridIndex s hs c).val) =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω - X b ω) := by
  have h := BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_finiteGridBlockPositions (hX := hX) hXmeas s hs
    (finiteTimeGridIndex s hs a) (finiteTimeGridIndex s hs b)
    (finiteTimeGridIndex s hs c)
  simpa [finiteTimeGrid_index] using h

/-- Arbitrary coordinate projections of two finite block position vectors
remain independent. This includes each block's zero-valued initial point. -/
private theorem HasIndepIncrements.indepFun_projectedFiniteObservationBlocks
    {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P)
    (hXmeas : ∀ t, AEMeasurable (X t) P)
    (s : Finset Time) (hs : s.Nonempty) (a b c : s)
    {J K : Type*}
    (left : J → Option (Finset.Ico (finiteTimeGridIndex s hs a).val
      (finiteTimeGridIndex s hs b).val))
    (right : K → Option (Finset.Ico (finiteTimeGridIndex s hs b).val
      (finiteTimeGridIndex s hs c).val)) :
    (fun ω j => (left j).elim 0 (fun i =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω - X a ω)) ⟂ᵢ[P]
    (fun ω j => (right j).elim 0 (fun i =>
      X (finiteTimeGridNat s hs (i.val + 1)) ω - X b ω)) := by
  exact (BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_finiteObservationBlockPositions (hX := hX) hXmeas s hs a b c).comp
    (measurable_optionalCoordinateProjection left)
    (measurable_optionalCoordinateProjection right)

/-- Any two families of queried observation times in adjacent blocks have
independent displacement vectors. The query index types may be arbitrary;
finite-dimensional applications take them to be finite subsets of time. -/
lemma HasIndepIncrements.indepFun_finiteObservationQueries
    {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P)
    (hXmeas : ∀ t, AEMeasurable (X t) P)
    (s : Finset Time) (hs : s.Nonempty) (a b c : s)
    {J K : Type*} (left : J → s) (right : K → s)
    (hleft : ∀ j, a ≤ left j ∧ left j ≤ b)
    (hright : ∀ k, b ≤ right k ∧ right k ≤ c) :
    (fun ω j => X (left j) ω - X a ω) ⟂ᵢ[P]
    (fun ω k => X (right k) ω - X b ω) := by
  let qleft j := finiteBlockQueryIndex s hs a b (left j)
    (hleft j).1 (hleft j).2
  let qright k := finiteBlockQueryIndex s hs b c (right k)
    (hright k).1 (hright k).2
  have h := BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_projectedFiniteObservationBlocks (hX := hX) hXmeas s hs
    a b c qleft qright
  convert h using 1
  · funext ω j
    exact (finiteBlockQueryIndex_eval s hs a b (left j)
      (hleft j).1 (hleft j).2 X ω).symm
  · funext ω k
    exact (finiteBlockQueryIndex_eval s hs b c (right k)
      (hright k).1 (hright k).2 X ω).symm

end ProbabilityTheory
