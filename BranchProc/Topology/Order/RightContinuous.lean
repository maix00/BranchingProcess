/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IsLUB

namespace BranchProc

/-!
# Dense observations of right-continuous functions

## Public declarations

- `BranchProc.IsRightContinuous.comp_monotone_continuous`: continuous monotone changes of
  time preserve right continuity.
- `BranchProc.IsRightContinuous.range_subset_of_dense`: if a dense observation set
  contains the terminal endpoint, a closed range constraint on that set
  extends to every time.
- `BranchProc.IsRightContinuous.dist_le_of_dense`: a pairwise distance bound on a dense
  set containing the terminal endpoint holds at all times.
- `BranchProc.IsRightContinuous.eq_of_eqOn_dense`: on a first-countable densely ordered
  time space without a maximum, two right-continuous functions into a Hausdorff
  space agreeing on a dense set agree everywhere.

None of these assertions needs left limits. This is the deterministic part of
passing from a coordinatewise modification to indistinguishable
right-continuous processes. It also supplies the dense-observation step in
continuous-time maximal inequalities before càdlàg regularity is established.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.Topology

namespace IsRightContinuous
open _root_.IsRightContinuous

/-- Continuous monotone changes of time preserve right continuity. -/
theorem comp_monotone_continuous
    {T S E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [PartialOrder S] [TopologicalSpace S] [TopologicalSpace E]
    {f : S → E} (hf : IsRightContinuous f) {ψ : T → S}
    (hψ : Monotone ψ) (hψc : Continuous ψ) : IsRightContinuous (f ∘ ψ) := by
  intro x
  rw [continuousWithinAt_Ioi_iff_Ici]
  refine ContinuousWithinAt.comp (t := Set.Ici (ψ x)) ?_
    hψc.continuousWithinAt fun y hy => hψ hy
  exact continuousWithinAt_Ioi_iff_Ici.1 (hf (ψ x))

/-- A closed range constraint that holds on a dense set of times containing
the top endpoint holds throughout the range of a right-continuous path. -/
theorem range_subset_of_dense
    {T E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [DenselyOrdered T] [FirstCountableTopology T] [OrderTop T]
    {D : Set T} (hD : Dense D) (htop : ⊤ ∈ D)
    {path : T → E} [TopologicalSpace E] (hpath : IsRightContinuous path) {S : Set E}
    (hS : IsClosed S) (hDpath : ∀ t ∈ D, path t ∈ S) :
    Set.range path ⊆ S := by
  rintro _ ⟨t, rfl⟩
  by_cases ht : t = ⊤
  · subst t
    exact hDpath ⊤ htop
  · have httop : t < ⊤ := lt_of_le_of_ne le_top ht
    obtain ⟨u, _, huD, huTendsto⟩ :=
      hD.exists_seq_strictAnti_tendsto_of_lt httop
    have hwithin : Tendsto u atTop (𝓝[Set.Ioi t] t) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨huTendsto, Filter.Eventually.of_forall fun n => (huD n).1.1⟩
    have hvalue : Tendsto (fun n => path (u n)) atTop (𝓝 (path t)) :=
      (hpath t).tendsto.comp hwithin
    exact hS.mem_of_tendsto hvalue
      (Filter.Eventually.of_forall fun n => hDpath (u n) (huD n).2)


/-- Dense observations determine a right-continuous function; a countable
observation set may therefore be used when comparing stochastic modifications. -/
theorem eq_of_eqOn_dense
    {T E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [DenselyOrdered T] [FirstCountableTopology T] [NoMaxOrder T]
    [TopologicalSpace E] [T2Space E]
    {f g : T → E} (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    {D : Set T} (hD : Dense D) (heq : EqOn f g D) : f = g := by
  funext t
  obtain ⟨v, htv⟩ := exists_gt t
  obtain ⟨u, _, huD, huTendsto⟩ := hD.exists_seq_strictAnti_tendsto_of_lt htv
  have hwithin : Tendsto u atTop (𝓝[Set.Ioi t] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨huTendsto, Filter.Eventually.of_forall fun n => (huD n).1.1⟩
  have hf' := (hf t).tendsto.comp hwithin
  have hg' := (hg t).tendsto.comp hwithin
  have heq' : f ∘ u = g ∘ u :=
    funext fun n => heq (huD n).2
  rw [heq'] at hf'
  exact tendsto_nhds_unique hf' hg'

/-- For a right-continuous metric-valued path, an oscillation bound on a dense
time set containing the terminal endpoint holds at every time. -/
theorem dist_le_of_dense
    {T E : Type*} [PseudoMetricSpace E] [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [DenselyOrdered T] [FirstCountableTopology T] [OrderTop T]
    {D : Set T} (hD : Dense D) (htop : ⊤ ∈ D)
    {path : T → E} (hpath : IsRightContinuous path) {bound : ℝ}
    (hDpath : ∀ s ∈ D, ∀ t ∈ D, dist (path s) (path t) ≤ bound) :
    ∀ s t, dist (path s) (path t) ≤ bound := by
  have happrox (x : T) :
      ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
        Tendsto (fun n => path (u n)) atTop (𝓝 (path x)) := by
    by_cases hx : x = ⊤
    · subst x
      exact ⟨fun _ => ⊤, fun _ => htop, tendsto_const_nhds⟩
    · have hxtop : x < ⊤ := lt_of_le_of_ne le_top hx
      obtain ⟨u, _, humem, hulim⟩ :=
        hD.exists_seq_strictAnti_tendsto_of_lt hxtop
      have hwithin : Tendsto u atTop (𝓝[Set.Ioi x] x) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hulim, Filter.Eventually.of_forall fun n => (humem n).1.1⟩
      refine ⟨u, fun n => (humem n).2, ?_⟩
      exact (hpath x).tendsto.comp hwithin
  intro s t
  obtain ⟨us, husD, hus⟩ := happrox s
  obtain ⟨ut, hutD, hut⟩ := happrox t
  have hosc : Tendsto (fun n => dist (path (us n)) (path (ut n))) atTop
      (𝓝 (dist (path s) (path t))) := hus.dist hut
  have hbounded : ∀ᶠ n in atTop,
      dist (path (us n)) (path (ut n)) ∈ Set.Iic bound :=
    Filter.Eventually.of_forall fun n => hDpath (us n) (husD n) (ut n) (hutD n)
  exact isClosed_Iic.mem_of_tendsto hosc hbounded

end IsRightContinuous

end
