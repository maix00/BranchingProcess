/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Process.RandomWalk.Fluctuation.Reflection.Stationary
public import BranchProc.Probability.Process.RandomWalk.Path.Basic
public import BranchProc.Probability.Sequence.IID.Basic
public import Mathlib.Probability.Independence.ZeroOne

namespace BranchProc

/-!
# Unboundedness of centered random walks

## Public declarations

* `BranchProc.ProbabilityTheory.HasLaw.ae_not_bddAbove_displacement_of_zeroMean`:
  an observed sequence with integrable iid real increment law of mean zero
  that is not almost surely zero has an almost surely unbounded-above
  partial-sum path. No variance or separately supplied probability instance
  on the realization space is assumed.

This is the unbounded-above part of the centered oscillation result used by
Russell Lyons, *A Simple Path to Biggins' Martingale Convergence for Branching
Random Walk* (1997), corrected 20 April 2012, p. 4, following (7),
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. We prove it using native
Kolmogorov zero-one and the stationary reflection obstruction; we do not
assume integrability of the all-time maximum.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

private lemma bddAbove_displacement_tail_iff (ξ : ℕ → ℝ) (k : ℕ) :
    BddAbove (Set.range (fun n => AdditivePath.displacement n (fun j => ξ (k+j)))) ↔
      BddAbove (Set.range (fun n => AdditivePath.displacement n ξ)) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := (Set.finite_range (fun n : Fin k =>
      AdditivePath.displacement n.val ξ)).bddAbove
    refine ⟨max b (AdditivePath.displacement k ξ + c), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < k
    · exact (hb (Set.mem_range_self (⟨n, hn⟩ : Fin k))).trans (le_max_left _ _)
    · have hk : k ≤ n := Nat.le_of_not_gt hn
      change AdditivePath.displacement n ξ ≤ _
      rw [← Nat.add_sub_of_le hk, AdditivePath.displacement_add]
      have hd := hc (Set.mem_range_self (n-k))
      have hh := le_max_right b (AdditivePath.displacement k ξ + c)
      linarith
  · rintro ⟨c, hc⟩
    refine ⟨c - AdditivePath.displacement k ξ, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hh := hc (Set.mem_range_self (k+n))
    rw [AdditivePath.displacement_add] at hh
    linarith

private lemma measurableSet_bddAbove_displacement_tail :
    MeasurableSet[limsup (fun n : ℕ => MeasurableSpace.comap
      (fun ξ : ℕ → ℝ => ξ n) inferInstance) atTop]
      {ξ : ℕ → ℝ | BddAbove (Set.range (fun n => AdditivePath.displacement n ξ))} := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro k
  let m : MeasurableSpace (ℕ → ℝ) := ⨆ i ≥ k,
    MeasurableSpace.comap (fun ξ : ℕ → ℝ => ξ i) inferInstance
  have hm : @Measurable (ℕ → ℝ) (ℕ → ℝ) m MeasurableSpace.pi
      (fun ξ j => ξ (k+j)) := by
    apply measurable_pi_iff.mpr
    intro j
    exact Measurable.of_comap_le (le_iSup_of_le (k+j)
      (le_iSup_of_le (Nat.le_add_right k j) le_rfl))
  have hB := measurableSet_bddAbove_range (fun n => displacement_measurable (E := ℝ) n)
  have hh := hB.preimage hm
  convert hh using 1
  ext ξ
  exact (bddAbove_displacement_tail_iff ξ k).symm

/-- Centered integrable nondegenerate iid increments have an unbounded-above
path. This is the first-moment oscillation input in Lyons (1997), corrected
version p. 4, following (7); finite variance is not required. -/
private lemma ae_not_bddAbove_canonical_of_zeroMean
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hmean : (∫ x, x ∂ν) = 0) (hne : ¬(id : ℝ → ℝ) =ᵐ[ν] 0) :
    ∀ᵐ ξ ∂iidSequenceLaw ν,
      ¬BddAbove (Set.range (fun n => AdditivePath.displacement n ξ)) := by
  classical
  let P := iidSequenceLaw ν
  let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ j => ξ (1+j)
  have hshift : Measurable shift := measurable_natAdd 1
  have hshiftlaw : P.map shift = P := iidSequenceLaw_map_natAdd ν 1
  have hcoords := iidSequenceLaw_independent ν
  have hzeroone := measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n => (measurable_pi_apply n).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hcoords) measurableSet_bddAbove_displacement_tail
  rcases hzeroone with hzero | hone
  · exact (ae_iff.mpr (by simpa only [not_not] using hzero))
  have hbd : ∀ᵐ ξ ∂P, BddAbove (Set.range (fun n => AdditivePath.displacement n ξ)) := by
    apply ae_iff.mpr
    change P ({ξ : ℕ → ℝ | BddAbove
      (Set.range (fun n => AdditivePath.displacement n ξ))}ᶜ) = 0
    rw [measure_compl (measurableSet_bddAbove_range
      (fun n => displacement_measurable (E := ℝ) n)) (measure_ne_top P _)]
    simp only [P, measure_univ, hone, tsub_self]
  have hbdtail : ∀ᵐ ξ ∂P,
      BddAbove (Set.range (fun n => AdditivePath.displacement n (shift ξ))) :=
    hbd.mono (fun ξ hξ => (bddAbove_displacement_tail_iff ξ 1).mpr hξ)
  let M : (ℕ → ℝ) → ℝ := fun ξ => ⨆ n, AdditivePath.displacement n ξ
  have hM : Measurable M := Measurable.iSup (fun n => displacement_measurable n)
  have hstationary : IdentDistrib M (M ∘ shift) P P := by
    refine ⟨hM.aemeasurable, (hM.comp hshift).aemeasurable, ?_⟩
    rw [← Measure.map_map hM hshift, hshiftlaw]
  have hheadtail : (fun ξ : ℕ → ℝ => ξ 0) ⟂ᵢ[P] shift := by
    have hh := iIndepFun.indepFun_set ({0} : Set ℕ) (Set.Ici 1)
      (by simp) hcoords (fun n => measurable_pi_apply n)
    have hh' := hh.comp
      (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Set ℕ)))
      (measurable_pi_iff.mpr (fun j => measurable_pi_apply
        (⟨1+j, Nat.le_add_right 1 j⟩ : Set.Ici 1)))
    exact hh'
  have hindep : (fun ξ : ℕ → ℝ => ξ 0) ⟂ᵢ[P] (M ∘ shift) :=
    hheadtail.comp measurable_id hM
  have hnonneg : ∀ᵐ ξ ∂P, 0 ≤ (M ∘ shift) ξ := by
    filter_upwards [hbdtail] with ξ hξ
    simpa only [M, Function.comp_def, AdditivePath.displacement_zero] using le_ciSup hξ 0
  have hrec : ∀ᵐ ξ ∂P, M ξ = max 0 (ξ 0 + (M ∘ shift) ξ) := by
    filter_upwards [hbd, hbdtail] with ξ hb ht
    apply le_antisymm
    · apply ciSup_le
      intro n
      cases n with
      | zero => simpa only [AdditivePath.displacement_zero] using le_max_left 0 _
      | succ n =>
        rw [AdditivePath.displacement_succ_eq_head_add_tail]
        have hh := le_ciSup ht n
        have hm := le_max_right (0 : ℝ) (ξ 0 + (M ∘ shift) ξ)
        change AdditivePath.displacement n (shift ξ) ≤ (M ∘ shift) ξ at hh
        have hp : AdditivePath.displacement n (fun j => ξ (j+1)) ≤ (M ∘ shift) ξ := by
          simpa only [shift, Nat.add_comm 1] using hh
        linarith
    · apply max_le
      · simpa only [M, AdditivePath.displacement_zero] using le_ciSup hb 0
      · have hh : (M ∘ shift) ξ ≤ M ξ - ξ 0 := by
          apply ciSup_le
          intro n
          have hn := le_ciSup hb (n+1)
          rw [AdditivePath.displacement_succ_eq_head_add_tail] at hn
          change AdditivePath.displacement n (shift ξ) ≤ M ξ - ξ 0
          simpa only [shift, Nat.add_comm 1] using (le_sub_iff_add_le.mpr
            (by simpa only [add_comm] using hn))
        linarith
  have hhead : HasLaw (fun ξ : ℕ → ℝ => ξ 0) ν P :=
    ⟨(measurable_pi_apply 0).aemeasurable, iidSequenceLaw_map_apply ν 0⟩
  have hihead : Integrable (fun ξ : ℕ → ℝ => ξ 0) P := hhead.integrable hi
  have hmeanhead : (∫ ξ : ℕ → ℝ, ξ 0 ∂P) = 0 := by
    calc
      _ = ∫ x : ℝ, x ∂ν := by
        simpa only [Function.comp_def, id_eq] using hhead.integral_comp hi.aestronglyMeasurable
      _ = 0 := hmean
  have heq := ae_eq_zero_of_stationary_reflection hihead hmeanhead
    hstationary hindep hnonneg hrec
  apply False.elim
  apply hne
  rw [← hhead.map_eq]
  exact ae_map_iff (measurable_pi_apply 0).aemeasurable
    (measurableSet_eq_fun measurable_id measurable_const) |>.mpr heq

end ProbabilityTheory.RandomWalk

namespace ProbabilityTheory.HasLaw
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasLaw
open _root_.MeasureTheory

/-- Transport the centered unboundedness theorem through the complete iid
increment law; no probability instance on the realization space is supplied. -/
theorem ae_not_bddAbove_displacement_of_zeroMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (iidSequenceLaw ν) P) (hi : Integrable id ν)
    (hmean : (∫ x, x ∂ν) = 0) (hne : ¬(id : ℝ → ℝ) =ᵐ[ν] 0) :
    ∀ᵐ ω ∂P, ¬BddAbove (Set.range (fun n => AdditivePath.displacement n (X ω))) := by
  have hh := RandomWalk.ae_not_bddAbove_canonical_of_zeroMean ν hi hmean hne
  rw [← hX.map_eq] at hh
  exact ae_of_ae_map hX.aemeasurable hh

end ProbabilityTheory.HasLaw
