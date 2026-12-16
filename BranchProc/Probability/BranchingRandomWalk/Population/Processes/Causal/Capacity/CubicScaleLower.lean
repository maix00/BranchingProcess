/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.Population
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.CubicScale
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Admissible.Real

/-!
# Lower capacity bound for the guarded finite sublevel population

## Public declarations

* `mem_selectedBy_sublevel_of_surviving_history`: A genuine path satisfying every upper barrier belongs to the guarded selected population.
* `ae_all_rootIndexed_leftLocallyFinite`: Boundary normalization gives left-local finiteness at every countable coordinate a.s.
* `card_le_selectedBy_sublevel_of_surviving_family`: The cardinality of any surviving path family is bounded by the actual selected population.
* `ae_eventually_sublevelPopulation_gt_width`: The guarded finite selected population exceeds exp(a width(t/N)) at every generation a.s.
* `exists_ae_eventually_sublevelPopulation_gt_capacity_at_cubic_scale`: Starting floor(exp(a(h(0)+2ε))) roots, the actual sublevel population exceeds floor(exp(a h(t/N))) uniformly eventually a.s.

* `sum_markedPathCount_le_selectedBy_sublevel_terminal`: Marked counts supported below a barrier and a terminal cutoff bound the corresponding guarded sublevel.
* `sum_markedPathCount_le_selectedBy_sublevel`: Any bounded marked count whose support stays below the barrier is bounded by the guarded population.
* `ae_eventually_small_root_guarded_population_gt`: A smaller initial population attains the nested corridor lower bound under the outer barrier.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

section
attribute [local instance] Classical.propDecidable Classical.decEq
theorem mem_selectedBy_sublevel_of_surviving_history
    (field : RootIndexed.StepField ℕ ℕ ℝ)
    (hfinite : ∀ p : RootIndexed.TreeNode ℕ ℕ, (field p.1 p.2).IsLeftLocallyFinite)
    (A : Finset ℕ) (threshold : ℕ → ℝ) (r : ℕ) (hr : r ∈ A)
    (u : TreeNode ℕ) (hs : surviveAlong (field r) [] u)
    (hpath : ∀ j : Fin (u.length+1),
      pathHistory realPotential u.length 0 (field r) u j ≤ threshold j) :
    (r,u) ∈ RootIndexed.CausalPopulation.selectedBy
      (RootIndexed.initialPopulation (α:=ℕ) A)
      (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
      (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
      u.length field := by
  classical
  let init := RootIndexed.initialPopulation (α:=ℕ) A
  let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
  let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
      (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
        (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold
  change (r,u) ∈ RootIndexed.CausalPopulation.selectedBy init keep hf u.length field
  induction u using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil,RootIndexed.CausalPopulation.selectedBy_zero,init]
    exact RootIndexed.mem_initialPopulation_iff.mpr ⟨r,hr,rfl⟩
  | append_singleton u i ih =>
    have hs' := (surviveAlong_root_append_singleton_iff (field r) u i).mp hs
    have hp : ∀ j : Fin (u.length+1),
        pathHistory realPotential u.length 0 (field r) u j ≤ threshold j := by
      intro j
      let j' : Fin ((u++[i]).length+1) := ⟨j,by simp⟩
      have hh := hpath j'
      simpa only [pathHistory,j',List.take_append_of_le_length (Nat.le_of_lt_succ j.isLt)] using hh
    have hparent := ih hs'.1 hp
    rw [List.length_append,List.length_singleton]
    apply (RootIndexed.CausalPopulation.mem_selectedBy_succ init keep hf _ _ _).mpr
    refine ⟨?_,?_⟩
    · exact Combinatorics.Branching.Population.childAddress_mem_childrenAtGeneration
        u.length _ field (r,u) hparent rfl i hs'.2
    · refine ⟨fun p _ => hfinite p,?_⟩
      have he := RootIndexed.CausalPopulation.pathHistory_eq_positionAtGeneration (fun _ : ℕ => (0:ℝ)) id measurable_id
        (u++[i]).length field (r,u++[i]) rfl (Fin.last (u++[i]).length)
      have hlast := hpath (Fin.last (u++[i]).length)
      change pathHistory realPotential _ _ _ _ _ ≤ _ at hlast
      rw [show realPotential = (⟨id,measurable_id⟩ : Potential ℝ) from rfl,he] at hlast
      have ht : (u++[i]).take (u.length+1) = u++[i] := by
        rw [← show (u++[i]).length = u.length+1 by simp,List.take_length]
      simpa [RootIndexed.observedPositionAtGeneration,Fin.val_last,ht] using hlast

theorem ae_all_rootIndexed_leftLocallyFinite
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ) :
    ∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ p : RootIndexed.TreeNode ℕ ℕ, (field p.1 p.2).IsLeftLocallyFinite := by
  apply ae_all_iff.mpr
  intro p
  have hmap := RootIndexed.stepFieldLaw_coordinate_marginal μ p.1 p.2
  have hm : Measurable (fun ω : RootIndexed.StepField ℕ ℕ ℝ => ω p.1 p.2) :=
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact ae_of_ae_map hm.aemeasurable (hmap.symm ▸ hb.ae_isLeftLocallyFinite)

theorem card_le_selectedBy_sublevel_of_surviving_family
    (field : RootIndexed.StepField ℕ ℕ ℝ)
    (hfinite : ∀ p : RootIndexed.TreeNode ℕ ℕ, (field p.1 p.2).IsLeftLocallyFinite)
    (A : Finset ℕ) (threshold : ℕ → ℝ) (n : ℕ) (T : Finset (ℕ × TreeNode ℕ))
    (hT : ∀ p ∈ T, p.1 ∈ A ∧ p.2.length = n ∧ surviveAlong (field p.1) [] p.2 ∧
      ∀ j : Fin (n+1), pathHistory realPotential n 0 (field p.1) p.2 j ≤ threshold j) :
    T.card ≤ (RootIndexed.CausalPopulation.selectedBy
      (RootIndexed.initialPopulation (α:=ℕ) A)
      (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
      (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
        (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
          (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
      n field).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hr,hd,hs,hpath⟩ := hT p hp
  have hpath' : ∀ j : Fin (p.2.length+1),
      pathHistory realPotential p.2.length 0 (field p.1) p.2 j ≤ threshold j := by
    intro j
    let j' : Fin (n+1) := ⟨j,by rw [← hd]; exact j.isLt⟩
    simpa only [pathHistory,j'] using hpath j'
  have h := mem_selectedBy_sublevel_of_surviving_history field hfinite A threshold p.1 hr p.2 hs hpath'
  rw [hd] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem tsum_measure_sublevelPopulation_width_failure_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ)))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ∀ v, ε < upper v-lower v) (hε4 : ε ≤ 4)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    (hwidth₀ : upper ⊥ - lower ⊥ = h₀) :
    (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ t : Fin (N+1),
        let threshold := fun k : ℕ => upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/N))*(N:ℝ)^(1/3:ℝ)
        ¬ Real.exp ((N:ℝ)^(1/3:ℝ)*((upper-lower) (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)))) <
          ((RootIndexed.CausalPopulation.selectedBy
            (RootIndexed.initialPopulation (α:=ℕ) (A N))
            (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
            (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
              (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
                (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
            t ω).card:ℝ)}) ≠ ∞ := by
  have hfinite := tsum_measure_barrier_population_failure_ne_top realPotential μ hb hcenter hvar hEscape
    lower upper hw h₀ ε hh₀ hε hbalance hl hu htail hεw hε4 A hA hwidth₀
  apply ne_top_of_le_ne_top hfinite
  apply tsum_le_tsum
  intro N
  apply measure_mono_ae
  filter_upwards [ae_all_rootIndexed_leftLocallyFinite μ hb] with ω hf
  intro hω
  obtain ⟨t,ht⟩ := hω
  refine ⟨t,?_⟩
  rintro ⟨T,hT,hpath⟩
  have hcard := card_le_selectedBy_sublevel_of_surviving_family ω hf (A N)
    (fun k => upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/N))*(N:ℝ)^(1/3:ℝ)) t T hpath
  exact ht (hT.trans_le (by exact_mod_cast hcard))

theorem ae_eventually_sublevelPopulation_gt_width
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ)))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ∀ v, ε < upper v-lower v) (hε4 : ε ≤ 4)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    (hwidth₀ : upper ⊥ - lower ⊥ = h₀) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ t : Fin (N+1),
        let threshold := fun k : ℕ => upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/N))*(N:ℝ)^(1/3:ℝ)
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper-lower) (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)))) <
          ((RootIndexed.CausalPopulation.selectedBy
            (RootIndexed.initialPopulation (α:=ℕ) (A N))
            (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
            (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
              (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
                (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
            t ω).card:ℝ) := by
  have hfinite := tsum_measure_sublevelPopulation_width_failure_ne_top μ hb hcenter hvar hEscape
    lower upper hw h₀ ε hh₀ hε hbalance hl hu htail hεw hε4 A hA hwidth₀
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with N hN
  intro t
  by_contra hbad
  exact hN ⟨t,hbad⟩

set_option maxHeartbeats 1000000 in
theorem exists_tsum_measure_sublevelPopulation_capacity_failure_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (ε : ℝ) (hε : 0 < ε)
    (hεh : ∀ t, ε < h t) (hε4 : ε ≤ 4)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp ((ε/4)*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ upper : C(unitInterval,ℝ),
      (∀ t : unitInterval, upper t = -h 0+ε+h t+Real.pi^2/2 *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) *
        (∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))) ∧
      (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root:=ℕ) μ)
        {ω | ∃ t : Fin (N+1),
          let a := (N:ℝ)^(1/3:ℝ)
          let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
          let threshold := fun k : ℕ => upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/N))*a
          ¬ ⌊Real.exp (a*h (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)))⌋₊ <
            (RootIndexed.CausalPopulation.selectedBy
              (RootIndexed.initialPopulation (α:=ℕ) A)
              (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
              (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
                (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
                  (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
              t ω).card}) ≠ ∞ := by
  let σ₂ := ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ)
  let b := -h 0+ε
  let C := Real.pi^2/2 * σ₂
  have hh : ∀ t, 0 < h t := fun t => hε.trans (hεh t)
  obtain ⟨lower,upper,hw,hwidth,hl0,hu0,hbal⟩ :=
    BranchProc.Skorokhod.PathClass.StepCorridor.exists_integrated_corridorBounds h hh b C
  have hbal' (t : unitInterval) : lower t = -h 0+ε + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * σ₂ := by
    rw [hbal]
    dsimp [b,C]
    ring
  refine ⟨upper,?_ ,?_⟩
  · intro t
    have hd : (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) =
        ∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x _
      change (upper (Set.projIcc 0 1 zero_le_one x)-lower (Set.projIcc 0 1 zero_le_one x))^(-(2:ℝ)) = _
      rw [hwidth]
    have hl := hbal' t
    rw [hd] at hl
    linarith [hwidth t]
  · have hl : lower ⊥ < 0 := by
      change lower 0 < 0
      rw [hl0]
      dsimp [b]
      linarith [hεh 0]
    have hu : 0 < upper ⊥ := by
      change 0 < upper 0
      rw [hu0]
      dsimp [b]
      linarith
    let A := fun N : ℕ => Finset.range ⌊Real.exp ((N:ℝ)^(1/3:ℝ)*(h 0+2*ε))⌋₊
    have hA : ∀ N, (A N).card = ⌊Real.exp ((N:ℝ)^(1/3:ℝ)*(h 0+2*ε))⌋₊ := by
      simp [A]
    have hεw : ∀ v, ε < upper v-lower v := fun v => (hwidth v).symm ▸ hεh v
    have hw0 : upper ⊥-lower ⊥ = h 0 := hwidth 0
    have hpop := tsum_measure_sublevelPopulation_width_failure_ne_top μ hb hcenter hvar hEscape
      lower upper hw (h 0) ε (hh 0) hε hbal' hl hu htail hεw hε4 A hA hw0
    apply ne_top_of_le_ne_top hpop
    apply tsum_le_tsum
    intro N
    apply measure_mono
    intro ω hω
    obtain ⟨t,ht⟩ := hω
    refine ⟨t,?_⟩
    dsimp only at ht ⊢
    intro hgood
    apply ht
    apply (Nat.floor_lt (Real.exp_nonneg _)).2
    change Real.exp ((N:ℝ)^(1/3:ℝ)*(upper _-lower _)) < _ at hgood
    rw [hwidth] at hgood
    exact hgood



set_option maxHeartbeats 1000000 in
theorem exists_ae_eventually_sublevelPopulation_gt_capacity_at_cubic_scale
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw realPotential (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval,ℝ)) (ε : ℝ) (hε : 0 < ε)
    (hεh : ∀ t, ε < h t) (hε4 : ε ≤ 4)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp ((ε/4)*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ upper : C(unitInterval,ℝ),
      (∀ t : unitInterval, upper t = -h 0+ε+h t+Real.pi^2/2 *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) *
        (∫ x, x^2 ∂(tiltedPotentialLaw realPotential (-1) μ))) ∧
      ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ), ∀ᶠ N : ℕ in atTop,
        ∀ t : Fin (N+1),
          let a := (N:ℝ)^(1/3:ℝ)
          let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
          let threshold := fun k : ℕ => upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/N))*a
          ⌊Real.exp (a*h (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)))⌋₊ <
            (RootIndexed.CausalPopulation.selectedBy
              (RootIndexed.initialPopulation (α:=ℕ) A)
              (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
              (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
                (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
                  (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
              t ω).card := by
  obtain ⟨upper,hu,hfinite⟩ := exists_tsum_measure_sublevelPopulation_capacity_failure_ne_top
    μ hb hcenter hvar hEscape h ε hε hεh hε4 htail
  refine ⟨upper,hu,?_⟩
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with N hN
  intro t
  by_contra hbad
  exact hN ⟨t,hbad⟩

/-- A marked count with a terminal cutoff bounds the corresponding guarded sublevel count. -/
theorem sum_markedPathCount_le_selectedBy_sublevel_terminal
    (field : RootIndexed.StepField ℕ ℕ ℝ)
    (hfinite : ∀ p : RootIndexed.TreeNode ℕ ℕ, (field p.1 p.2).IsLeftLocallyFinite)
    (A : Finset ℕ) (threshold : ℕ → ℝ) (n : ℕ)
    (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hunit : ∀ p, F p ≤ 1)
    (x : ℝ) (hend : ∀ p, F p ≠ 0 → p.1 (Fin.last n) ≤ x)
    (hF : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), p.1 j ≤ threshold j) :
    (∑ r ∈ A, State.markedPathCount 0 (relativeSpinalWeight (ι:=ℕ) realPotential)
      n F (stateTree (fun x e => x+realPotential e) 0 (field r))) ≤
      (((RootIndexed.CausalPopulation.selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) A)
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ x)).card:ℝ≥0∞) := by
  classical
  let S := RootIndexed.CausalPopulation.selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) A)
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        n field
  let S' := S.filter (fun q =>
    (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ x)
  let T := fun r => stateTree (fun x e => x+realPotential e) 0 (field r)
  let mark := relativeSpinalWeight (ι:=ℕ) realPotential
  let E := {p : ℕ × TreeNode ℕ | p.1 ∈ A ∧ State.markedPathPayoff 0 0 mark n F p.2 (T p.1) ≠ 0}
  have hE : E ⊆ (S' : Set (ℕ × TreeNode ℕ)) := by
    intro p hp
    obtain ⟨hr,hpay⟩ := hp
    obtain ⟨hd,hs,hpath⟩ := raw_path_of_nonzero_markedPayoff realPotential 0 0 mark 0 n F
      {q | ∀ j : Fin (n+1), q j ≤ threshold j} (fun q hq => hF q hq) (field p.1) p.2 hpay
    have hpath' : ∀ j : Fin (p.2.length+1),
        pathHistory realPotential p.2.length 0 (field p.1) p.2 j ≤ threshold j := by
      intro j
      let j' : Fin (n+1) := ⟨j,by rw [← hd]; exact j.isLt⟩
      simpa only [pathHistory,j'] using hpath j'
    have hm := mem_selectedBy_sublevel_of_surviving_history field hfinite A threshold p.1 hr p.2 hs hpath'
    rw [hd] at hm
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    obtain ⟨_,_,hterminal⟩ := raw_path_of_nonzero_markedPayoff realPotential 0 0 mark 0 n F
      {q | q (Fin.last n) ≤ x} (fun q hq => hend q hq) (field p.1) p.2 hpay
    change pathHistory realPotential n 0 (field p.1) p.2 (Fin.last n) ≤ x at hterminal
    change pathHistory realPotential n 0 (field p.1) p.2 ⟨n, Nat.lt_succ_self n⟩ ≤ x at hterminal
    rw [pathHistory_last realPotential n 0 (field p.1) p.2 hd] at hterminal
    simpa [RootIndexed.BranchingWalk.ofStepField, RootIndexed.BranchingWalk.position,
      Spine.pathPotential, RootIndexed.position, RootIndexed.displace, realPotential] using hterminal
  refine (sum_markedPathCount_le_encard_eligible A 0 0 mark n F hunit T).trans ?_
  change (E.encard:ℝ≥0∞) ≤ (S'.card:ℝ≥0∞)
  have hcard := Set.encard_mono hE
  rw [Set.encard_coe_eq_coe_finsetCard] at hcard
  exact_mod_cast hcard


theorem sum_markedPathCount_le_selectedBy_sublevel
    (field : RootIndexed.StepField ℕ ℕ ℝ)
    (hfinite : ∀ p : RootIndexed.TreeNode ℕ ℕ, (field p.1 p.2).IsLeftLocallyFinite)
    (A : Finset ℕ) (threshold : ℕ → ℝ) (n : ℕ)
    (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hunit : ∀ p, F p ≤ 1)
    (hF : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), p.1 j ≤ threshold j) :
    (∑ r ∈ A, State.markedPathCount 0 (relativeSpinalWeight (ι:=ℕ) realPotential)
      n F (stateTree (fun x e => x+realPotential e) 0 (field r))) ≤
      ((RootIndexed.CausalPopulation.selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) A)
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        n field).card:ℝ≥0∞) := by
  classical
  refine (sum_markedPathCount_le_selectedBy_sublevel_terminal field hfinite A threshold n F
    hunit (threshold n) (fun p hp => hF p hp (Fin.last n)) hF).trans ?_
  exact_mod_cast Finset.card_filter_le _ _


theorem ae_eventually_small_root_guarded_population_gt
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
    ∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let A := Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊
      let threshold := fun k : ℕ => a * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      ENNReal.ofReal (Real.exp (a*(h v-η))) <
      ((RootIndexed.CausalPopulation.selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) A)
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        (horizon n) field).card:ℝ≥0∞) := by
  obtain ⟨ε,hε,h3ε,h2ε,l,u,hw,hupper,hcount⟩ :=
    ae_eventually_small_root_nested_marked_count realPotential μ hb hcenter hvar hEscape
      h hpos η hη hv horizon hh ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  filter_upwards [hcount,ae_all_rootIndexed_leftLocallyFinite μ hb] with field hfield hfinite
  filter_upwards [hfield] with n hn
  dsimp only at hn ⊢
  let a := (n:ℝ)^(1/3:ℝ)
  let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
      {p | (∀ j : Fin (horizon n+1),
        l (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
        p.1 j ≤ u (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
        ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
         p.1 (Fin.last (horizon n)) ≤ (u v)*a)}
  refine hn.trans_le (sum_markedPathCount_le_selectedBy_sublevel field hfinite
    (Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊) _ (horizon n) (G.indicator (fun _ => 1)) ?_ ?_)
  · intro p
    by_cases hmem : p ∈ G <;> simp [Set.indicator, hmem]
  · intro p hp j
    have hm : p ∈ G := by
      by_contra hn
      exact hp (by simp [Set.indicator_of_notMem hn])
    have hbound := (hm.1 j).2
    have hu := hupper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
    have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact hbound.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu ha)
/-- The guarded population inherits the quantitative marked-corridor estimate. -/
theorem eventually_measure_small_root_guarded_population_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let A := Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊
      let threshold := fun k : ℕ => a * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
      ((RootIndexed.CausalPopulation.selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) A)
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        (horizon n) field).card:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a*(h v-η)))} ≤
      ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (-ε/2*a)) := by
  obtain ⟨ε,hε,h3ε,h2ε,l,u,hw,hupper,hcount⟩ :=
    eventually_measure_small_root_nested_marked_count_le realPotential μ hb hcenter hvar hEscape
      h hpos η hη hv horizon hh ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  filter_upwards [hcount] with n hn
  dsimp only at hn ⊢
  let a := (n:ℝ)^(1/3:ℝ)
  let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
      {p | (∀ j : Fin (horizon n+1),
        l (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
        p.1 j ≤ u (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
        ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
         p.1 (Fin.last (horizon n)) ≤ (u v)*a)}
  refine le_trans (measure_mono_ae ?_) hn
  filter_upwards [ae_all_rootIndexed_leftLocallyFinite μ hb] with field hfinite hfield
  refine le_trans (sum_markedPathCount_le_selectedBy_sublevel field hfinite
    (Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊) _ (horizon n) (G.indicator (fun _ => 1)) ?_ ?_) hfield
  · intro p
    by_cases hmem : p ∈ G <;> simp [Set.indicator, hmem]
  · intro p hp j
    have hm : p ∈ G := by
      by_contra hn
      exact hp (by simp [Set.indicator_of_notMem hn])
    have hbound := (hm.1 j).2
    have hu := hupper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
    have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact hbound.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu ha)


/-- A guarded population has particles below the lower endpoint plus arbitrarily small slack. -/
theorem eventually_measure_small_root_guarded_terminal_sublevel_le
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let A := Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊
      let threshold := fun k : ℕ => a * (-h 0 + ε +
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      let cutoff := a * (-h 0 + η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ))*
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
      (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
      (((RootIndexed.CausalPopulation.selectedBy
        (RootIndexed.initialPopulation (α:=ℕ) A)
        (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
        (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
          (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        (horizon n) field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ cutoff)).card:ℝ≥0∞) ≤ 1} ≤
      ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (-ε/2*a)) := by
  obtain ⟨ε,hε,h3ε,h2ε,l,u,hw,hupper,γ,hγ,hγw,hcut,hcount⟩ :=
    eventually_measure_small_root_nested_marked_terminal_count_le realPotential μ hb hcenter hvar hEscape
      h hpos η hη hv horizon hh ht htail
  refine ⟨ε,hε,h3ε,h2ε,?_⟩
  filter_upwards [hcount] with n hn
  dsimp only at hn ⊢
  let a := (n:ℝ)^(1/3:ℝ)
  let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
      {p | (∀ j : Fin (horizon n+1),
        l (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
        p.1 j ≤ u (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
        ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
         p.1 (Fin.last (horizon n)) ≤ (u v-γ)*a)}
  refine le_trans (measure_mono_ae ?_) hn
  filter_upwards [ae_all_rootIndexed_leftLocallyFinite μ hb] with field hfinite hfield
  refine le_trans (sum_markedPathCount_le_selectedBy_sublevel_terminal field hfinite
    (Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊) _ (horizon n) (G.indicator (fun _ => 1)) ?_ _ ?_ ?_) hfield
  · intro p
    by_cases hmem : p ∈ G <;> simp [Set.indicator, hmem]
  · intro p hp
    have hm : p ∈ G := by
      by_contra hn
      exact hp (by simp [Set.indicator_of_notMem hn])
    exact hm.2.2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcut (by positivity))
  · intro p hp j
    have hm : p ∈ G := by
      by_contra hn
      exact hp (by simp [Set.indicator_of_notMem hn])
    have hbound := (hm.1 j).2
    have hu := hupper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
    have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact hbound.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu ha)


end

end ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
end BranchProc
