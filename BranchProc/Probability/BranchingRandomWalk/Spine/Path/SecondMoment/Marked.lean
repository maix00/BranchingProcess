/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Spinal
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths

/-!
# Spinal second moment of the actual marked path count

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedPathCount_sq_le_spinal_mrca`:
  for any countable offspring alphabet and fixed-slot-measurable family mark,
  under a probability offspring law with E Σ exp(−φ(e_i)) = 1,
  a measurable payoff in [0,1] supported on endpoints at most U satisfies
  E[C²] ≤ exp(U) E_hat[G + Σ_(k<n) G Σ_siblings C_subtree].
  No cross moment or finite-offspring assumption is required. The actual count
  is the existing `State.markedPathCount`; the MRCA inequality is derived from
  the general local-bias theorem through its additive specialization.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.11. The reflected convention uses
exp(−position). This extends the natural-number-indexed count calculation to
arbitrary countable offspring alphabets and arbitrary measurable family marks,
without duplicating the spinal proof.
-/

@[expose] public section

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive

open _root_.MeasureTheory _root_.ProbabilityTheory BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open scoped _root_.ENNReal _root_.Classical

variable {M : Type*} [MeasurableSpace M]
variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Mallein v2 Lemma 3.4, p.11, actual marked-count second moment, before
 estimating the retained descendant integrals by stable tube probabilities. -/
theorem lintegral_markedPathCount_sq_le_spinal_mrca
    {E : Type*} [MeasurableSpace E] (defaultChild : ι)
    (mark : Step ι ℝ × ι → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ι ℝ => mark (ξ, i)))
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    {F : (Fin (n+1) → ℝ) × (Fin n → M) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1) (U : ℝ)
    (hterminal : ∀ p, F p ≠ 0 → p.1 ⟨n,by omega⟩ ≤ U) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    let g (u : List ι) (t : List ι → Option ℝ) :=
      if u.length = n ∧ survive t u then
        F (State.ancestralHistory 0 n u t, fun j : Fin n =>
          mark ((fun i => t (u.take j ++ [i])), u.getD j defaultChild)) else 0
    (∫⁻ t, (State.markedPathCount 0 mark n F t) ^ 2
      ∂State.treeKernel Q (some s.1)) ≤
      ENNReal.ofReal (Real.exp U) * ((∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) +
        ∑ k ∈ Finset.range n, ∫⁻ t,
          g (List.ofFn (spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : ι, if i ≠ spineRay defaultChild t k then
            ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) := by
  dsimp only
  have hd : ∀ t u, State.markedPathPayoff defaultChild 0 mark n F u t ≠ 0 → u.length = n := by
    intro t u h
    by_cases hu : u.length = n
    · exact hu
    · exact False.elim (h (by simp [State.markedPathPayoff,hu]))
  have hu : ∀ u t, State.markedPathPayoff defaultChild 0 mark n F u t ≤ 1 := by
    intro u t
    unfold State.markedPathPayoff
    split_ifs
    · exact hunit _
    · exact zero_le_one
  have hend : ∀ t u, State.markedPathPayoff defaultChild 0 mark n F u t ≠ 0 → ∃ y, t u = some y ∧ y ≤ U := by
    intro t u h
    have hh : u.length = n ∧ survive t u := by
      by_contra hh
      exact h (by simp [State.markedPathPayoff,hh])
    obtain ⟨y,hy⟩ := hh.2
    refine ⟨y,hy,?_⟩
    have hf : F (State.ancestralHistory 0 n u t,
        fun j : Fin n => mark
          ((fun i => t (u.take j ++ [i])),u.getD j defaultChild)) ≠ 0 := by
      simpa only [State.markedPathPayoff,ite_eq_left hh] using h
    have hp := hterminal _ hf
    simpa only [State.ancestralHistory,← hh.1,List.take_length,hy,Option.getD_some] using hp
  have h := lintegral_generationPayoff_sq_le_spinal_mrca φ μ hboundary
    defaultChild n (State.markedPathPayoff defaultChild 0 mark n F)
    (State.markedPathPayoff_measurable defaultChild 0 mark hmark n hF) hd hu U hend
  simp_rw [← State.markedPathCount_eq_tsum_address defaultChild 0 mark] at h
  simpa only [State.markedPathPayoff] using h


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
