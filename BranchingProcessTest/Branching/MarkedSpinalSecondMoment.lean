module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked

open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.Combinatorics.Branching
open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.Classical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-- Two generations with a Boolean offspring alphabet and arbitrary measurable
family marks. Both possible MRCA generations occur in the finite sum; the
payoff may impose distinct conditions on both marks and the terminal state. -/
example {M : Type*} [MeasurableSpace M]
    {E : Type*} [MeasurableSpace E]
    (mark : Step Bool ℝ × Bool → M)
    (hmark : ∀ i, Measurable (fun ξ : Step Bool ℝ => mark (ξ, i)))
    (φ : Potential E) (μ : Measure (Step Bool E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    {F : (Fin (2+1) → ℝ) × (Fin 2 → M) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1) (U : ℝ)
    (hterminal : ∀ p, F p ≠ 0 → p.1 ⟨2,by omega⟩ ≤ U) :
    letI : DecidableEq Bool := Classical.decEq Bool
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := Bool) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    let g (u : List Bool) (t : List Bool → Option ℝ) :=
      if u.length = 2 ∧ survive t u then
        F (State.ancestralHistory 0 2 u t, fun j : Fin 2 =>
          mark ((fun i => t (u.take j ++ [i])), u.getD j false)) else 0
    (∫⁻ t, (State.markedPathCount 0 mark 2 F t) ^ 2
      ∂State.treeKernel Q (some s.1)) ≤
      ENNReal.ofReal (Real.exp U) * ((∫⁻ t, g (List.ofFn (spinePrefix false t 2))
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) +
        ∑ k ∈ Finset.range 2, ∫⁻ t,
          g (List.ofFn (spinePrefix false t 2))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : Bool, if i ≠ spineRay false t k then
            ∑' v : List Bool, g ((List.ofFn (spinePrefix false t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) := by
  exact lintegral_markedPathCount_sq_le_spinal_mrca false mark hmark φ μ hboundary 2 hF hunit U hterminal

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedPathCount_sq_le_spinal_mrca

/-- A genuinely two-step family-mark restriction retains exactly one of four
Boolean descendants; dropping either mark restriction doubles the count. -/
example : State.markedPathCount (0 : ℝ) (fun p : Step Bool ℝ × Bool => p.2) 2
    (fun p => if p.2 0 = false ∧ p.2 1 = true then 1 else 0)
    (fun _ => some 0) = 1 := by
  classical
  simp only [State.markedPathCount, survive, Option.some.injEq, tsum_fintype]
  norm_num
  decide
