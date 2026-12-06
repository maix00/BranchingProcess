module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths
public import BranchProc.Probability.Process.RandomWalk.Path.Restart.FirstMoment

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open scoped _root_.ENNReal _root_.Classical

/-- The marked lower exponential bound applies with a non-vacuous terminal
window at horizon one: the single increment is nonnegative, so the terminal
position is at least the initial position. -/
example (φ : Potential ℝ) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (x : ℝ) :
    ENNReal.ofReal (Real.exp (x - x)) *
        (iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
          {s : ℕ → ℝ × ℝ |
            Process.Path.InRestartedWindows 1 (fun _ => Set.Ici 0)
              (ProbabilityTheory.RandomWalk.history 1 x (fun j => (s j).1)) ∧
            ∀ j : Fin 1, (s j).2 ≤ 0} ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) 1
        (fun p => if Process.Path.InRestartedWindows 1 (fun _ => Set.Ici 0) p.1 ∧
            ∀ j : Fin 1, p.2 j ≤ 0 then 1 else 0) t
        ∂State.treeKernel (offspringKernel φ μ) (some x) := by
  refine lintegral_relativeMarkedPathCount_ge φ μ hb x 0 1 1 (fun _ => Set.Ici 0)
    (fun _ => measurableSet_Ici) x 0 ?_
  intro s hs
  have h1 := hs ⟨1, by norm_num⟩
  have hdisp : AdditivePath.displacement 1 (fun j => (s j).1) = (s 0).1 := by
    rw [AdditivePath.displacement_succ, AdditivePath.displacement_zero, zero_add]
  simp only [Process.Path.restartAnchor_eq_zero le_rfl, Set.mem_Ici,
    ProbabilityTheory.RandomWalk.history_apply,
    AdditivePath.displacement_zero, add_zero] at h1
  rw [hdisp] at h1
  rw [ProbabilityTheory.RandomWalk.history_apply, hdisp]
  linarith

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_relativeMarkedPathCount_ge
#print axioms BranchProc.ProbabilityTheory.RandomWalk.restartedWindowFirstMoment_ge
#print axioms BranchProc.ProbabilityTheory.RandomWalk.restartedWindowFirstMoment_le
