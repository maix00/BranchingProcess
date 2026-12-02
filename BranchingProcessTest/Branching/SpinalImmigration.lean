import Probability.BranchingProcess.Spine.LocalBias.Density.Immigration

open MeasureTheory ProbabilityTheory Combinatorics.UlamHarris
open scoped ENNReal

namespace SpinalImmigrationExamples

-- A birth-state line can contain different generations and omit an infinite
-- path entirely: first occurrence of `false` in the child address.
def path : Π n : ℕ, (Unit × (Fin n → Bool)) → Option Bool :=
  fun _ p => some ((List.ofFn p.2).contains false)

example : ((), [false]) ∈ BranchingProcess.State.firstEntranceLine {true} path := by
  rw [BranchingProcess.State.firstEntranceLine, RootIndexed.Line.mem_firstEntrance_iff]
  constructor
  · exact ⟨true, rfl, rfl⟩
  · intro k hk
    have hk : k = 0 := by simpa using hk
    subst k
    simp [BranchingProcess.State.stateAt, path]

example : ((), [true,false]) ∈ BranchingProcess.State.firstEntranceLine {true} path := by
  rw [BranchingProcess.State.firstEntranceLine, RootIndexed.Line.mem_firstEntrance_iff]
  constructor
  · exact ⟨true, rfl, rfl⟩
  · intro k hk
    have hk : k < 2 := hk
    interval_cases k <;> simp [BranchingProcess.State.stateAt, path]

example (n : ℕ) : ((), List.replicate n true) ∉
    BranchingProcess.State.firstEntranceLine {true} path := by
  intro hu
  obtain ⟨s, hs, hx⟩ := BranchingProcess.State.mem_firstEntranceLine_state hu
  have hs : s = true := hs
  subst s
  simp [BranchingProcess.State.stateAt, path] at hx

end SpinalImmigrationExamples

#print axioms ProbabilityTheory.BranchingProcess.State.mem_firstEntranceLine_state
#print axioms ProbabilityTheory.BranchingProcess.State.isOptionalLine_firstEntranceLine
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurableSet_domain_comap
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_density_comap
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.stepWeight_comap
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_comap
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.totalWeight_comap
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_totalWeight_le_one
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.isOptionalLine_normalEntranceLine
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_normalSubtree
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_immigrationSubtree
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_immigrationContinuation_le
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_immigrationAddressContinuation_le
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_totalWeight_le_immigrationMass
