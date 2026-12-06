module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.UniformIntegrability

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal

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


-- The sibling boundary has different birth generations, and does not include
-- the ray itself. In a unary family it is empty, yet its generation cut still
-- retains the ray node rather than losing its mass.
example : ((),[false]) ∈ RootIndexed.Line.rayBoundary (fun _ : Unit => fun _ => true) := by
  exact (RootIndexed.Line.mem_rayBoundary_iff _ _ _).mpr ⟨0,false,by decide,rfl⟩

example : ((),[true,false]) ∈ RootIndexed.Line.rayBoundary (fun _ : Unit => fun _ => true) := by
  exact (RootIndexed.Line.mem_rayBoundary_iff _ _ _).mpr ⟨1,false,by decide,rfl⟩

example {S : Type*} (B : BranchingProcess.Spine.LocalBias S Unit)
    (t : List Unit → Option S) (n : ℕ) :
    BranchingProcess.Spine.LocalBias.StoppingLine.mass B (fun _ => RootIndexed.Line.truncate
      (RootIndexed.Line.rayBoundary (fun _ : Unit => fun _ => ())) n) t =
      BranchingProcess.Spine.LocalBias.addressWeight B n (fun _ => ())
        (BranchingProcess.State.treeHistory n t) := by
  rw [BranchingProcess.Spine.LocalBias.mass_truncate_rayBoundary]
  simp

section MeanOne
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias _root_.Filter
open scoped _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
  (Q : Kernel S (Combinatorics.Branching.Step α S)) [IsMarkovKernel Q]
  (B : BranchingProcess.Spine.LocalBias S α) (hB : B.IsAdmissible Q)
  (s : B.domain) (d : α)
local notation "P̂" => treeKernel Q B hB (some (Sum.inr s))

-- This checks the actual sufficient criterion all the way to the source's
-- mean-one terminal density. No second moment, family first moment under P̂,
-- family independence or global UI is supplied as an input.
example
    (hX : Integrable (spineLogIncrement B d 0) P̂)
    (hindep : Pairwise (fun i j => IndepFun (spineLogIncrement B d i) (spineLogIncrement B d j) P̂))
    (hident : ∀ n, IdentDistrib (spineLogIncrement B d n) (spineLogIncrement B d 0) P̂ P̂)
    (hmean : (∫ t, spineLogIncrement B d 0 t ∂P̂) < 0)
    (hfamily : ∀ n, IdentDistrib (fun t => (spineFamilyWeight B d n t).toReal)
      (fun t => (spineFamilyWeight B d 0 t).toReal) P̂ P̂)
    (hlog : Integrable (fun t => max (Real.log (spineFamilyWeight B d 0 t).toReal) 0) P̂) :
    (∫⁻ t, limsup (fun n => totalWeight B n (BranchingProcess.State.treeHistory n t)) atTop
      ∂BranchingProcess.State.treeKernel Q (some s.1)) = 1 := by
  apply (absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one Q B hB s).mp
  apply (uniformIntegrable_totalWeight_iff Q B hB s).mp
  exact uniformIntegrable_totalWeight_of_negative_spineMean Q B hB s d
    hX hindep hident hmean hfamily hlog
end MeanOne

end SpinalImmigrationExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.mem_firstEntranceLine_state
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.isOptionalLine_firstEntranceLine
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurableSet_domain_comap
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_density_comap
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.stepWeight_comap
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_comap
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.totalWeight_comap
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_totalWeight_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.isOptionalLine_normalEntranceLine
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_normalSubtree
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_immigrationSubtree
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_immigrationSubtree_weight_mul_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_immigrationSubtree_event_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_immigrationContinuation_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_immigrationAddressContinuation_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_totalWeight_le_immigrationMass

#print axioms BranchProc.Combinatorics.UlamHarris.lineagePrefix_eq_ofFn
#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.isLine_rayBoundary
#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.mem_rayBoundary_iff
#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.descendantClosure_rayBoundary
#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.tsum_generation_rayBoundary
#print axioms BranchProc.MeasureTheory.ae_ne_top_of_condLExp_ne_top
#print axioms BranchProc.MeasureTheory.ae_liminf_ne_top_of_condLExp_le
#print axioms BranchProc.MeasureTheory.condLExp_map_comp
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_biasedTree_addressWeight_supported
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_tree_snoc
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_tree_prefix_ne_zero
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.sum_spineLogIncrement
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_spineWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_spineFamilyWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.mass_truncate_rayBoundary
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.mass_truncate_normal_eq_rayBoundary
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_immigrationMass_eq_spineSiblingSum
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_immigrationMass_le_spineFamilySum
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_spineWeights_finite
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_spineWeight_ne_zero
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_spineFamilyWeight_ne_top
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.uniformIntegrable_totalWeight_of_spineSeries
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.uniformIntegrable_totalWeight_of_negative_spineSlope
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.uniformIntegrable_totalWeight_of_negative_spineMean

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_spineLogIncrement_eq_log_stepWeight
