import Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Conditional
import Probability.Process.Tree.Line.Pasting
import Mathlib.MeasureTheory.MeasurableSpace.Instances
open Preorder Finset MeasureTheory ProbabilityTheory Combinatorics.UlamHarris Combinatorics.Branching
namespace OptionalSpinalCompensationExamples
open Classical
abbrev Path := Π n : ℕ, (Unit × (Fin n → Bool)) → Option Unit
local notation "initialInformation" => MeasurableSpace.comap
  (BranchingProcess.State.rootStates (Root := Unit) (α := Bool) (S := Unit)) inferInstance
local notation "reproductionInformation" =>
  fun u : RootIndexed.TreeNode Unit Bool =>
    MeasurableSpace.comap (BranchingProcess.State.offspringStates (S := Unit) u) inferInstance

def decision : Set Path := {x | BranchingProcess.State.stateAt ((), [true, true]) x = some ()}
noncomputable def cut (x : Path) : Set (RootIndexed.TreeNode Unit Bool) :=
  if x ∈ decision then {((), [false])} else ∅

lemma cut_optional : Tree.IsOptionalLine
    (Tree.linePast initialInformation reproductionInformation) cut := by
  change Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
    (fun x => if x ∈ decision then {((), [false])} else ∅)
  apply Tree.isOptionalLine_ite_of_precedes
    (Tree.linePast initialInformation reproductionInformation)
    (fun _ _ h => Tree.linePast_mono initialInformation reproductionInformation h)
    IsAntichain.singleton IsAntichain.empty (fun _ hv => False.elim hv)
  · exact (measurableSet_singleton _).preimage (BranchingProcess.State.stateAt_measurable _)
  · have hinfo := Tree.coordinate_le_linePast initialInformation reproductionInformation
      (ℓ := {((), [false])}) (v := ((), [true])) (by
        simp [RootIndexed.Line.descendantClosure, RootIndexed.IsAncestor])
    have hm : Measurable[Tree.linePast initialInformation reproductionInformation {((), [false])}]
        (BranchingProcess.State.offspringStates (S := Unit) ((), [true])) :=
      Measurable.of_comap_le hinfo
    exact (measurableSet_singleton _).preimage ((measurable_pi_apply true).comp hm)

lemma cut_not_simple : ¬cut_optional.IsSimple (Filtration.piLE (X := fun n =>
    (Unit × (Fin n → Bool)) → Option Unit)) := by
  intro hs
  have he : {x : Path | ((), [false]) ∈ cut x} = decision := by
    ext x
    by_cases hx : x ∈ decision <;> simp [cut, hx]
  have hd := hs ((), [false])
  rw [he] at hd
  change MeasurableSet[Filtration.piLE (X := fun n =>
    (Unit × (Fin n → Bool)) → Option Unit) 1] decision at hd
  rw [Filtration.piLE_eq_comap_frestrictLe] at hd
  obtain ⟨D, hD, hpre⟩ := hd
  let x0 : Path := fun _ _ => none
  let x1 : Path := fun n _ => if n = 2 then some () else none
  have heq : frestrictLe 1 x0 = frestrictLe 1 x1 := by
    funext k p
    have hk := Finset.mem_Iic.mp k.2
    simp [frestrictLe, x0, x1, show k.1 ≠ 2 by omega]
  have h0 : x0 ∉ decision := by simp [decision, BranchingProcess.State.stateAt, x0]
  have h1 : x1 ∈ decision := by simp [decision, BranchingProcess.State.stateAt, x1]
  have hd0 : frestrictLe 1 x0 ∉ D := by simpa only [← hpre, Set.mem_preimage] using h0
  have hd1 : frestrictLe 1 x1 ∈ D := by simpa only [← hpre, Set.mem_preimage] using h1
  exact hd0 (heq ▸ hd1)
-- This cut reads a later generation on the other branch, and was proved
-- non-simple above. No IsSimple premise is supplied to the mass decomposition.
example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (bias : BranchingProcess.Spine.LocalBias Unit Bool) (hbias : bias.IsAdmissible Q)
    (s : bias.domain) :
    let P := BranchingProcess.State.pathKernel Q (some s.1)
    P⁻[(fun x => ∑' u : List Bool, {x | ((), u) ∈ cut x}.indicator
      (fun x => BranchingProcess.Spine.LocalBias.addressWeight bias u.length u.get
        (fun k p => x k.1 ((), p.2)) *
        BranchingProcess.Spine.LocalBias.totalWeight bias (u.length + 3)
          (BranchingProcess.State.treeHistory (u.length + 3)
            (BranchingProcess.State.descendantTree ((), u) x))) x) |
      cut_optional.measurableSpace] =ᵐ[P]
      fun x => ∑' u : List Bool, if ((), u) ∈ cut x then
        BranchingProcess.Spine.LocalBias.addressWeight bias u.length u.get
          (fun k p => x k.1 ((), p.2)) else 0 :=
  BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_lineContinuation Q bias hbias s
    cut_optional (fun u _ => u.length + 3) (fun _ => measurable_const)

end OptionalSpinalCompensationExamples

#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_addressWeight_ancestralPast
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_addressWeight_supported
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_continuationWeight
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_tsum_continuationWeight
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurable_boundaryWeight
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_addressContinuation
#print axioms ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_lineContinuation
#print axioms OptionalSpinalCompensationExamples.cut_optional
#print axioms OptionalSpinalCompensationExamples.cut_not_simple
