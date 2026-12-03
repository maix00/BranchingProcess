module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Concatenation

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Increasing
public import BranchProc.Probability.BranchingProcess.Spine.StoppingLine.Dissection
public import BranchProc.Probability.BranchingProcess.State.Observation.Truncation
public import BranchProc.Probability.BranchingProcess.Spine.StoppingLine.Limit
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.FiniteGeneration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Optional
public import BranchProc.Probability.Process.Tree.Line.Pasting
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

open BranchProc

@[expose] public section
open _root_.Preorder _root_.Finset _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal
namespace OptionalSpinalCompensationExamples
open _root_.Classical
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

-- The same non-simple optional cut now receives the finite-generation TOTAL
-- density identity, including generation nodes whose paths have not hit it.
noncomputable def treeCut (t : List Bool → Option Unit) : Set (Unit × List Bool) :=
  @ite _ (t [true, true] = some ()) (Classical.propDecidable _) {((), [false])} ∅

example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (hB : B.IsAdmissible Q)
    (s : B.domain) (n : ℕ) :
    (BranchingProcess.State.pathKernel Q (some s.1))⁻[
      (fun x => BranchingProcess.Spine.LocalBias.totalWeight B n (frestrictLe n x)) |
      cut_optional.measurableSpace] =ᵐ[BranchingProcess.State.pathKernel Q (some s.1)]
      fun x => BranchingProcess.Spine.LocalBias.StoppingLine.mass B
        (fun t => RootIndexed.Line.truncate (treeCut t) n)
        (fun u => BranchingProcess.State.stateAt ((), u) x) := by
  exact BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_totalWeight Q B hB s
    (L := treeCut) cut_optional n

-- Entrance of the actual distinguished ray, without any IsSimple assumption.
example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (hB : B.IsAdmissible Q)
    (s : B.domain) :
    (∫⁻ t, BranchingProcess.Spine.LocalBias.StoppingLine.mass B treeCut t
      ∂BranchingProcess.State.treeKernel Q (some s.1)) =
      (BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)))
        (BranchingProcess.Spine.LocalBias.StoppingLine.spineHit treeCut) := by
  exact BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalMass_eq Q B hB s
    (L := treeCut) cut_optional

-- A payoff in the entire stopped information is accepted directly; the test
-- does not manufacture a generation-measurable replacement or a new tree law.
example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (hB : B.IsAdmissible Q)
    (s : B.domain) (F : List Bool → Path → ℝ≥0∞)
    (hF : ∀ u, Measurable[cut_optional.measurableSpace] (F u)) :
    letI := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, ∑' u : List Bool, if ((), u) ∈ cut x then
      BranchingProcess.Spine.LocalBias.addressWeight B u.length u.get
        (frestrictLe u.length x) * F u x else 0
      ∂BranchingProcess.State.pathKernel Q (some s.1)) =
    ∫⁻ x, ∑' u : List Bool,
      if ((), u) ∈ cut (fun k p => (x k p).map (Sum.elim id Subtype.val)) ∧
        (BranchingProcess.State.stateAt ((), u) x).any Sum.isRight = true then
        F u (fun k p => (x k p).map (Sum.elim id Subtype.val)) else 0
      ∂BranchingProcess.State.pathKernel
        (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) (some (Sum.inr s)) :=
  BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalLinePayoff_eq
    Q B hB s cut_optional F hF

-- This is the same cut whose membership at depth one reads a depth-two
-- state on the other branch. The new limit does not require IsSimple.
example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (hB : B.IsAdmissible Q)
    (s : B.domain)
    (hmean : (∫⁻ x, BranchingProcess.Spine.LocalBias.StoppingLine.mass B treeCut
      (fun u => BranchingProcess.State.stateAt ((), u) x)
      ∂BranchingProcess.State.pathKernel Q (some s.1)) = 1) :
    Filter.Tendsto (fun n => eLpNorm (fun x =>
      (BranchingProcess.Spine.LocalBias.StoppingLine.mass B
        (fun t => RootIndexed.Line.truncate (treeCut t) n)
        (fun u => BranchingProcess.State.stateAt ((), u) x)).toReal -
      (BranchingProcess.Spine.LocalBias.StoppingLine.mass B treeCut
        (fun u => BranchingProcess.State.stateAt ((), u) x)).toReal)
      1 (BranchingProcess.State.pathKernel Q (some s.1))) Filter.atTop (nhds 0) :=
  BranchingProcess.Spine.LocalBias.StoppingLine.tendsto_eLpNorm_one_truncateMass
    Q B hB s cut_optional hmean

-- Expected-mass preservation cannot be omitted: every root precedes the
-- empty line, but its mass is one and the empty line's mass is zero.
lemma empty_line_sampling_fails
    (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (m : MeasurableSpace Path) :
    ¬ ((BranchingProcess.State.pathKernel Q (some ()))[
      (fun x => (BranchingProcess.Spine.LocalBias.StoppingLine.mass B (fun _ => ∅)
        (fun u => BranchingProcess.State.stateAt ((), u) x)).toReal) | m]
      =ᵐ[BranchingProcess.State.pathKernel Q (some ())] fun x =>
        (BranchingProcess.Spine.LocalBias.StoppingLine.mass B (fun _ => {((), [])})
          (fun u => BranchingProcess.State.stateAt ((), u) x)).toReal) := by
  have hz (x : Path) : BranchingProcess.Spine.LocalBias.StoppingLine.mass B (fun _ => ∅)
      (fun u => BranchingProcess.State.stateAt ((), u) x) = 0 := by
    simp [BranchingProcess.Spine.LocalBias.StoppingLine.mass]
  have hr (x : Path) : BranchingProcess.Spine.LocalBias.StoppingLine.mass B
      (fun _ => {((), [])}) (fun u => BranchingProcess.State.stateAt ((), u) x) = 1 := by
    unfold BranchingProcess.Spine.LocalBias.StoppingLine.mass
    rw [tsum_eq_single ([] : List Bool)]
    · simp [BranchingProcess.Spine.LocalBias.addressWeight]
    · intro u hu
      simp [hu]
  intro he
  simp only [hz, hr, ENNReal.toReal_zero, ENNReal.toReal_one, condExp_zero] at he
  obtain ⟨x, hx⟩ := he.exists
  norm_num at hx


-- Truncation is optional for a simple cut, with ordinary whole-generation
-- information. Ancestral-only membership is not assumed.
example {L : Path → Set (RootIndexed.TreeNode Unit Bool)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation) L)
    (hs : hL.IsSimple (Filtration.piLE (X := fun n => (Unit × (Fin n → Bool)) → Option Unit)))
    (n : ℕ) : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => RootIndexed.Line.truncate (L x) n) ∧
      ∀ u, MeasurableSet[Filtration.piLE (X := fun n =>
        (Unit × (Fin n → Bool)) → Option Unit) u.2.length]
          {x | u ∈ RootIndexed.Line.truncate (L x) n} :=
  ⟨BranchingProcess.State.isOptionalLine_truncate_of_isSimple hL hs n,
    Tree.measurableSet_truncate_mem _ hs n⟩

-- An original-law a.s. order is accepted directly; no pointwise order or
-- biased-law null-set transfer is supplied by the caller.
example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List Bool → Option Unit) → Set (Unit × List Bool)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (fun u => BranchingProcess.State.stateAt ((), u) x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (fun u => BranchingProcess.State.stateAt ((), u) x)))
    (hle : ∀ᵐ x ∂BranchingProcess.State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (fun u => BranchingProcess.State.stateAt ((), u) x))
        (M (fun u => BranchingProcess.State.stateAt ((), u) x)))
    (hmean : (∫⁻ x, BranchingProcess.Spine.LocalBias.StoppingLine.mass B M
      (fun u => BranchingProcess.State.stateAt ((), u) x)
      ∂BranchingProcess.State.pathKernel Q (some s.1)) = 1) :
    (BranchingProcess.State.pathKernel Q (some s.1))[
      (fun x => (BranchingProcess.Spine.LocalBias.StoppingLine.mass B M
        (fun u => BranchingProcess.State.stateAt ((), u) x)).toReal) | hL.measurableSpace]
      =ᵐ[BranchingProcess.State.pathKernel Q (some s.1)] fun x =>
        (BranchingProcess.Spine.LocalBias.StoppingLine.mass B L
          (fun u => BranchingProcess.State.stateAt ((), u) x)).toReal :=
  BranchingProcess.Spine.LocalBias.StoppingLine.condExp_optionalMass Q B hB s hL hM hle hmean

-- Weighted dissection and entrance work for the earlier non-simple cut too.
example (Q : Kernel Unit (Step Bool Unit)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias Unit Bool) (hB : B.IsAdmissible Q) (s : B.domain) :
    BranchingProcess.Spine.LocalBias.StoppingLine.IsL1Dissecting B treeCut
      (BranchingProcess.State.treeKernel Q (some s.1)) ↔
      (BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)))
        (BranchingProcess.Spine.LocalBias.StoppingLine.spineHit treeCut) = 1 :=
  BranchingProcess.Spine.LocalBias.StoppingLine.isL1Dissecting_iff_spineHit Q B hB s cut_optional


end OptionalSpinalCompensationExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_addressWeight_ancestralPast
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_addressWeight_supported
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_continuationWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_tsum_continuationWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurable_boundaryWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_addressContinuation
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_lineContinuation
#print axioms OptionalSpinalCompensationExamples.cut_optional
#print axioms OptionalSpinalCompensationExamples.cut_not_simple

#print axioms BranchProc.ProbabilityTheory.Tree.IsOptionalLine.measurable_censored_subset
#print axioms BranchProc.ProbabilityTheory.Tree.IsOptionalLine.measurable_censored_no_strict_ancestor
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_normal
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_normal_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.traj_normalDescendantTrees
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_tree_append
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_fixedAddress_outside
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.pathKernel_complement_fixedAddress
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tsum_spineHit_indicator
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalLinePayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalMass_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalMass_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalMass_eq_one_iff
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurable_unexitedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_totalWeight

#print axioms BranchProc.MeasureTheory.tendsto_eLpNorm_one_of_lower_approximation
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.sum_generation_toReal_le_mass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tendsto_sum_generation_toReal
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_truncateMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condExp_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurable_optionalMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tendsto_eLpNorm_one_truncateMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_optionalMass_mono
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condExp_optionalMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.martingale_optionalMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_mass_le_limitProcess
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tendsto_eLpNorm_one_truncatedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_limitProcess_eq_mass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_truncatedMass_of_mean_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.truncatedMass_eq_condExp
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.tendsto_eLpNorm_one_truncatedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.ae_tendsto_truncatedMass_of_mean_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.truncatedMass_eq_condExp
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.tendsto_eLpNorm_one_truncateMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.condExp_optionalMass
#print axioms OptionalSpinalCompensationExamples.empty_line_sampling_fails

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condExp_totalWeight_eq_generation_condExp

#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.supremum_eq_of_forall_precedes
#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.truncate_precedes_iff
#print axioms BranchProc.ProbabilityTheory.Tree.measurableSet_truncate_mem
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.isOptionalLine_truncate_of_isSimple
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurable_generationMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.unexitedMass_eq_generationMass_add_avoiding
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.IsL1Dissecting
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_unexitedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_avoidingMass_eq_unexited_succ
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tendsto_lintegral_unexitedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.isL1Dissecting_iff_lintegral_mass_eq_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.isL1Dissecting_iff_spineHit
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.martingale_mass_of_isL1Dissecting
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_mass_of_isL1Dissecting
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.isL1Dissecting_iff_lintegral_mass_eq_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.isL1Dissecting_iff_spineHit
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.martingale_mass_of_isL1Dissecting
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.ae_tendsto_mass_of_isL1Dissecting

#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.Line.truncate_generation
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.mass_generation
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condLExp_optionalMass_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condExp_optionalMass_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.supermartingale_optionalMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_optionalMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.condExp_optionalMass_le
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.ae_tendsto_optionalMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_eq_limits_of_truncateMass_tendsto
