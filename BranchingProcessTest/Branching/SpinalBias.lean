module
import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration

public import BranchProc.Probability.Kernel.DoobTransform.Composition
public import BranchProc.Probability.BranchingProcess.Spine.Family.Conditional
public import BranchProc.Probability.BranchingProcess.Spine.StateChain
public import BranchProc.Probability.BranchingProcess.Spine.Tree.PathLaw
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Ray
public import BranchProc.Probability.BranchingProcess.Spine.Tree.FirstGeneration
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Normal

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

namespace SpinalBiasExamples

-- Empty, absent and multiply distinguished populations retain the exceptional default.
example : BranchingProcess.Spine.distinguishedState (S := Unit) true
    (fun i : Empty => nomatch i) = true := by
  simp [BranchingProcess.Spine.distinguishedState]

example : BranchingProcess.Spine.distinguishedState (S := Unit) true
    (fun _ : Unit => (none : Option (Unit ⊕ Bool))) = true := by
  simp [BranchingProcess.Spine.distinguishedState]

example : BranchingProcess.Spine.distinguishedState (S := Unit) true
    (fun _ : Bool => some (Sum.inr false)) = true := by
  simp [BranchingProcess.Spine.distinguishedState, ExistsUnique, Bool.forall_bool]

-- A zero-weight side branch is allowed: positivity applies only to the spine.
def weight (s : Bool) : ℝ≥0∞ := if s then 0 else 1

def family : Step Bool Bool := fun i => some i

noncomputable def offspring : Kernel Bool (Step Bool Bool) :=
  Kernel.const _ (Measure.dirac family)

instance : IsMarkovKernel offspring := by unfold offspring; infer_instance

lemma harmonic_false : (∫⁻ ξ, ∑' i, (ξ i).elim 0 weight ∂offspring false) = weight false := by
  have hm : Measurable (fun ξ : Step Bool Bool => ∑' i, (ξ i).elim 0 weight) :=
    Measurable.tsum (fun i => (measurable_option_elim 0 (by fun_prop : Measurable weight)).comp
      (measurable_pi_apply i))
  rw [offspring, Kernel.const_apply, lintegral_dirac' family hm]
  simp [tsum_fintype, family, weight]

lemma harmonic_eligible (s : Bool) (hs : weight s ≠ 0) (_ : weight s ≠ ∞) :
    (∫⁻ ξ, ∑' i, (ξ i).elim 0 weight ∂offspring s) = weight s := by
  cases s
  · exact harmonic_false
  · exact False.elim (hs (by simp [weight]))

-- The distinguished family law is a probability measure even though h(true)=0.
example : IsProbabilityMeasure
    (BranchingProcess.Spine.biasedFamilyChild offspring weight false) :=
  BranchingProcess.Spine.biasedFamilyChild_isProbabilityMeasure offspring (by fun_prop)
    false (by simp [weight]) (by simp [weight]) harmonic_false

-- This family has two unit-weight children and unit parent weight: its
-- biased joint measure has mass two, so no harmonic normalization is available.
-- The conditional-child formula still holds under only a.s. finite total weight.
example {g : Step Bool Bool × Bool → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p ∂BranchingProcess.Spine.biasedFamilyChild offspring (fun _ => 1) false) =
      ∫⁻ ξ, ∑' i, ((ξ i).elim 0 (fun _ => 1) /
        ∑' j, (ξ j).elim 0 (fun _ => 1)) * g (ξ, i)
        ∂BranchingProcess.Spine.biasedFamily offspring (fun _ => 1) false := by
  apply BranchingProcess.Spine.lintegral_biasedFamilyChild_eq_conditional
    offspring measurable_const false _ hg
  apply Filter.Eventually.of_forall
  intro ξ
  cases h0 : ξ false <;> cases h1 : ξ true <;> simp [tsum_fintype, h0, h1]

-- Chosen child exists and has finite positive weight, not merely a formal slot.
example : ∀ᵐ p ∂BranchingProcess.Spine.biasedFamilyChild offspring weight false,
    ∃ t, p.1 p.2 = some t ∧ weight t ≠ 0 ∧ weight t ≠ ∞ :=
  BranchingProcess.Spine.ae_biasedFamilyChild_eligible offspring (by fun_prop)
    false ((ae_lt_top (Measurable.tsum (fun i =>
      (measurable_option_elim 0 (by fun_prop : Measurable weight)).comp
        (measurable_pi_apply i))) (harmonic_false.trans_ne (by simp [weight]))).mono
          (fun _ ht => ht.ne))

-- The same zero-weight example realizes a complete Markov state chain via the generic API.
example : IsMarkovKernel (BranchingProcess.Spine.eligibleStateKernel offspring
    (h := weight) (by fun_prop)) :=
  BranchingProcess.Spine.eligibleStateKernel_isMarkovKernel offspring (by fun_prop)
    harmonic_eligible

-- Forgetting the subtype recovers the actual selected-child marginal.
example : (BranchingProcess.Spine.eligibleStateKernel offspring (h := weight) (by fun_prop)
    ⟨false, by simp [weight]⟩).map Subtype.val =
      BranchingProcess.Spine.spineChildKernel offspring weight false :=
  BranchingProcess.Spine.eligibleStateKernel_map offspring (by fun_prop) harmonic_eligible _

-- The harmonic one-brood observation retains only s-finite original kernels;
-- the probability hypothesis belongs to constructing the full normal tree.
example {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    (BranchingProcess.Spine.reproductionKernel Q h (Sum.inr s)).map
      (BranchingProcess.Spine.distinguishedState d) =
      BranchingProcess.Spine.eligibleStateKernel Q hh s :=
  BranchingProcess.Spine.reproductionKernel_distinguished_state Q hh harmonic d s

-- The states read from this actual tree have the complete Doob-chain law,
-- including ordinary zero-weight branches which may later return to positive weight.
example :
    letI := BranchingProcess.Spine.eligibleStateKernel_isMarkovKernel offspring
      (h := weight) (by fun_prop) harmonic_eligible
    (BranchingProcess.Spine.treeKernel offspring (h := weight) (by fun_prop)
      harmonic_eligible (some (Sum.inr ⟨false, by simp [weight]⟩))).map
        (BranchingProcess.Spine.statePath ⟨false, by simp [weight]⟩) =
      Kernel.traj (X := fun _ => {s // weight s ≠ 0 ∧ weight s ≠ ∞})
        (Kernel.historyKernel (BranchingProcess.Spine.eligibleStateKernel offspring
          (h := weight) (by fun_prop))) 0 (fun _ => ⟨false, by simp [weight]⟩) :=
  BranchingProcess.Spine.treeKernel_statePath offspring (by fun_prop) harmonic_eligible
    ⟨false, by simp [weight]⟩ ⟨false, by simp [weight]⟩

-- Normal children outside the positive-weight domain are retained, not killed.
example : Step.distinguishChild (fun s => weight s ≠ 0 ∧ weight s ≠ ∞)
    family false true = some (Sum.inl true) := by
  rw [Step.distinguishChild_other _ _ false true (by decide)]
  rfl

-- The complete typed tree uses the existing state process and has a probability law.
example : IsMarkovKernel
    (BranchingProcess.Spine.treeKernel offspring (h := weight) (by fun_prop)
      harmonic_eligible) := inferInstance

-- Constant weight reduces the Doob transform to the original kernel.
example (K : Kernel Bool Bool) [IsSFiniteKernel K] :
    BranchProc.ProbabilityTheory.Kernel.doobTransform (K := K) (fun _ => 1) = K := by
  simp [Kernel.doobTransform]

-- Ordinary branches can later return to positive-weight states. They still
-- remain ordinary: there is exactly one distinguished node at every depth.
example : ∀ᵐ t ∂BranchingProcess.Spine.treeKernel offspring (h := weight)
      (by fun_prop) harmonic_eligible (some (Sum.inr ⟨false, by simp [weight]⟩)),
    ∃! f, Combinatorics.UlamHarris.IsRay (BranchingProcess.Spine.distinguishedNodes t) f ∧
      BranchingProcess.Spine.distinguishedNodes t =
        Set.range (Combinatorics.UlamHarris.lineagePrefix f) :=
  BranchingProcess.Spine.ae_treeKernel_unique_spine offspring (by fun_prop)
    harmonic_eligible ⟨false, by simp [weight]⟩

-- The density is a marginal of this same infinite tree, including zero-weight siblings.
example : (BranchingProcess.Spine.treeKernel offspring (h := weight)
      (by fun_prop) harmonic_eligible (some (Sum.inr ⟨false, by simp [weight]⟩))).map
      (fun t => Step.map (Sum.elim id Subtype.val) (fun j => t [j])) =
      (offspring false).withDensity
        (fun ξ => (∑' i, (ξ i).elim 0 weight) / weight false) :=
  BranchingProcess.Spine.treeKernel_firstFamily offspring (by fun_prop)
    harmonic_eligible ⟨false, by simp [weight]⟩

-- With an absent root, every node has absent children. No measurable equality
-- or countability hypothesis is imposed on the state space.
example {S : Type*} [MeasurableSpace S] (K : Kernel S (Step Bool S)) [IsMarkovKernel K]
    (hsupport : ∀ s, ∀ᵐ ξ ∂K s, ∀ i, ξ i = none) :
    ∀ᵐ t ∂BranchingProcess.State.treeKernel K none, ∀ u,
      ∀ i, t (u ++ [i]) = none := by
  apply BranchingProcess.State.ae_treeKernel_reproduction K none
    (fun _ ξ => ∀ i, ξ i = none)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_option_none.preimage
      ((measurable_pi_apply i).comp measurable_snd)
  · intro o
    cases o with
    | none =>
      rw [Kernel.optionElim_none]
      exact (ae_dirac_iff (by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i =>
          measurableSet_option_none.preimage (measurable_pi_apply i))).mpr (fun _ => rfl)
    | some a => exact hsupport a

-- A zero-weight ordinary root still has exactly the original complete subtree law.
example : (BranchingProcess.Spine.treeKernel offspring (h := weight)
      (by fun_prop) harmonic_eligible (some (Sum.inl true))).map
      (fun t u => (t u).map (Sum.elim id Subtype.val)) =
      BranchingProcess.State.treeKernel offspring (some true) :=
  BranchingProcess.Spine.treeKernel_normal_map offspring (by fun_prop)
    harmonic_eligible (some true)

-- A noninjective state factor can erase state information while retaining both
-- child slots. The initial states of the two roots below are perfectly correlated.
noncomputable def collapsedOffspring : Kernel Unit (Step Bool Unit) :=
  Kernel.const _ (Measure.dirac (fun _ => some ()))

instance : IsMarkovKernel collapsedOffspring := by
  unfold collapsedOffspring
  infer_instance

example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (BranchingProcess.State.generationPathLaw offspring
      (μ.map (fun b (_r : Bool) => some b))).map
        (fun x n p => (x n p).map (fun _ => ())) =
      BranchingProcess.State.generationPathLaw collapsedOffspring
        ((μ.map (fun b (_r : Bool) => some b)).map
          (fun x r => (x r).map (fun _ => ()))) := by
  apply BranchingProcess.State.generationPathLaw_map offspring collapsedOffspring
    (fun _ => ()) measurable_const
  intro a
  rw [offspring, collapsedOffspring, Kernel.const_apply, Kernel.const_apply,
    Measure.map_dirac' (Step.map_measurable measurable_const)]
  congr 1

-- Keep the spine index in the integrand: summing the family density alone
-- would not establish this fixed-index identity.
example (i : Bool) :
    (∫⁻ t, if (t [i]).any Sum.isRight = true then
      (1 : ℝ≥0∞) else 0
      ∂BranchingProcess.Spine.treeKernel offspring (h := weight) (by fun_prop)
        harmonic_eligible (some (Sum.inr ⟨false, by simp [weight]⟩))) =
      ∫⁻ ξ, (ξ i).elim 0 weight / weight false ∂offspring false := by
  simpa only [mul_one] using
    BranchingProcess.Spine.lintegral_treeKernel_firstSpineChild offspring (by fun_prop)
      harmonic_eligible ⟨false, by simp [weight]⟩ i (g := fun _ => 1) measurable_const

end SpinalBiasExamples

#print axioms BranchProc.ProbabilityTheory.Kernel.lintegral_doobTransform
#print axioms BranchProc.ProbabilityTheory.Kernel.doobTransform_isProbabilityMeasure
#print axioms BranchProc.ProbabilityTheory.Kernel.ae_doobTransform_weight_ne_top
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.lintegral_meanChildKernel
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.biasedFamilyChild_isProbabilityMeasure
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.spineChildKernel_eq_doobTransform
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.lintegral_biasedFamilyChild_eq_conditional
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.ae_biasedFamily_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.ae_biasedFamilyChild_eligible
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.reproductionKernel_distinguished_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_root

#print axioms BranchProc.Combinatorics.UlamHarris.existsUnique_isRay_of_unique_child
#print axioms BranchProc.Combinatorics.UlamHarris.IsRay.eq_range_of_unique_child
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.generationKernel_childFamily
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.treeKernel_children
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.ae_treeKernel_reproduction
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.ae_treeKernel_unique_spine
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_firstFamily

#print axioms BranchProc.ProbabilityTheory.Kernel.map_eq_trajMeasure
#print axioms BranchProc.ProbabilityTheory.Kernel.map_trajMeasure
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.generationKernel_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.generationPathLaw_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.treeKernel_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_normal
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_normal_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.traj_normalDescendantTrees
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.lintegral_treeKernel_firstSpineChild

#print axioms BranchProc.ProbabilityTheory.Kernel.doobTransform_comp
#print axioms BranchProc.ProbabilityTheory.Kernel.doobTransform_pow
#print axioms BranchProc.ProbabilityTheory.Kernel.partialTraj_doobTransform
#print axioms BranchProc.ProbabilityTheory.Kernel.doobTransformOnPositive_map
#print axioms BranchProc.ProbabilityTheory.Kernel.doobTransformOnPositive_isMarkovKernel
#print axioms BranchProc.ProbabilityTheory.isMarkovChain_traj_historyKernel
#print axioms BranchProc.ProbabilityTheory.Kernel.traj_historyKernel_map_eval
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.partialTraj_spineChildKernel

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.distinguishedState_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.measurable_distinguishedState
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.treeKernel_generations
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.reproductionKernel_distinguished_state
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.measurable_statePath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.ae_treeKernel_statePath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_statePath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.statePath_isMarkovChain

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.ae_treeKernel_survive_prefix
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.tsum_normalEntrance_eq_spineSiblings
