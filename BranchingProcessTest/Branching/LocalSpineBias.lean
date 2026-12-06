module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.AddressGrowth
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Limit
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Conditional
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Path
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StateChain.PathLaw
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Normalization
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.ManyToOne
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Martingale
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.PathPayoff

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

namespace LocalSpineBiasExamples

open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine

def familyDependent : LocalBias Unit Bool where
  domain := Set.univ
  density := fun _ ξ i =>
    if (ξ true).isSome then (if i then 1 else 0) else (if i then 0 else 1)

-- Select the second child if it exists; otherwise select the first.
-- This changes the selection when a sibling is added, with both the parent
-- and the first child's state fixed. A parent/child-state ratio cannot do that.
def single : Step Bool Unit := fun i => if i then none else some ()
def double : Step Bool Unit := fun _ => some ()

example : familyDependent.density () single false = 1 ∧
    familyDependent.density () double false = 0 := by
  simp [familyDependent, single, double]

lemma admissible (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) :
    familyDependent.IsAdmissible (Kernel.const Unit μ) := by
  constructor
  · exact MeasurableSet.univ
  · intro i
    have hs : MeasurableSet {p : Unit × Step Bool Unit | (p.2 true).isSome} :=
      measurableSet_option_isSome.preimage ((measurable_pi_apply true).comp measurable_snd)
    cases i <;> exact measurable_const.ite hs measurable_const
  · intro s _
    have he : ∀ ξ : Step Bool Unit, ∑' i, familyDependent.density s ξ i = 1 := by
      intro ξ
      cases ht : ξ true <;> simp [familyDependent, tsum_fintype, ht]
    simp only [Kernel.const_apply, he]
    simp
  · intro s _
    rw [Kernel.const_apply]
    filter_upwards [hfirst] with ξ hξ
    intro i hi
    cases ht : ξ true with
    | none =>
      cases i with
      | false => exact ⟨(), hξ, Set.mem_univ _⟩
      | true => simp [familyDependent, ht] at hi
    | some t =>
      cases i with
      | false => simp [familyDependent, ht] at hi
      | true => exact ⟨t, ht, Set.mem_univ _⟩

example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ())
    (F : List Bool → (List Bool → Option Unit) → ℝ≥0∞)
    (hF : ∀ u, Measurable[BranchingProcess.State.treeFiltration u.length] (F u)) :
    (∫⁻ t, ∑' u : List Bool,
      LocalBias.addressWeight familyDependent u.length u.get
        (BranchingProcess.State.treeHistory u.length t) * F u t
      ∂BranchingProcess.State.treeKernel (Kernel.const Unit μ) (some ())) =
    ∫⁻ t, ∑' u : List Bool, if (t u).any Sum.isRight = true then
      F u (fun v => (t v).map (Sum.elim id Subtype.val)) else 0
      ∂LocalBias.treeKernel (Kernel.const Unit μ) familyDependent (admissible μ hfirst)
        (some (Sum.inr ⟨(), Set.mem_univ _⟩)) :=
  LocalBias.lintegral_adaptedPayoff_eq _ _ (admissible μ hfirst)
    ⟨(), Set.mem_univ _⟩ F hF

-- A constant positive weight for deterministic binary reproduction is an
-- eigenfunction of eigenvalue 2, and is not harmonic. Local normalization
-- nevertheless supplies an admissible probability spine without a new proof.
noncomputable def binary : Kernel Unit (Step Bool Unit) :=
  Kernel.const _ (Measure.dirac double)

instance : IsMarkovKernel binary := by unfold binary; infer_instance

lemma binary_mean (s : Unit) :
    (∫⁻ ξ : Step Bool Unit, ∑' i, (ξ i).elim 0 (fun _ : Unit => (1 : ℝ≥0∞))
      ∂binary s) = 2 := by
  have hm : Measurable (fun ξ : Step Bool Unit =>
      ∑' i, (ξ i).elim 0 (fun _ : Unit => (1 : ℝ≥0∞))) :=
    Measurable.tsum fun i =>
      (measurable_option_elim 0 measurable_const).comp (measurable_pi_apply i)
  rw [binary, Kernel.const_apply]
  rw [lintegral_dirac' double hm]
  simp [tsum_fintype, double]

example : (LocalBias.normalizedWeight binary (fun _ => 1)).IsAdmissible binary := by
  apply LocalBias.normalizedWeight_isAdmissible binary measurable_const
  intro s _ _
  rw [binary_mean]
  norm_num

example : (LocalBias.normalizedWeight binary (fun _ => 1)).density () double false =
    (2 : ℝ≥0∞)⁻¹ := by
  change (1 : ℝ≥0∞) / (∫⁻ ξ, ∑' i, (ξ i).elim 0 (fun _ : Unit => (1 : ℝ≥0∞))
    ∂binary ()) = _
  rw [binary_mean, one_div]

-- A sibling-dependent bias need not arise from any harmonic state function.
-- Its whole-tree marginal still has the full terminal decomposition.
example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) :
    let Q := Kernel.const Unit μ
    let P := BranchingProcess.State.treeKernel Q (some ())
    let ν := (LocalBias.treeKernel Q familyDependent (admissible μ hfirst)
      (some (Sum.inr ⟨(), Set.mem_univ _⟩))).map
        (fun t u => (t u).map (Sum.elim id Subtype.val))
    let W := fun t => Filter.limsup (fun n => LocalBias.totalWeight familyDependent n
      (BranchingProcess.State.treeHistory n t)) Filter.atTop
    P.withDensity W + ν.restrict {t | W t = ∞} = ν :=
  LocalBias.withDensity_limsup_totalWeight_add_restrict _ familyDependent
    (admissible μ hfirst) ⟨(), Set.mem_univ _⟩

-- The state-tree observation result requires no countability of addresses.
example {S ι : Type*} [MeasurableSpace S] :
    (⨆ n, BranchingProcess.State.treeFiltration (S := S) (ι := ι) n) =
      (inferInstance : MeasurableSpace (List ι → Option S)) :=
  BranchingProcess.State.iSup_treeFiltration

-- The conditional location formula permits a genuinely family-dependent bias,
-- conditioning on the entire finite tree rather than only the ancestral path.
example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) (n : ℕ) (z : Fin n → Bool) :
    let Q := Kernel.const Unit μ
    let P := LocalBias.treeKernel Q familyDependent (admissible μ hfirst)
      (some (Sum.inr ⟨(), Set.mem_univ _⟩))
    P⁻[(fun t => if spinePrefix false t n = z then 1 else 0) |
      MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance] =ᵐ[P]
      fun t => LocalBias.addressWeight familyDependent n z (untypedHistory Subtype.val n t) /
        LocalBias.totalWeight familyDependent n (untypedHistory Subtype.val n t) := by
  classical
  have hi := LocalBias.condLExp_treeKernel_spinePrefix _ familyDependent
    (admissible μ hfirst) ⟨(), Set.mem_univ _⟩ false n z
  dsimp only at hi ⊢
  refine (condLExp_congr_ae (mΩ := MeasurableSpace.comap
    (untypedHistory Subtype.val n) inferInstance) ?_).trans hi
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    split_ifs <;> rfl

-- Role erasure can map an unrelated distinguished state space to ordinary
-- states; it is not restricted to the subtype of positive harmonic weights.
example {S T ι : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {erase : T → S} (he : Measurable erase) (n : ℕ) :
    Measurable (untypedHistory (ι := ι) erase n) :=
  measurable_untypedHistory he n

-- Support does not require normalization: this local factor gives two units
-- of joint mass for binary reproduction, so it is not an admissible spine law.
def unnormalized : LocalBias Unit Bool where
  domain := Set.univ
  density := fun _ ξ i => (ξ i).elim 0 (fun _ => 1)

example : ¬unnormalized.IsAdmissible binary := by
  intro h
  have hn := h.normalized () (Set.mem_univ _)
  change (∫⁻ ξ, ∑' i, (ξ i).elim 0 (fun _ : Unit => (1 : ℝ≥0∞)) ∂binary ()) = 1 at hn
  rw [binary_mean] at hn
  norm_num at hn

example : ∀ᵐ p ∂LocalBias.familyChildKernel binary unnormalized (),
    ∃ t, p.1 p.2 = some t ∧ t ∈ unnormalized.domain := by
  apply LocalBias.ae_familyChildKernel_eligible binary unnormalized MeasurableSet.univ
    (fun i => (measurable_option_elim 0 measurable_const).comp
      ((measurable_pi_apply i).comp measurable_snd)) ()
  apply Filter.Eventually.of_forall
  intro ξ i hi
  cases he : ξ i with
  | none => simp [unnormalized, he] at hi
  | some t => exact ⟨t, rfl, Set.mem_univ _⟩

-- Pure selected-state projection is valid even for the unnormalized
-- mass-two example: support, rather than admissibility, is the needed input.
example :
    (LocalBias.stateKernel binary unnormalized MeasurableSet.univ
      ⟨(), Set.mem_univ _⟩).map (some ∘ Subtype.val) =
      (LocalBias.familyChildKernel binary unnormalized ()).map (fun p => p.1 p.2) := by
  apply LocalBias.stateKernel_map binary unnormalized MeasurableSet.univ
    (fun i => (measurable_option_elim 0 measurable_const).comp
      ((measurable_pi_apply i).comp measurable_snd)) ⟨(), Set.mem_univ _⟩
  apply Filter.Eventually.of_forall
  intro ξ i hi
  cases he : ξ i with
  | none => simp [unnormalized, he] at hi
  | some t => exact ⟨t, rfl, Set.mem_univ _⟩

-- The selected-state kernel needs only s-finiteness of the original law.
-- In particular this interface cannot silently acquire a Markov assumption on Q.
example {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) :
    IsMarkovKernel (LocalBias.stateKernel Q B hB.measurableSet_domain) :=
  LocalBias.stateKernel_isMarkovKernel Q B hB

-- A family-dependent, non-harmonic bias has a complete state-path law, not
-- merely finite-dimensional payoff identities under the tagged tree law.
example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) :
    let B := familyDependent
    let Q := Kernel.const Unit μ
    let hB := admissible μ hfirst
    let s : B.domain := ⟨(), Set.mem_univ _⟩
    letI := LocalBias.stateKernel_isMarkovKernel Q B hB
    (LocalBias.treeKernel Q B hB (some (Sum.inr s))).map (statePath s) =
      Kernel.traj (X := fun _ => B.domain)
        (Kernel.historyKernel (LocalBias.stateKernel Q B hB.measurableSet_domain))
        0 (fun _ => s) :=
  LocalBias.treeKernel_statePath _ _ (admissible μ hfirst)
    ⟨(), Set.mem_univ _⟩ ⟨(), Set.mem_univ _⟩

example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) :
    let B := familyDependent
    let Q := Kernel.const Unit μ
    let hB := admissible μ hfirst
    let s : B.domain := ⟨(), Set.mem_univ _⟩
    letI := LocalBias.stateKernel_isMarkovKernel Q B hB
    IsMarkovChain (fun n (x : ℕ → B.domain) => x n) Filtration.piLE
      ((LocalBias.treeKernel Q B hB (some (Sum.inr s))).map (statePath s))
      (LocalBias.stateKernel Q B hB.measurableSet_domain) :=
  LocalBias.statePath_isMarkovChain _ _ (admissible μ hfirst)
    ⟨(), Set.mem_univ _⟩ ⟨(), Set.mem_univ _⟩

-- A mixed-depth, non-covering line: neither a single generation nor an
-- exhaustion of all rays is assumed. The bias depends on the sibling family.
private def mixedLine : Set (Unit × List Bool) :=
  {((), [false]), ((), [true, false])}

private lemma mixedLine_isLine : Combinatorics.UlamHarris.RootIndexed.IsLine mixedLine := by
  simp [mixedLine, Combinatorics.UlamHarris.RootIndexed.IsLine, IsAntichain,
    Set.pairwise_insert, Combinatorics.UlamHarris.RootIndexed.IsAncestor]

example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) :
    (∫⁻ t, LocalBias.StoppingLine.mass familyDependent (fun _ => mixedLine) t
      ∂BranchingProcess.State.treeKernel (Kernel.const Unit μ) (some ())) =
    (LocalBias.treeKernel (Kernel.const Unit μ) familyDependent (admissible μ hfirst)
      (some (Sum.inr ⟨(), Set.mem_univ _⟩)))
      (LocalBias.StoppingLine.spineHit (fun _ => mixedLine)) :=
  LocalBias.StoppingLine.lintegral_mass_eq _ _ (admissible μ hfirst)
    ⟨(), Set.mem_univ _⟩ (Tree.IsRandomLine.const mixedLine_isLine)
    (fun _ => MeasurableSet.const _)

-- The empty line loses all entrance mass, while frozen mass stays normalized.
example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ()) (n : ℕ) :
    (∫ t, LocalBias.StoppingLine.truncatedMass familyDependent (fun _ => ∅) n t
      ∂BranchingProcess.State.treeKernel (Kernel.const Unit μ) (some ())) = 1 :=
  LocalBias.StoppingLine.integral_truncatedMass _ _ (admissible μ hfirst)
    ⟨(), Set.mem_univ _⟩ (Tree.IsRandomLine.const IsAntichain.empty)
    (fun _ => MeasurableSet.const _) n

-- Arbitrary whole-generation information may determine line membership.
-- No harmonicity, depth bound, or line-past optionality is supplied.
example (μ : Measure (Step Bool Unit)) [IsProbabilityMeasure μ]
    (hfirst : ∀ᵐ ξ ∂μ, ξ false = some ())
    (L : (List Bool → Option Unit) → Set (Unit × List Bool))
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List Bool,
      MeasurableSet[BranchingProcess.State.treeFiltration u.2.length] {t | u ∈ L t}) :
    Martingale (LocalBias.StoppingLine.truncatedMass familyDependent L)
      BranchingProcess.State.treeFiltration
      (BranchingProcess.State.treeKernel (Kernel.const Unit μ) (some ())) :=
  LocalBias.StoppingLine.martingale_truncatedMass _ _ (admissible μ hfirst)
    ⟨(), Set.mem_univ _⟩ hL hs

end LocalSpineBiasExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.familyChildKernel_mass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_familyChildKernel_eligible
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.normalizedWeight_isAdmissible
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_treeKernel_unique_spine
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_treeKernel_fixedAddress
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_adaptedPayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_pathPayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.lintegral_adaptedPayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.lintegral_pathPayoff_eq

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.iSup_treeFiltration
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measurable_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_finiteHistory
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_marginal_trim
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.rnDeriv_treeKernel_marginal_trim
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.martingale_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_tendsto_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.uniformIntegrable_totalWeight_iff
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.withDensity_limsup_totalWeight_add_restrict
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.mutuallySingular_iff_limsup_totalWeight_eq_zero

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.untypedHistory
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.measurable_untypedHistory
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_treeKernel_spineRay
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_treeKernel_spinePrefix
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_fixedAddress_measure
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_treeKernel_fixedAddress
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.condLExp_treeKernel_spinePrefix
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_treeKernel_totalWeight

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.stateKernel
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.stateKernel_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.stateKernel_isMarkovKernel
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.reproductionKernel_distinguished_state
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_distinguished_state
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_statePath
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.statePath_isMarkovChain
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_pathKernel_unique_distinguished
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.eligibleStateKernel_eq_stateKernel

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_generationHistoryPayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.mass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurable_mass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.mass_eq_tsum_generation
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.mass_generation_eq_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tsum_length_eq_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tsum_le_mul_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.mass_truncate
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.truncatedMass_zero
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.truncatedMass_empty
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.spineHit
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.measurableSet_spineHit
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_linePayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_mass_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_mass_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_mass_eq_one_iff
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.martingale_truncatedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_truncatedMass_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.integral_truncatedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_truncatedMass

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.mutuallySingular_iff_limsup_totalWeight_eq_top
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_addressWeight_limsup_top

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.addressWeight_mul_tsum_stepWeight_le_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_limsup_totalWeight_eq_zero_of_familyWeight_limsup_top
