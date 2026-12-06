module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableUpper

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Crossing
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.ChildContinuation
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.ChildPairs
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.FamilySelection

public import BranchProc.Probability.BranchingRandomWalk.Assumptions.SpinalWeightTail
public import BranchProc.Probability.BranchingRandomWalk.Examples.SpinalWeight
public import BranchProc.Probability.BranchingRandomWalk.Examples.LeftmostMoment
public import BranchProc.Probability.BranchingRandomWalk.Examples.SpinalMarkMoment
public import BranchProc.MeasureTheory.Measure.Tails.Examples
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Marked
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Marked
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.FamilyCutoff
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.SecondMoment.FiniteVariance
public import BranchProc.Probability.Sequence.Maximal.QuadraticTail
public import BranchProc.Probability.Sequence.IID.Basic
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Path

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.Combinatorics.Branching
open _root_.Filter
open scoped _root_.ENNReal _root_.Topology _root_.Classical

-- Perfectly correlated displacement and mark: the joint law is supported
-- on the diagonal, rather than constructed as a product of marginal laws.
example (μ : Measure (Step ℕ ℝ)) :
    tiltedMarkedPotentialLaw realPotential (-1) μ
      (fun p => p.1.potentialValue' realPotential p.2) =
      (tiltedPotentialLaw realPotential (-1) μ).map (fun x => (x, x)) := by
  have hr : Measurable (fun p : Step ℕ ℝ × ℕ =>
      p.1.potentialValue' realPotential p.2) :=
    measurable_from_prod_countable_left (fun i => Step.potentialValue'_measurable _ i)
  rw [← tiltedFamilyChildLaw_map_potential realPotential (-1) μ,
    Measure.map_map (by fun_prop) hr]
  rfl

-- The cutoff bound requires neither a finite untruncated cross weight nor
-- normalization of the cutoff offspring distribution.
example {X : Type*} [MeasurableSpace X] (φ : Potential X)
    (μ : Measure (Step ℕ X)) (hb : HasBoundaryNormalization φ μ) (α L : ℝ) :
    (∫⁻ ξ in {ξ | totalPotentialWeight φ (-1) ξ ≤ ENNReal.ofReal (Real.exp (α * L))},
      crossPotentialWeight φ (-1) ξ ∂μ) ≤ ENNReal.ofReal (Real.exp (α * L)) :=
  lintegral_crossPotentialWeight_on_totalWeight_le_of_boundary φ μ hb _

-- The weak tail hypothesis remains a tail hypothesis, not a log-moment
-- assumption. Only the displacement's ordinary second moment is supplied.
example {X : Type*} [MeasurableSpace X] (φ : Potential X)
    (μ : Measure (Step ℕ X)) (hb : HasBoundaryNormalization φ μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) (tiltedPotentialLaw φ (-1) μ)) :
    HasSpinalWeightTail φ μ ↔
      HasVanishingQuadraticTail (μ.withDensity (totalPotentialWeight φ (-1)))
        (logTotalPotentialWeight φ) :=
  hasSpinalWeightTail_iff_totalWeightTail φ μ hb hsq

-- On an IID sequence of *joint* increments, the path event A may depend
-- arbitrarily on the displacement and mark coordinates. No independence
-- between the two coordinates of one increment is used.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (ht : HasVanishingQuadraticTail ν Prod.snd)
    {scale : ℕ → ℝ} (hs : Tendsto scale atTop atTop)
    {length : ℕ → ℕ} {C α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hl : ∀ᶠ n in atTop, (length n : ℝ) ≤ C * scale n ^ 2) :
    ∀ᶠ n in atTop, ∀ A : Set (ℕ → ℝ × ℝ), p ≤ (iidSequenceLaw ν).real A →
      p / 2 ≤ (iidSequenceLaw ν).real
        (A ∩ {ω | ∀ j < length n, (ω j).2 ≤ α * scale n}) := by
  have hlaw (j : ℕ) : HasLaw (fun ω : ℕ → ℝ × ℝ => (ω j).2)
      (ν.map Prod.snd) (iidSequenceLaw ν) := by
    constructor
    · exact (measurable_snd.comp (measurable_pi_apply j)).aemeasurable
    · rw [show (fun ω : ℕ → ℝ × ℝ => (ω j).2) = Prod.snd ∘ (fun ω => ω j) from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply j), iidSequenceLaw_map_apply]
  have htail : HasVanishingQuadraticTail (ν.map Prod.snd) id :=
    (hasVanishingQuadraticTail_map_iff Prod.snd measurable_snd id measurable_id).2 ht
  exact eventually_measureReal_inter_marks_ge hlaw htail hs hα hp hl

-- The general compensation retains complete generation histories, including
-- the families at every strict ancestor, instead of only ancestral states.
example {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (defaultChild : ι) (n : ℕ)
    (G : List ι → (List ι → Option S) → ℝ≥0∞)
    (hG : ∀ u, u.length = n → Measurable[BranchingProcess.State.treeFiltration n] (G u)) :
    (∫⁻ t, ∑' u : List ι, if u.length = n then
      B.addressWeight u.length u.get (BranchingProcess.State.treeHistory u.length t) *
        G u t else 0 ∂BranchingProcess.State.treeKernel Q (some s.1)) =
    ∫⁻ t, G (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
      (fun v => (t v).map (Sum.elim id Subtype.val))
      ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)) :=
  BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_eq Q B hB s defaultChild n G
    (fun u hu => by subst n; exact hG u rfl)

-- This is the actual count of surviving addresses whose *every* parent
-- family satisfies the logarithmic cutoff. It uses the original centered
-- spine, not a renormalized or recentered cutoff offspring law.
example {X : Type*} [MeasurableSpace X] (φ : Potential X)
    (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (a : ℝ) :
    (∫⁻ field, ∑' z : Fin n → ℕ,
      if Combinatorics.Branching.surviveAlong field [] (List.ofFn z) ∧
        ∀ j : Fin n, logTotalPotentialWeight φ
          (field ((List.ofFn z).take j)) ≤ a then (1 : ℝ≥0∞) else 0
      ∂BranchingProcess.offspringFieldLaw μ) =
      ∫⁻ sequence, ENNReal.ofReal (Real.exp (∑ j : Fin n, (sequence j).1)) *
        (if ∀ j : Fin n, (sequence j).2 ≤ a then 1 else 0)
        ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ
          (fun p => logTotalPotentialWeight φ p.1)) := by
  classical
  have hm : Measurable (fun p : Step ℕ X × ℕ => logTotalPotentialWeight φ p.1) :=
    (logTotalPotentialWeight_measurable φ).comp measurable_fst
  have hs : MeasurableSet {records : Fin n → ℝ × ℝ | ∀ j, (records j).2 ≤ a} :=
    by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (show Measurable (fun records : Fin n → ℝ × ℝ => (records j).2) from
          measurable_snd.comp (measurable_pi_apply j)) measurable_const
  have hF : Measurable (fun records : Fin n → ℝ × ℝ =>
      if ∀ j, (records j).2 ≤ a then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite hs measurable_const
  have hi := markedPathManyToOne φ μ hb hm n hF
  refine Eq.trans ?_ hi
  apply lintegral_congr
  intro field
  apply tsum_congr
  intro z
  by_cases hs : surviveAlong field [] (List.ofFn z)
  · by_cases hc : ∀ j : Fin n, logTotalPotentialWeight φ
        (field ((List.ofFn z).take j)) ≤ a
    · simp [hs, hc, Combinatorics.UlamHarris.Mark.pathRecords]
    · simp [hs, hc, Combinatorics.UlamHarris.Mark.pathRecords]
  · simp [hs]


-- The empty path has one record vector, including when there are no child
-- labels. There is no hidden nonempty-slot or positive-time hypothesis.
example (μ : Measure (Step Empty ℝ)) [IsProbabilityMeasure μ] :
    (∫⁻ field, ∑' z : Fin 0 → Empty,
      if surviveAlong field [] (List.ofFn z) then (1 : ℝ≥0∞) else 0
      ∂BranchingProcess.offspringFieldLaw μ) = 1 := by
  simp [surviveAlong]

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_eq
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_pathPayoff_eq
#print axioms BranchProc.MeasureTheory.HasVanishingQuadraticTail.scale_threshold
#print axioms BranchProc.MeasureTheory.hasVanishingQuadraticTail_map_iff
#print axioms BranchProc.MeasureTheory.hasVanishingQuadraticTail_max_const_iff
#print axioms BranchProc.MeasureTheory.HasVanishingQuadraticTail.mono
#print axioms BranchProc.MeasureTheory.HasVanishingQuadraticTail.add
#print axioms BranchProc.MeasureTheory.hasVanishingQuadraticTail_abs_of_integrable_sq
#print axioms BranchProc.MeasureTheory.hasVanishingQuadraticTail_add_iff_of_integrable_sq
#print axioms BranchProc.ProbabilityTheory.measureReal_exists_lt_le_of_hasLaw
#print axioms BranchProc.ProbabilityTheory.tendsto_measureReal_exists_lt_of_vanishingQuadraticTail
#print axioms BranchProc.ProbabilityTheory.eventually_measureReal_inter_marks_ge
#print axioms BranchProc.Combinatorics.Branching.crossPotentialWeight_le_totalPotentialWeight_sq
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_tiltedFamilyChildLaw
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_tiltedFamilyChildLaw_cancel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.ae_tiltedFamilyChildLaw_survive
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_fst
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_apply_univ
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_isProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_eq_sum
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_map_potential
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_tiltedPotentialLaw_cancel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedMarkedPotentialLaw_fst
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedMarkedPotentialLaw_isProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_tiltedMarkedPotentialLaw
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_tiltedMarkedPotentialLaw_cancel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSpinalWeight_nonneg
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.ae_relativeSpinalWeight_nonneg
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.siblingPotentialWeight_le_exp_sub_one_of_relativeSpinalWeight_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.exp_neg_le_realizedPotentialWeight
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.tsum_indicator_mul_le_exp_sub_one
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.hasSpinalWeightTail_iff_totalWeightTail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_crossPotentialWeight_on_totalWeight_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_crossPotentialWeight_on_totalWeight_le_of_boundary
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_restrict_family
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.exists_lintegral_pathGeneration_affineCorridor_sq_le_crossWeight_mul_exp_sum_of_finiteVariance
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.exists_lintegral_pathGeneration_affineCorridor_sq_le_exp_sum_of_finiteVariance

#print axioms BranchProc.MeasureTheory.Measure.pi_sum_map_withDensity
#print axioms BranchProc.MeasureTheory.Measure.lintegral_pi_sum_map_withDensity
#print axioms BranchProc.ProbabilityTheory.Tree.measurable_pathRecords
#print axioms BranchProc.ProbabilityTheory.Tree.lintegral_sum_weighted_pathRecords
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.familyPathManyToOne
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.markedPathManyToOne
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory_eq_finitePrefix_records

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Examples.exists_boundaryLaw_spinalWeightTail_not_finiteCrossWeight
#print axioms BranchProc.MeasureTheory.optionMeasurableSingletonClass

-- Fixed finite arity controls the relative reproductive mark independently
-- of every displacement moment, without boundary normalization.
example (ν : Measure ℝ) {m : ℕ} (hm : 0 < m) :
    HasSpinalWeightTail realPotential
      (ν.map (fun x : ℝ => fun _ : Fin m => some x)) :=
  hasSpinalWeightTail_map_replicated ν hm

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_map_replicated
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.relativeSpinalWeight_replicated
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.hasSpinalWeightTail_map_replicated
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Examples.exists_boundaryLaw_spinalWeightTail_not_integrable_leftmost


-- The counterexample is an actual original reproduction law, with finite
-- displacement variance under its existing spinal measure. Its mark square
-- fails integrability under that same measure, rather than under a new law.
example : ∃ μ : Measure (Step ℕ ℝ), IsProbabilityMeasure μ ∧
    HasBoundaryNormalization realPotential μ ∧ HasSpinalWeightTail realPotential μ ∧
    (∃ σ : ℝ, 0 < σ ∧ IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) μ) (σ ^ 2)) ∧
    ¬ Integrable (fun p => relativeSpinalWeight realPotential p ^ 2)
      (tiltedFamilyChildLaw realPotential (-1) μ) := by
  obtain ⟨μ, hp, hb, _, _, ht, _, ⟨σ, hσ, hs, _⟩, hinf⟩ :=
    Examples.exists_boundaryLaw_spinalWeightTail_infinite_mark_secondMoment
  refine ⟨μ, hp, hb, ht, ⟨σ, hσ, hs⟩, ?_⟩
  intro hi
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun p => sq_nonneg (relativeSpinalWeight realPotential p)))
  rw [hinf] at he
  exact ENNReal.ofReal_ne_top he

#print axioms BranchProc.MeasureTheory.exists_probabilityMeasure_nat_vanishingQuadraticTail_infinite_secondMoment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Examples.exists_boundaryLaw_spinalWeightTail_infinite_mark_secondMoment

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measurableSet_firstDownCrossingHistory

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.hasPathHistoryIn_upper_subset_iUnion_firstDownCrossing

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measure_upperPath_le_sum_exp_mul_spinePrefix

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.ennreal_tsum_offDiagonal_mul_le_crossPotentialWeight_of_childMomentBound

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.siblingContinuationMean_le_of_weight_bound

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.siblingContinuationMean_le_of_relative_log_le

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationChildMeanOffDiagonal_selectFamily_le

#print axioms BranchProc.Combinatorics.Branching.totalPotentialWeight_eq_relative_exp_mul

#print axioms BranchProc.Combinatorics.Branching.totalPotentialWeight_le_of_relative_log_le

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_le_exp_of_critical_scale

-- No finite cross moment, tail condition, finite family or injective potential
-- is required to carry the actual marked-count law into the state-tree model.
example {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (x d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (BranchingProcess.offspringFieldLaw μ).map (fun field =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0) =
      (BranchingProcess.State.treeKernel (Spine.Additive.offspringKernel φ μ) (some x)).map
        (BranchingProcess.State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n F) :=
    Spine.Additive.map_relativeMarkedPathCount_law φ μ
      (hb.ae_totalPotentialWeight_ne_top φ μ) x d n hF

-- Realized finite weight is needed for cancellation through ENNReal.toReal;
-- the probabilistic bridge derives it a.e. instead of assuming it globally.
example {E : Type*} [MeasurableSpace E] (φ : Potential E) (x : ℝ)
    (ξ : Step ℕ E) (i : ℕ) (hf : totalPotentialWeight φ (-1) ξ ≠ ∞)
    (hi : survive ξ i) :
    relativeSpinalWeight realPotential (ξ.map (fun e => x + φ e), i) =
      relativeSpinalWeight φ (ξ, i) := relativeSpinalWeight_map_add φ x ξ i hf hi

#print axioms BranchProc.Combinatorics.Branching.Potential.ext

#print axioms BranchProc.Combinatorics.Branching.Step.potentialValue'_map

#print axioms BranchProc.Combinatorics.Branching.realizedPotentialWeight_map

#print axioms BranchProc.Combinatorics.Branching.totalPotentialWeight_map

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSpinalWeight_measurable_fixedSlot

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSpinalWeight_map

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSpinalWeight_map_add

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_markedPathCount_stateTree

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.map_relativeMarkedPathCount_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_relativeMarkedPathCount

-- Dropping family restrictions before averaging does not need exponential
-- normalization, finite family weight, or even measurability of the smaller
-- payoff/mark; the larger state-path payoff is measurable.
example {ι E M : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (x d : ℝ) (mark : Step ι ℝ × ι → M) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) × (Fin n → M) → ℝ≥0∞)
    {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ h m, F (h,m) ≤ G h) :
    (∫⁻ t, BranchingProcess.State.markedPathCount d mark n F t
      ∂BranchingProcess.State.treeKernel (Spine.Additive.offspringKernel φ μ) (some x)) ≤
      ∫⁻ field, pathGeneration φ n G x field ∂BranchingProcess.offspringFieldLaw μ :=
  Spine.Additive.lintegral_markedPathCount_le_pathGeneration φ μ x d mark n F hG hFG

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedPathCount_statePayoff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedPathCount_le_pathGeneration

-- A sole child has zero sibling weight and extended logarithm −∞, rather
-- than Real.log 0. This tests the source cutoff even at negative thresholds.
example : relativeSiblingWeight realPotential ((fun _ : Unit => some (0 : ℝ)), ()) = 0 := by
  simp [relativeSiblingWeight, tsum_fintype]

example : ENNReal.log (relativeSiblingWeight realPotential
    ((fun _ : Unit => some (0 : ℝ)), ())) = ⊥ := by
  simp [relativeSiblingWeight, tsum_fintype]

-- The exact cutoff uses log(1+exp R), with no change to the source budget exp R.
example {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (ξ : Step ℕ E) (i : ℕ) (hi : survive ξ i)
    (hf : totalPotentialWeight φ (-1) ξ ≠ ∞) (R : ℝ) :
    ENNReal.log (relativeSiblingWeight φ (ξ, i)) ≤ (R : EReal) ↔
      relativeSpinalWeight φ (ξ, i) ≤ Real.log (1 + Real.exp R) :=
  log_relativeSiblingWeight_cutoff_iff φ (ξ, i) hi hf R

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSiblingWeight

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.one_add_relativeSiblingWeight

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSiblingWeight_cutoff_iff

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.log_relativeSiblingWeight_cutoff_iff

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSiblingWeight_measurable_fixedSlot

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSiblingWeight_measurable

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.siblingPotentialWeight_le_of_cutoff

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.ae_relativeSiblingWeight_cutoff_iff

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.measure_relativeSiblingWeight_tail_le

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.ae_tiltedFamilyChildLaw_fst

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.siblingContinuationMean_le_of_relativeWeight_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.siblingContinuationMean_le_of_relativeSpinalWeight_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSiblingWeight_le_exp_sub_one_of_relativeSpinalWeight_le

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_siblingContinuationMean_le_of_cutoff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedIncrementFieldLaw_eq_iidSequenceLaw_map_fst
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedIncrementFieldLaw_apply_eq_iidSequenceLaw
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedIncrementFieldLaw_prependHistory_corridor_le_of_closedGrid
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationChildMeanOffDiagonal_le_of_closedGrid
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.eventually_pathGenerationChildMeanOffDiagonal_le_of_closedGrid
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.eventually_pathGenerationChildMeanOffDiagonal_le_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedPathCount_eq_lintegral_pathGeneration
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_stateTreePathPayoff_eq_pathGeneration
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.stateTreePathPayoff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.stateTreePathPayoff_eq_zero_of_length_ne
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.stateTreePathPayoff_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.stateTreePathPayoff_ne_zero_imp
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.stateTreePathPayoff_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.stateTreePathPayoff_ne_zero_imp_endpoint
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_list_eq_tsum_fin_of_length
