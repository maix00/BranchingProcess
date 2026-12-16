/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path.CubicScale
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Crossing
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.PathCount

namespace BranchProc

/-!
# First moment and first crossing at the cubic scale

## Public declarations

- `eventually_spineIntervalProbability_le_exp_at_cubic_scale`: uniform integer spine segments.
- `eventually_spinePrefixProbability_le_exp_at_cubic_scale`: actual tilted spine prefix probability.
- `eventually_crossing_and_corridorCount_le_exp_at_cubic_scale`: one-root crossing and corridor count bounds for the integrated boundary.
-/

@[expose] public section
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path
open scoped _root_.Topology _root_.ENNReal
namespace ProbabilityTheory.BranchingRandomWalk.Spine

/-- Uniform integer spine segment probability, including the suffix of
any integer horizon at the original cubic spatial scale. The prefix case
is the specialization with i = 0. -/
theorem eventually_spineIntervalProbability_le_exp_at_cubic_scale
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, i ≤ j → j ≤ n → ∀ x : ℝ,
      tiltedIncrementFieldLaw φ μ {increment | ∀ k : Fin (j-i+1),
        (n:ℝ) ^ (1/3:ℝ) * lower (Set.projIcc 0 1 zero_le_one (((i+(k:ℕ):ℕ):ℝ)/n)) ≤
          history (j-i) x increment k ∧
        history (j-i) x increment k ≤
          (n:ℝ) ^ (1/3:ℝ) * upper (Set.projIcc 0 1 zero_le_one (((i+(k:ℕ):ℕ):ℝ)/n))} ≤
      ENNReal.ofReal (Real.exp ((-(Real.pi ^ 2)/2 *
        (∫ t in ((i:ℝ)/n)..((j:ℝ)/n), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one t)) *
          (∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)+η) * (n:ℝ) ^ (1/3:ℝ))) := by
  let ν := tiltedPotentialLaw φ (-1) μ
  let : IsProbabilityMeasure ν := tiltedPotentialLaw_isProbability φ μ hb
  filter_upwards [eventually_uniform_integerIntervalGridProbability_le_exp_at_cubic_scale
    ν hcenter hvar hEscape lower upper hw hη, eventually_gt_atTop (0:ℕ)] with n hn hnpos
  intro i j hij hjn x
  let a : ℝ := (n:ℝ) ^ (1/3:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
  have h := hn i j hij hjn (x/a)
  change iidSequenceLaw ν _ ≤ _
  convert h using 2
  ext increment
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro k
  simp only [history_eq_fromIncrements, AdditivePath.fromIncrements]
  change (a * lower _ ≤ x + AdditivePath.displacement k increment ∧
      x + AdditivePath.displacement k increment ≤ a * upper _) ↔
    lower _ ≤ x/a + a⁻¹ * AdditivePath.displacement k increment ∧
      x/a + a⁻¹ * AdditivePath.displacement k increment ≤ upper _
  rw [← div_eq_inv_mul, ← add_div, le_div_iff₀ ha, div_le_iff₀ ha]
  simp only [mul_comm a]

theorem eventually_spinePrefixProbability_le_exp_at_cubic_scale
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ x : ℝ,
      tiltedIncrementFieldLaw φ μ {increment | ∀ j : Fin (k+1),
        (n:ℝ) ^ (1/3:ℝ) * lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) ≤
          history k x increment j ∧
        history k x increment j ≤
          (n:ℝ) ^ (1/3:ℝ) * upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))} ≤
        ENNReal.ofReal (Real.exp ((-(Real.pi ^ 2)/2 *
          (∫ t in (0:ℝ)..((k:ℝ)/n), continuousBoundaryDensity 2 lower upper
            (Set.projIcc 0 1 zero_le_one t)) *
          (∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)+η) * (n:ℝ) ^ (1/3:ℝ))) := by
  filter_upwards [eventually_spineIntervalProbability_le_exp_at_cubic_scale
    φ μ hboundary hcenter hvar hEscape lower upper hw hη] with n hn
  intro k hk x
  simpa only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero, zero_div] using
    hn 0 k (Nat.zero_le _) hk x

theorem eventually_crossing_and_corridorCount_le_exp_at_cubic_scale
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b : ℝ) (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let l := fun j : ℕ => a * lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
      let u := fun j : ℕ => a * upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
      (offspringFieldLaw μ (⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
        (firstDownCrossingHistory l u (k+1))) ≤
        (n:ℝ≥0∞) * ENNReal.ofReal (Real.exp (a*(b+η)))) ∧
      ∀ k ≤ n,
        (∫⁻ ω, pathGeneration φ k
          ({p : Fin (k+1) → ℝ | ∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j}.indicator
          (fun _ => (1 : ℝ≥0∞))) 0 ω ∂offspringFieldLaw μ) ≤
        ENNReal.ofReal (Real.exp (a*(b + (upper-lower)
          (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) + η))) := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous lower.continuous) (η/2) (by positivity)
  have hinv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_spinePrefixProbability_le_exp_at_cubic_scale
      φ μ hboundary hcenter hvar hEscape lower upper hw (η:=η/2) (by positivity),
      eventually_gt_atTop (0:ℕ), hinv.eventually (gt_mem_nhds hδ)] with n hprob hn hsmall
  dsimp only
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let l := fun j : ℕ => a * lower (t j)
  let u := fun j : ℕ => a * upper (t j)
  let I := fun k : ℕ => Real.pi^2/2 *
      (∫ s in (0:ℝ)..((k:ℝ)/n), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht (k : ℕ) (hk : k ≤ n) : (t k:ℝ) = (k:ℝ)/n := by
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hk)⟩)
  have hl (k : ℕ) (hk : k ≤ n) : lower (t k) = b + I k := by
    dsimp [I]
    rw [hbalance, ht k hk]
  have hp (k : ℕ) (hk : k ≤ n) :
      tiltedIncrementFieldLaw φ μ {increment | ∀ j : Fin (k+1),
        l j ≤ history k 0 increment j ∧ history k 0 increment j ≤ u j} ≤
        ENNReal.ofReal (Real.exp ((-I k+η/2)*a)) := by
    convert hprob k hk 0 using 2
    congr 1
    dsimp [I, a]
    ring
  change _ ∧ _
  constructor
  · refine (measure_firstDownCrossings_le_sum_exp_mul_prefix φ μ hboundary n 0 l u).trans ?_
    calc
      _ ≤ ∑ _k : Fin n, ENNReal.ofReal (Real.exp (a*(b+η))) := by
        apply Finset.sum_le_sum
        intro k _
        have hclose : lower (t (k+1)) ≤ lower (t k) + η/2 := by
          have hd : dist (t (k+1)) (t k) < δ := by
            change dist ((t (k+1):unitInterval):ℝ) ((t k:unitInterval):ℝ) < δ
            rw [Real.dist_eq, ht _ (by omega), ht _ k.isLt.le]
            have he : (((k:ℕ)+1:ℕ):ℝ)/n-(k:ℝ)/n = 1/n := by push_cast; ring
            rw [he, abs_of_nonneg (by positivity)]
            exact hsmall
          have h := hcont hd
          rw [Real.dist_eq] at h
          linarith [(abs_lt.mp h).2]
        refine (mul_le_mul_right (hp k k.isLt.le) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        simp only [sub_zero]
        change a * lower (t (k+1)) + (-I k+η/2)*a ≤ a*(b+η)
        have hcalc : lower (t (k+1)) - I k + η/2 ≤ b+η := by linarith [hl k k.isLt.le]
        nlinarith [mul_le_mul_of_nonneg_left hcalc ha]
      _ = _ := by simp [a, div_eq_mul_inv]
  · intro k hk
    refine (lintegral_closedCorridorCount_le_exp_mul_prefix φ μ hboundary k 0 l u).trans ?_
    refine (mul_le_mul_right (hp k hk) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simp only [sub_zero]
    change a * upper (t k) + (-I k+η/2)*a ≤ a*(b+(upper (t k)-lower (t k))+η)
    have hcalc : upper (t k)-I k+η/2 ≤ b+(upper (t k)-lower (t k))+η := by
      linarith [hl k hk]
    nlinarith [mul_le_mul_of_nonneg_left hcalc ha]

/-- The cubic-scale corridor first moment with a separate terminal position cutoff. -/
theorem eventually_corridorTerminalCount_le_exp_at_cubic_scale
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ x : ℝ,
      let a := (n:ℝ)^(1/3:ℝ)
      let l := fun j : ℕ => a * lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
      let u := fun j : ℕ => a * upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
      (∫⁻ ω, pathGeneration φ k
        ({p : Fin (k+1) → ℝ | (∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j) ∧
          p (Fin.last k) ≤ a*x}.indicator (fun _ => (1 : ℝ≥0∞))) 0 ω ∂offspringFieldLaw μ) ≤
        ENNReal.ofReal (Real.exp (a*(x - Real.pi^2/2 *
          (∫ s in (0:ℝ)..((k:ℝ)/n), continuousBoundaryDensity 2 lower upper
            (Set.projIcc 0 1 zero_le_one s)) *
          (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) + η))) := by
  filter_upwards [eventually_spinePrefixProbability_le_exp_at_cubic_scale φ μ hboundary hcenter
    hvar hEscape lower upper hw hη] with n hn
  intro k hk x
  dsimp only
  let a := (n:ℝ)^(1/3:ℝ)
  let l := fun j : ℕ => a*lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
  let u := fun j : ℕ => a*upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
  let G : Set (Fin (k+1) → ℝ) := {p | (∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j) ∧
      p (Fin.last k) ≤ a*x}
  have hbase : MeasurableSet {p : Fin (k+1) → ℝ | ∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      MeasurableSet.iInter fun j : Fin (k+1) =>
        (measurableSet_le measurable_const (measurable_pi_apply j)).inter
          (measurableSet_le (measurable_pi_apply j) measurable_const)
  have hG : MeasurableSet G :=
    hbase.inter (measurableSet_le (measurable_pi_apply (Fin.last k)) measurable_const)
  have ht : ∀ p ∈ G, p ⟨k, Nat.lt_succ_self k⟩ ≤ a*x := by
    intro p hp
    exact hp.2
  refine (lintegral_pathGeneration_le_exp_mul_spineProbability φ μ hboundary k 0 (a*x)
    G hG ht).trans ?_
  have hprob := hn k hk 0
  have hle := (measure_mono (fun _ hm => (show _ ∧ _ from hm).1) :
      tiltedIncrementFieldLaw φ μ {increment | history k 0 increment ∈ G} ≤
      tiltedIncrementFieldLaw φ μ {increment | ∀ j : Fin (k+1),
        l j ≤ history k 0 increment j ∧ history k 0 increment j ≤ u j}).trans hprob
  refine (mul_le_mul_right hle _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp [a]
  ring_nf
  rfl

end ProbabilityTheory.BranchingRandomWalk.Spine

end
