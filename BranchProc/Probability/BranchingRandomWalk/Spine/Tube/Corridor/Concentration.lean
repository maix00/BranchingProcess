/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.CountConcentration
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.FirstMoment.CubicScale
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked.CubicScale
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.Series
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.WidthPerturbation

/-!
# Marked moving-corridor count concentration on finite grids

## Public declarations

* `measurableSet_markedGridCorridor`: Measurability of the finite-grid position and mark inequalities.
* `eventually_measure_sum_grid_markedPathCount_le`: For a=n^(1/3), a positive horizon ratio and finite spine variance, first and second moment rates bound P(S ≤ m exp(aB)/2).
* `eventually_measure_sum_grid_markedPathCount_le_balanced`: Under integrated boundary balance and terminal gap γ, B=b+width−γ−τ, the failure bound is 4(k+1) exp(a(−b+2γ+δ+τ))/m.
* `eventually_measure_sum_grid_markedPathCount_le_floor`: With m=floor exp(aM), failure of count > exp(a(M+b+width−γ−2τ)) is bounded by 8(n+1) exp(a(−b+2γ+δ+τ−M)).
* `ae_eventually_sum_grid_markedPathCount_gt_floor`: If M>−b+2γ+δ+τ, the last count lower bound holds almost surely eventually.
* `ae_eventually_sum_grid_markedPathCount_gt_finiteGrid`: With M=h₀+2ε, γ=ε, δ=τ=ε/4 and b=−h₀+ε, all finite positive grid points eventually have counts > exp(a(width+ε)) almost surely.

* `ae_eventually_small_root_nested_marked_count`: An inward width perturbation allows a smaller initial population while retaining a lower bound at a prescribed horizon.

The actual count includes the terminal position restriction and a spinal mark
cutoff. Exponential concentration, the floor-rounded initial population and
Borel--Cantelli yield the finite-grid lower bound in B. Mallein,
*Branching random walk with selection at critical rate*, arXiv:1502.07390v3,
proof of Lemma 4.5, in the reflected potential convention.
The inter-grid descendants and selection coupling are separate obligations.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
open BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.MeasureTheory
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open BranchProc.Skorokhod.PathClass.StepCorridor

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open MarkedEntrance MarkedCorridor

/-- The finite integer-grid marked corridor event is measurable. -/
theorem measurableSet_markedGridCorridor (l u : ℕ → ℝ) (R : ℝ) (k : ℕ) :
    MeasurableSet {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
      (∀ j : Fin (k+1), l j ≤ p.1 j ∧ p.1 j ≤ u j) ∧ ∀ j, p.2 j ≤ R} := by
  have h1 (j : Fin (k+1)) : Measurable (fun p : (Fin (k+1) → ℝ) × (Fin k → ℝ) => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have h2 (j : Fin k) : Measurable (fun p : (Fin (k+1) → ℝ) × (Fin k → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have H : {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
      (∀ j : Fin (k+1), l j ≤ p.1 j ∧ p.1 j ≤ u j) ∧ ∀ j, p.2 j ≤ R} =
      (⋂ j : Fin (k+1), {p | l j ≤ p.1 j} ∩ {p | p.1 j ≤ u j}) ∩
      (⋂ j : Fin k, {p | p.2 j ≤ R}) := by ext p; simp
  rw [H]
  exact (MeasurableSet.iInter fun j => (measurableSet_le measurable_const (h1 j)).inter
    (measurableSet_le (h1 j) measurable_const)).inter
    (MeasurableSet.iInter fun j => measurableSet_le (h2 j) measurable_const)

/-- The true marked count in the discrete moving corridor has its first and
second moments coupled with the independent-root lower-tail estimate. -/
theorem eventually_measure_sum_grid_markedPathCount_le
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (terminal radius : ℝ) (htl : lower v < terminal)
    (htu : terminal < upper v) (hradius : 0 < radius)
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (A : ℕ → Finset Root) (hA : ∀ᶠ n in atTop, 0 < (A n).card)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := terminal-radius - (Real.pi^2)/2 *
          (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
            (Set.projIcc 0 1 zero_le_one s)) *
             (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - η
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (terminal+radius)*a)}
      (RootIndexed.stepFieldLaw (Root := Root) μ)
        {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (((A n).card:ℝ)*Real.exp (a*B)/2)} ≤
        ENNReal.ofReal (4 * Real.exp (a*(b+2*(upper-lower)
          (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))+δ+2*η-2*B) +
          Real.log ((horizon n:ℝ)+1))/((A n).card:ℝ)) := by
  let F := fun (n k : ℕ) => {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
    (∀ j : Fin (k+1), lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ) ≤ p.1 j ∧
      p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) ∧
    ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ)))) ∧
      p.1 (Fin.last k) ≤ (terminal+radius)*(n:ℝ)^(1/3:ℝ))}.indicator (fun _ => (1:ℝ≥0∞))
  have hF (n k : ℕ) : Measurable (F n k) := by
    unfold F
    apply Measurable.indicator measurable_const
    rw [show {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
         (∀ j : Fin (k+1), lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ) ≤ p.1 j ∧
           p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) ∧
         ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ)))) ∧
           p.1 (Fin.last k) ≤ (terminal+radius)*(n:ℝ)^(1/3:ℝ))} =
       {p | ((∀ j : Fin (k+1), lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ) ≤ p.1 j ∧
           p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) ∧
           (∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))))) ∧
           p.1 (Fin.last k) ≤ (terminal+radius)*(n:ℝ)^(1/3:ℝ)} from by ext p; simp [and_assoc]]
    exact ((measurableSet_markedGridCorridor
      (fun j : ℕ => lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ))
      (fun j : ℕ => upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ))
      (Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ)))) k).inter
      (measurableSet_le ((measurable_pi_apply (Fin.last k)).comp measurable_fst) measurable_const))
  have hunit (n k : ℕ) (p : (Fin (k+1) → ℝ) × (Fin k → ℝ)) : F n k p ≤ 1 := by
    classical
    unfold F
    simp only [Set.indicator_apply]
    split <;> simp
  have hpath (n k : ℕ) (p : (Fin (k+1) → ℝ) × (Fin k → ℝ))
      (hp : F n k p ≠ 0) :
      ∀ j : Fin (k+1),
        (n:ℝ)^(1/3:ℝ)*lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) ≤ p.1 j ∧
        p.1 j ≤ (n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) := by
    classical
    unfold F at hp
    simp only [Set.indicator_apply] at hp
    split at hp
    · rename_i h
      simpa only [mul_comm] using h.1
    · exact (hp rfl).elim
  have hmark (n k : ℕ) (p : (Fin (k+1) → ℝ) × (Fin k → ℝ))
      (hp : F n k p ≠ 0) : ∀ j : Fin k,
      p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))) := by
    classical
    unfold F at hp
    simp only [Set.indicator_apply] at hp
    split at hp
    · rename_i h
      exact h.2.1
    · exact (hp rfl).elim
  have hf := eventually_outer_grid_firstMoment_lower_at_cubic_scale φ μ hb hcenter hvar
    lower upper terminal radius hw hl hu hv htl htu hradius id horizon tendsto_id hh ht
    (fun n => δ*(n:ℝ)^(1/3:ℝ)) htail hη
  have hs := eventually_markedCount_secondMoment_le_at_cubic_scale φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance F hF hunit hpath hmark hη
  filter_upwards [hf,hs,hh,hA,eventually_gt_atTop (0:ℕ)] with n hfirst hsecond hhn hAn hn
  let a := (n:ℝ)^(1/3:ℝ)
  let B := terminal-radius - (Real.pi^2)/2 *
    (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
       (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - η
  let c := b+2*(upper-lower) (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))+δ+2*η-2*B +
    Real.log ((horizon n:ℝ)+1)/a
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : a*(2*B+c) = a*(b+2*(upper-lower)
      (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))+δ+2*η) +
      Real.log ((horizon n:ℝ)+1) := by
    dsimp [c]
    field_simp [ne_of_gt ha]; ring
  have hbnd := measure_sum_markedPathCount_le_of_exponential_moment_bounds φ μ
    (A n) hAn (horizon n) (hF n (horizon n)) a B c
    (by simpa only [F, a, B, id_eq, mul_comm, mul_left_comm, mul_assoc] using hfirst)
    (by rw [heq]; exact hsecond (horizon n) hhn)
  have hc : a*c = a*(b+2*(upper-lower)
      (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))+δ+2*η-2*B) +
      Real.log ((horizon n:ℝ)+1) := by
    dsimp [c]
    field_simp [ne_of_gt ha]
  rw [hc] at hbnd
  exact hbnd


theorem eventually_measure_sum_grid_markedPathCount_le_balanced
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγw : γ < upper v-lower v)
    (A : ℕ → Finset Root) (hA : ∀ᶠ n in atTop, 0 < (A n).card)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := b+(upper-lower) v-γ-τ
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
      (RootIndexed.stepFieldLaw (Root := Root) μ)
        {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (((A n).card:ℝ)*Real.exp (a*B)/2)} ≤
        ENNReal.ofReal (4 * Real.exp (a*(-b+2*γ+δ+τ) +
          Real.log ((horizon n:ℝ)+1))/((A n).card:ℝ))
 := by
  let e := min ((upper v-lower v-γ)/4) (τ/16)
  have he : 0 < e := lt_min (by linarith [hw v]) (by positivity)
  have hew : e ≤ (upper v-lower v-γ)/4 := min_le_left _ _
  have het : e ≤ τ/16 := min_le_right _ _
  have htl : lower v < upper v-γ-e := by linarith [hw v]
  have htu : upper v-γ-e < upper v := by linarith
  have hη : 0 < τ/16 := by positivity
  have h := eventually_measure_sum_grid_markedPathCount_le φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance hl hu hv (upper v-γ-e) e htl htu he
    horizon hh ht htail A hA hη
  simp only [sub_add_cancel] at h
  have hq : Tendsto (fun n => Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))
      atTop (𝓝 v) := by
    have h := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using h
  have hwlim : Tendsto (fun n => (upper-lower)
      (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) atTop (𝓝 ((upper-lower) v)) :=
    (upper-lower).continuous.continuousAt.tendsto.comp hq
  have hclose : ∀ᶠ n in atTop, (upper-lower)
      (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)) < (upper-lower) v+τ/16 :=
    hwlim.eventually_lt_const (by linarith)
  filter_upwards [h,hclose,hA,eventually_gt_atTop (0:ℕ)] with n hn hc hAn hnpos
  dsimp only at hn ⊢
  have hbalance' := hbalance v
  have hB : upper v-γ-e-e - (Real.pi^2)/2 *
      (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - τ/16
      = b + (upper-lower) v - γ - 2*e - τ/16 := by
    simp only [ContinuousMap.sub_apply]
    linarith
  rw [hB] at hn
  have ha : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have hm : 0 ≤ ((A n).card:ℝ) := by positivity
  have hthreshold : ENNReal.ofReal (((A n).card:ℝ) *
      Real.exp ((n:ℝ)^(1/3:ℝ)*(b+(upper-lower) v-γ-τ))/2) ≤
      ENNReal.ofReal (((A n).card:ℝ) *
      Real.exp ((n:ℝ)^(1/3:ℝ)*(b+(upper-lower) v-γ-2*e-τ/16))/2) := by
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hm
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  refine (measure_mono (fun field hf => le_trans hf hthreshold)).trans (hn.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ ha
  linarith


theorem eventually_measure_sum_grid_markedPathCount_le_floor
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγw : γ < upper v-lower v)
    (M : ℝ) (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ)
    (A : ℕ → Finset Root) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*M)⌋₊) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := M+b+(upper-lower) v-γ-2*τ
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
      (RootIndexed.stepFieldLaw (Root := Root) μ)
        {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (Real.exp (a*B))} ≤
        ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (a*(-b+2*γ+δ+τ-M)))
 := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hMlim := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hM)
  have hτlim := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hτ)
  have hlargeM : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*M) :=
    hMlim.eventually_ge_atTop 2
  have hlargeτ : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*τ) :=
    hτlim.eventually_ge_atTop 4
  have hfloor : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n:ℝ)^(1/3:ℝ)*M)/2 ≤ ((A n).card:ℝ) := by
    filter_upwards [hlargeM] with n hn
    rw [hA n]
    linarith [Nat.lt_floor_add_one (Real.exp ((n:ℝ)^(1/3:ℝ)*M))]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (A n).card := by
    filter_upwards [hfloor] with n hn
    exact_mod_cast (show (0:ℝ) < ((A n).card:ℝ) from
      lt_of_lt_of_le (by positivity) hn)
  have h := eventually_measure_sum_grid_markedPathCount_le_balanced φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance hl hu hv horizon hh ht htail γ hγ hγw A hpos hτ
  filter_upwards [h,hfloor,hlargeτ,hh,hpos] with n hn hfn hτn hhn hpn
  dsimp only at hn ⊢
  let a := (n:ℝ)^(1/3:ℝ)
  let w := (upper-lower) v
  have hm : 0 < ((A n).card:ℝ) := by exact_mod_cast hpn
  have hthreshold : ENNReal.ofReal (Real.exp (a*(M+b+w-γ-2*τ))) ≤
      ENNReal.ofReal (((A n).card:ℝ)*Real.exp (a*(b+w-γ-τ))/2) := by
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (a*(M+b+w-γ-2*τ))*Real.exp (a*τ) =
        Real.exp (a*M)*Real.exp (a*(b+w-γ-τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h1 := mul_le_mul_of_nonneg_left hτn (Real.exp_nonneg (a*(M+b+w-γ-2*τ)))
    have h2 := mul_le_mul_of_nonneg_right hfn (Real.exp_nonneg (a*(b+w-γ-τ)))
    change 4 ≤ Real.exp (a*τ) at hτn
    change Real.exp (a*M)/2 ≤ ((A n).card:ℝ) at hfn
    change Real.exp (a*(M+b+w-γ-2*τ))*4 ≤
      Real.exp (a*(M+b+w-γ-2*τ))*Real.exp (a*τ) at h1
    rw [hexp] at h1
    nlinarith
  refine (measure_mono (fun field hf => le_trans hf hthreshold)).trans (hn.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hm]
  have hk : (horizon n:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hhn
  have hkpos : 0 < (horizon n:ℝ)+1 := by positivity
  rw [Real.exp_add, Real.exp_log hkpos]
  have he : Real.exp (a*(-b+2*γ+δ+τ-M))*Real.exp (a*M) =
      Real.exp (a*(-b+2*γ+δ+τ)) := by rw [← Real.exp_add]; congr 1; ring
  change 4*(Real.exp (a*(-b+2*γ+δ+τ))*((horizon n:ℝ)+1)) ≤
    8*((n:ℝ)+1)*Real.exp (a*(-b+2*γ+δ+τ-M))*((A n).card:ℝ)
  rw [← he]
  have hr := mul_le_mul_of_nonneg_left hfn (Real.exp_nonneg (a*(-b+2*γ+δ+τ-M)))
  have hkn := mul_le_mul_of_nonneg_left hk (mul_nonneg (Real.exp_nonneg (a*(-b+2*γ+δ+τ-M))) (Real.exp_nonneg (a*M)))
  have hnn : 0 ≤ (n:ℝ)+1 := by positivity
  have hr2 := mul_le_mul_of_nonneg_left hr hnn
  nlinarith



theorem tsum_measure_sum_grid_markedPathCount_le_floor_ne_top
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγw : γ < upper v-lower v)
    (M : ℝ) (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ)
    (hgap : -b+2*γ+δ+τ < M)
    (A : ℕ → Finset Root) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*M)⌋₊) :
    (∑' n : ℕ, RootIndexed.stepFieldLaw (Root := Root) μ (
    let a := (n:ℝ)^(1/3:ℝ)
    let B := M+b+(upper-lower) v-γ-2*τ
    let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
    {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (Real.exp (a*B))}
    )) ≠ ∞ := by
  let Q := RootIndexed.stepFieldLaw (Root := Root) μ
  let c := M-(-b+2*γ+δ+τ)
  have hc : 0 < c := by dsimp [c]; linarith
  let Evt : ℕ → Set (RootIndexed.StepField Root ι E) := fun n : ℕ =>
    let a := (n:ℝ)^(1/3:ℝ)
    let B := M+b+(upper-lower) v-γ-2*τ
    let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
    {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (Real.exp (a*B))}
  let bound := fun n : ℕ => 8*(2*(n:ℝ)+1)*Real.exp (-c*(n:ℝ)^(1/3:ℝ))
  have hbSumm : Summable bound := by
    simpa only [bound, mul_assoc] using
      (BranchProc.Asymptotics.summable_linear_mul_exp_neg_cubicRoot hc).mul_left 8
  have hprob := eventually_measure_sum_grid_markedPathCount_le_floor φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance hl hu hv horizon hh ht htail γ hγ hγw M hM hτ A hA
  have htailBound : ∀ᶠ n : ℕ in atTop, Q (Evt n) ≤ ENNReal.ofReal (bound n) := by
    filter_upwards [hprob] with n hn
    change Q (Evt n) ≤ _ at hn
    refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [bound,c]
    have heq : (n:ℝ)^(1/3:ℝ)*(-b+2*γ+δ+τ-M) =
      -(M-(-b+2*γ+δ+τ))*(n:ℝ)^(1/3:ℝ) := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsreal : Summable (fun n => Q.real (Evt n)) := by
    apply hbSumm.of_norm_bounded_eventually_nat
    filter_upwards [htailBound] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn
    simpa only [Measure.real,ENNReal.toReal_ofReal (show 0 ≤ bound n by dsimp [bound]; positivity)] using h
  have hfinite : (∑' n, Q (Evt n)) ≠ ∞ := by
    convert hsreal.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := Evt n)).symm
  exact hfinite

theorem ae_eventually_sum_grid_markedPathCount_gt_floor
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγw : γ < upper v-lower v)
    (M : ℝ) (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ)
    (hgap : -b+2*γ+δ+τ < M)
    (A : ℕ → Finset Root) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*M)⌋₊) :
    ∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root := Root) μ), ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := M+b+(upper-lower) v-γ-2*τ
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
      ENNReal.ofReal (Real.exp (a*B)) <
      ∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))
 := by
  have hfinite := tsum_measure_sum_grid_markedPathCount_le_floor_ne_top φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance hl hu hv horizon hh ht htail γ hγ hγw M hM hτ hgap A hA
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  simpa only [Set.mem_ofPred_eq, not_le] using hn

theorem ae_eventually_sum_grid_markedPathCount_gt_finiteGrid
    {Root ι E J : Type*} [Fintype J] [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (v : J → unitInterval) (hv : ∀ j, 0 < (v j : ℝ))
    (horizon : J → ℕ → ℕ) (hh : ∀ j, ∀ᶠ n in atTop, horizon j n ≤ n)
    (ht : ∀ j, Tendsto (fun n => (horizon j n:ℝ)/(n:ℝ)) atTop (𝓝 (v j:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ∀ j, ε < upper (v j)-lower (v j))
    (A : ℕ → Finset Root) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊) :
    ∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root := Root) μ), ∀ᶠ n : ℕ in atTop, ∀ j : J,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := (upper-lower) (v j)+ε
      let G : Set ((Fin (horizon j n+1) → ℝ) × (Fin (horizon j n) → ℝ)) :=
        {p | (∀ j : Fin (horizon j n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
           p.1 (Fin.last (horizon j n)) ≤ (upper (v j)-ε)*a)}
      ENNReal.ofReal (Real.exp (a*B)) <
      ∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon j n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))
 := by
  classical
  have hfixed (j : J) : _ := ae_eventually_sum_grid_markedPathCount_gt_floor φ μ hb hcenter hvar
    hEscape lower upper hw (-h₀+ε) (ε/4) (by positivity) hbalance hl hu (hv j)
    (horizon j) (hh j) (ht j) htail ε hε.le (hεw j) (h₀+2*ε) (by linarith)
    (show 0 < ε/4 by positivity) (by linarith) A hA
  filter_upwards [ae_all_iff.mpr hfixed] with field hf
  have hφ := Filter.eventually_all.2 hf
  filter_upwards [hφ] with n hn
  intro j
  have hj := hn j
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hj
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith


theorem ae_eventually_small_root_nested_marked_count
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
    ∃ lower upper : C(unitInterval, ℝ),
      (∀ t, lower t < upper t) ∧
      (∀ t : unitInterval, upper t ≤ -h 0 + ε + h t +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))*
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) ∧
      (∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
          {p | (∀ j : Fin (horizon n+1),
            lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
            p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
            ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
             p.1 (Fin.last (horizon n)) ≤ (upper v)*a)}
        ENNReal.ofReal (Real.exp (a*(h v-η))) <
        ∑ r ∈ Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) := by
  let c := Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
  obtain ⟨ε,hε,h3ε,h2ε,l,u,hw,hl0,hu0,hbal,hupper,hwidth⟩ :=
    exists_nested_corridor_for_small_roots h hpos (c:=c) (by dsimp [c]; positivity) hη
  refine ⟨ε,hε,h3ε,h2ε,l,u,hw,hupper,?_⟩
  have hb' (t : unitInterval) : l t = -h 0+3*ε + Real.pi^2/2 *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 l u (Set.projIcc 0 1 zero_le_one s)) *
        (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) := by
    rw [hbal]
    dsimp [c]
    ring
  have hl : l ⊥ < 0 := by change l 0 < 0; rw [hl0]; linarith
  have hu : 0 < u ⊥ := by change 0 < u 0; rw [hu0]; exact hε
  have H := ae_eventually_sum_grid_markedPathCount_gt_floor φ μ hb hcenter hvar hEscape
    l u hw (-h 0+3*ε) (ε/4) (by positivity) hb' hl hu hv horizon hh ht
    (htail _ (by positivity)) 0 (by norm_num) (sub_pos.mpr (hw v))
    (h 0-2*ε) (by linarith) (τ:=ε/4) (by positivity)
    (by linarith) (fun n => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊)
    (fun n => Finset.card_range _)
  filter_upwards [H] with field hf
  filter_upwards [hf] with n hn
  dsimp only at hn ⊢
  have hB : h v-η ≤ (h 0-2*ε)+(-h 0+3*ε)+(u-l) v-0-2*(ε/4) := by
    change h v-η ≤ (h 0-2*ε)+(-h 0+3*ε)+(u v-l v)-0-2*(ε/4)
    linarith [hwidth v]
  have hle := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (1/3:ℝ))))
  exact hle.trans_lt (by simpa only [sub_zero] using hn)

/-- The nested corridor shortfall has a summable cubic-exponential probability bound. -/
theorem eventually_measure_small_root_nested_marked_count_le
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
    ∃ lower upper : C(unitInterval, ℝ),
      (∀ t, lower t < upper t) ∧
      (∀ t : unitInterval, upper t ≤ -h 0 + ε + h t +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))*
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) ∧
      (∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
          {p | (∀ j : Fin (horizon n+1),
            lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
            p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
            ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
             p.1 (Fin.last (horizon n)) ≤ (upper v)*a)}
        (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
        (∑ r ∈ Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
        ENNReal.ofReal (Real.exp (a*(h v-η)))} ≤
        ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (-ε/2*a))) := by
  let c := Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
  obtain ⟨ε,hε,h3ε,h2ε,l,u,hw,hl0,hu0,hbal,hupper,hwidth⟩ :=
    exists_nested_corridor_for_small_roots h hpos (c:=c) (by dsimp [c]; positivity) hη
  refine ⟨ε,hε,h3ε,h2ε,l,u,hw,hupper,?_⟩
  have hb' (t : unitInterval) : l t = -h 0+3*ε + Real.pi^2/2 *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 l u (Set.projIcc 0 1 zero_le_one s)) *
        (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) := by
    rw [hbal]
    dsimp [c]
    ring
  have hl : l ⊥ < 0 := by change l 0 < 0; rw [hl0]; linarith
  have hu : 0 < u ⊥ := by change 0 < u 0; rw [hu0]; exact hε
  have H := eventually_measure_sum_grid_markedPathCount_le_floor φ μ hb hcenter hvar hEscape
    l u hw (-h 0+3*ε) (ε/4) (by positivity) hb' hl hu hv horizon hh ht
    (htail _ (by positivity)) 0 (by norm_num) (sub_pos.mpr (hw v))
    (h 0-2*ε) (by linarith) (τ:=ε/4) (by positivity)
    (fun n => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊)
    (fun n => Finset.card_range _)
  filter_upwards [H] with n hn
  dsimp only at hn ⊢
  have hB : h v-η ≤ (h 0-2*ε)+(-h 0+3*ε)+(u-l) v-0-2*(ε/4) := by
    change h v-η ≤ (h 0-2*ε)+(-h 0+3*ε)+(u v-l v)-0-2*(ε/4)
    linarith [hwidth v]
  have hle := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (1/3:ℝ))))
  refine le_trans ?_ (hn.trans ?_)
  · apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq,sub_zero] at hω ⊢
    exact hω.trans (by simpa only [sub_zero] using hle)
  · apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    congr 1
    congr 1
    ring

/-- Marked-count concentration using the actual terminal cutoff. -/
theorem eventually_measure_sum_grid_markedPathCount_le_terminal_gap
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (terminal radius : ℝ) (htl : lower v < terminal)
    (htu : terminal < upper v) (hradius : 0 < radius)
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (A : ℕ → Finset Root) (hA : ∀ᶠ n in atTop, 0 < (A n).card)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := terminal-radius - (Real.pi^2)/2 *
          (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
            (Set.projIcc 0 1 zero_le_one s)) *
             (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - η
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (terminal+radius)*a)}
      (RootIndexed.stepFieldLaw (Root := Root) μ)
        {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (((A n).card:ℝ)*Real.exp (a*B)/2)} ≤
        ENNReal.ofReal (4 * Real.exp (a*(b+2*(min (upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) (terminal+radius) - lower (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)))+δ+2*η-2*B) +
          Real.log ((horizon n:ℝ)+1))/((A n).card:ℝ)) := by
  let F := fun (n k : ℕ) => {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
    (∀ j : Fin (k+1), lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ) ≤ p.1 j ∧
      p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) ∧
    ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ)))) ∧
      p.1 (Fin.last k) ≤ (terminal+radius)*(n:ℝ)^(1/3:ℝ))}.indicator (fun _ => (1:ℝ≥0∞))
  have hF (n k : ℕ) : Measurable (F n k) := by
    unfold F
    apply Measurable.indicator measurable_const
    rw [show {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
         (∀ j : Fin (k+1), lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ) ≤ p.1 j ∧
           p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) ∧
         ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ)))) ∧
           p.1 (Fin.last k) ≤ (terminal+radius)*(n:ℝ)^(1/3:ℝ))} =
       {p | ((∀ j : Fin (k+1), lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ) ≤ p.1 j ∧
           p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ)) ∧
           (∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))))) ∧
           p.1 (Fin.last k) ≤ (terminal+radius)*(n:ℝ)^(1/3:ℝ)} from by ext p; simp [and_assoc]]
    exact ((measurableSet_markedGridCorridor
      (fun j : ℕ => lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ))
      (fun j : ℕ => upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))*(n:ℝ)^(1/3:ℝ))
      (Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ)))) k).inter
      (measurableSet_le ((measurable_pi_apply (Fin.last k)).comp measurable_fst) measurable_const))
  have hunit (n k : ℕ) (p : (Fin (k+1) → ℝ) × (Fin k → ℝ)) : F n k p ≤ 1 := by
    classical
    unfold F
    simp only [Set.indicator_apply]
    split <;> simp
  have hpath (n k : ℕ) (p : (Fin (k+1) → ℝ) × (Fin k → ℝ))
      (hp : F n k p ≠ 0) :
      ∀ j : Fin (k+1),
        (n:ℝ)^(1/3:ℝ)*lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) ≤ p.1 j ∧
        p.1 j ≤ (n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) := by
    classical
    unfold F at hp
    simp only [Set.indicator_apply] at hp
    split at hp
    · rename_i h
      simpa only [mul_comm] using h.1
    · exact (hp rfl).elim
  have hmark (n k : ℕ) (p : (Fin (k+1) → ℝ) × (Fin k → ℝ))
      (hp : F n k p ≠ 0) : ∀ j : Fin k,
      p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))) := by
    classical
    unfold F at hp
    simp only [Set.indicator_apply] at hp
    split at hp
    · rename_i h
      exact h.2.1
    · exact (hp rfl).elim
  have hf := eventually_outer_grid_firstMoment_lower_at_cubic_scale φ μ hb hcenter hvar
    lower upper terminal radius hw hl hu hv htl htu hradius id horizon tendsto_id hh ht
    (fun n => δ*(n:ℝ)^(1/3:ℝ)) htail hη
  let gap := fun n k : ℕ => max 0
    (upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))-(terminal+radius))
  have hgap (n k : ℕ) : 0 ≤ gap n k := le_max_left _ _
  have heqgap (n k : ℕ) : upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))-gap n k =
      min (upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))) (terminal+radius) := by
    dsimp [gap]
    by_cases hh : upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) ≤ terminal+radius
    · rw [max_eq_left (sub_nonpos.mpr hh),min_eq_left hh,sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hh)),min_eq_right (le_of_not_ge hh)]
      ring
  have hterminal (n k : ℕ) p (hp : F n k p ≠ 0) :
      p.1 (Fin.last k) ≤ (n:ℝ)^(1/3:ℝ)*(upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))-gap n k) := by
    rw [heqgap]
    rw [show (n:ℝ)^(1/3:ℝ)*min (upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))) (terminal+radius) =
      min ((n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))
        ((n:ℝ)^(1/3:ℝ)*(terminal+radius)) by
      by_cases hh : upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) ≤ terminal+radius
      · rw [min_eq_left hh, min_eq_left (mul_le_mul_of_nonneg_left hh (by positivity))]
      · have hh' := le_of_not_ge hh
        rw [min_eq_right hh',min_eq_right (mul_le_mul_of_nonneg_left hh' (by positivity))]]
    apply le_min
    · simpa using (hpath n k p hp (Fin.last k)).2
    · unfold F at hp
      simp only [Set.indicator_apply] at hp
      split at hp
      · rename_i hmem
        rw [mul_comm]
        exact hmem.2.2
      · exact (hp rfl).elim
  have hs := eventually_markedCount_secondMoment_le_at_cubic_scale_terminal_gap φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance F hF hunit hpath hmark gap hgap hterminal hη
  have hq : Tendsto (fun n => Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)) atTop (𝓝 v) := by
    have h := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using h
  have hclose := (lower.continuous.continuousAt.tendsto.comp hq).eventually_lt_const
    (show lower v < terminal+radius by linarith)
  filter_upwards [hf,hs,hh,hA,eventually_gt_atTop (0:ℕ),hclose] with n hfirst hsecond hhn hAn hn hlclose
  change lower (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)) < terminal+radius at hlclose

  have hgw : gap n (horizon n) ≤ (upper-lower) (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)) := by
    dsimp [gap]
    simp only [sub_apply]
    exact max_le (by linarith [hw (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))]) (by linarith)
  have hsecond' := hsecond (horizon n) hhn hgw
  have hwidth : (upper-lower) (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))-gap n (horizon n) =
      min (upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) (terminal+radius) -
        lower (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)) := by
    simp only [ContinuousMap.sub_apply]
    rw [sub_right_comm,heqgap]
  rw [hwidth] at hsecond'
  let a := (n:ℝ)^(1/3:ℝ)
  let B := terminal-radius - (Real.pi^2)/2 *
    (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
       (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - η
  let c := b+2*(min (upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) (terminal+radius) - lower (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)))+δ+2*η-2*B +
    Real.log ((horizon n:ℝ)+1)/a
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : a*(2*B+c) = a*(b+2*(min (upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) (terminal+radius) - lower (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)))+δ+2*η) +
      Real.log ((horizon n:ℝ)+1) := by
    dsimp [c]
    field_simp [ne_of_gt ha]; ring
  have hbnd := measure_sum_markedPathCount_le_of_exponential_moment_bounds φ μ
    (A n) hAn (horizon n) (hF n (horizon n)) a B c
    (by simpa only [F, a, B, id_eq, mul_comm, mul_left_comm, mul_assoc] using hfirst)
    (by rw [heq]; exact hsecond')
  have hc : a*c = a*(b+2*(min (upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) (terminal+radius) - lower (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)))+δ+2*η-2*B) +
      Real.log ((horizon n:ℝ)+1) := by
    dsimp [c]
    field_simp [ne_of_gt ha]
  rw [hc] at hbnd
  exact hbnd

/-- The terminal gap cancels in the relative second-moment bound. -/
theorem eventually_measure_sum_grid_markedPathCount_le_balanced_terminal_gap
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγw : γ < upper v-lower v)
    (A : ℕ → Finset Root) (hA : ∀ᶠ n in atTop, 0 < (A n).card)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := b+(upper-lower) v-γ-τ
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
      (RootIndexed.stepFieldLaw (Root := Root) μ)
        {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (((A n).card:ℝ)*Real.exp (a*B)/2)} ≤
        ENNReal.ofReal (4 * Real.exp (a*(-b+δ+τ) +
          Real.log ((horizon n:ℝ)+1))/((A n).card:ℝ))
 := by
  let e := min ((upper v-lower v-γ)/4) (τ/16)
  have he : 0 < e := lt_min (by linarith [hw v]) (by positivity)
  have hew : e ≤ (upper v-lower v-γ)/4 := min_le_left _ _
  have het : e ≤ τ/16 := min_le_right _ _
  have htl : lower v < upper v-γ-e := by linarith [hw v]
  have htu : upper v-γ-e < upper v := by linarith
  have hη : 0 < τ/16 := by positivity
  have h := eventually_measure_sum_grid_markedPathCount_le_terminal_gap φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance hl hu hv (upper v-γ-e) e htl htu he
    horizon hh ht htail A hA hη
  simp only [sub_add_cancel] at h
  have hq : Tendsto (fun n => Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))
      atTop (𝓝 v) := by
    have h := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using h
  have hllim : Tendsto (fun n => lower
      (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) atTop (𝓝 (lower v)) :=
    lower.continuous.continuousAt.tendsto.comp hq
  have hclose : ∀ᶠ n in atTop, lower v-τ/16 < lower
      (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n)) :=
    hllim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h,hclose,hA,eventually_gt_atTop (0:ℕ)] with n hn hc hAn hnpos
  dsimp only at hn ⊢
  have hbalance' := hbalance v
  have hB : upper v-γ-e-e - (Real.pi^2)/2 *
      (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - τ/16
      = b + (upper-lower) v - γ - 2*e - τ/16 := by
    simp only [ContinuousMap.sub_apply]
    linarith
  rw [hB] at hn
  have ha : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have hm : 0 ≤ ((A n).card:ℝ) := by positivity
  have hthreshold : ENNReal.ofReal (((A n).card:ℝ) *
      Real.exp ((n:ℝ)^(1/3:ℝ)*(b+(upper-lower) v-γ-τ))/2) ≤
      ENNReal.ofReal (((A n).card:ℝ) *
      Real.exp ((n:ℝ)^(1/3:ℝ)*(b+(upper-lower) v-γ-2*e-τ/16))/2) := by
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hm
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  refine (measure_mono (fun field hf => le_trans hf hthreshold)).trans (hn.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ ha
  have hmin := min_le_right (upper (Set.projIcc 0 1 zero_le_one ((horizon n:ℝ)/n))) (upper v-γ)
  linarith

/-- The sharpened concentration bound with floor-rounded initial population. -/
theorem eventually_measure_sum_grid_markedPathCount_le_floor_terminal_gap
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγw : γ < upper v-lower v)
    (M : ℝ) (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ)
    (A : ℕ → Finset Root) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*M)⌋₊) :
    ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let B := M+b+(upper-lower) v-γ-2*τ
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))) ∧
           p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
      (RootIndexed.stepFieldLaw (Root := Root) μ)
        {field | (∑ r ∈ A n, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
          ENNReal.ofReal (Real.exp (a*B))} ≤
        ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (a*(-b+δ+τ-M)))
 := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hMlim := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hM)
  have hτlim := Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hτ)
  have hlargeM : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*M) :=
    hMlim.eventually_ge_atTop 2
  have hlargeτ : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*τ) :=
    hτlim.eventually_ge_atTop 4
  have hfloor : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n:ℝ)^(1/3:ℝ)*M)/2 ≤ ((A n).card:ℝ) := by
    filter_upwards [hlargeM] with n hn
    rw [hA n]
    linarith [Nat.lt_floor_add_one (Real.exp ((n:ℝ)^(1/3:ℝ)*M))]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (A n).card := by
    filter_upwards [hfloor] with n hn
    exact_mod_cast (show (0:ℝ) < ((A n).card:ℝ) from
      lt_of_lt_of_le (by positivity) hn)
  have h := eventually_measure_sum_grid_markedPathCount_le_balanced_terminal_gap φ μ hb hcenter hvar
    hEscape lower upper hw b δ hδ hbalance hl hu hv horizon hh ht htail γ hγ hγw A hpos hτ
  filter_upwards [h,hfloor,hlargeτ,hh,hpos] with n hn hfn hτn hhn hpn
  dsimp only at hn ⊢
  let a := (n:ℝ)^(1/3:ℝ)
  let w := (upper-lower) v
  have hm : 0 < ((A n).card:ℝ) := by exact_mod_cast hpn
  have hthreshold : ENNReal.ofReal (Real.exp (a*(M+b+w-γ-2*τ))) ≤
      ENNReal.ofReal (((A n).card:ℝ)*Real.exp (a*(b+w-γ-τ))/2) := by
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (a*(M+b+w-γ-2*τ))*Real.exp (a*τ) =
        Real.exp (a*M)*Real.exp (a*(b+w-γ-τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h1 := mul_le_mul_of_nonneg_left hτn (Real.exp_nonneg (a*(M+b+w-γ-2*τ)))
    have h2 := mul_le_mul_of_nonneg_right hfn (Real.exp_nonneg (a*(b+w-γ-τ)))
    change 4 ≤ Real.exp (a*τ) at hτn
    change Real.exp (a*M)/2 ≤ ((A n).card:ℝ) at hfn
    change Real.exp (a*(M+b+w-γ-2*τ))*4 ≤
      Real.exp (a*(M+b+w-γ-2*τ))*Real.exp (a*τ) at h1
    rw [hexp] at h1
    nlinarith
  refine (measure_mono (fun field hf => le_trans hf hthreshold)).trans (hn.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hm]
  have hk : (horizon n:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hhn
  have hkpos : 0 < (horizon n:ℝ)+1 := by positivity
  rw [Real.exp_add, Real.exp_log hkpos]
  have he : Real.exp (a*(-b+δ+τ-M))*Real.exp (a*M) =
      Real.exp (a*(-b+δ+τ)) := by rw [← Real.exp_add]; congr 1; ring
  change 4*(Real.exp (a*(-b+δ+τ))*((horizon n:ℝ)+1)) ≤
    8*((n:ℝ)+1)*Real.exp (a*(-b+δ+τ-M))*((A n).card:ℝ)
  rw [← he]
  have hr := mul_le_mul_of_nonneg_left hfn (Real.exp_nonneg (a*(-b+δ+τ-M)))
  have hkn := mul_le_mul_of_nonneg_left hk (mul_nonneg (Real.exp_nonneg (a*(-b+δ+τ-M))) (Real.exp_nonneg (a*M)))
  have hnn : 0 ≤ (n:ℝ)+1 := by positivity
  have hr2 := mul_le_mul_of_nonneg_left hr hnn
  nlinarith

/-- A nested marked corridor attains an arbitrarily low terminal cutoff with summable failure. -/
theorem eventually_measure_small_root_nested_marked_terminal_count_le
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (horizon : ℕ → ℕ) (hh : ∀ᶠ n in atTop, horizon n ≤ n)
    (ht : Tendsto (fun n => (horizon n:ℝ)/(n:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
    ∃ lower upper : C(unitInterval, ℝ),
      (∀ t, lower t < upper t) ∧
      (∀ t : unitInterval, upper t ≤ -h 0 + ε + h t +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))*
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) ∧
      ∃ γ : ℝ, 0 ≤ γ ∧ γ < upper v - lower v ∧
      upper v - γ ≤ -h 0 + η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))*
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) ∧
      (∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
          {p | (∀ j : Fin (horizon n+1),
            lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a ≤ p.1 j ∧
            p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) * a) ∧
            ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a))) ∧
             p.1 (Fin.last (horizon n)) ≤ (upper v-γ)*a)}
        (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
        (∑ r ∈ Finset.range ⌊Real.exp (a*(h 0-2*ε))⌋₊, State.markedPathCount 0
          (relativeSpinalWeight (ι := ι) realPotential) (horizon n)
          (G.indicator (fun _ => 1))
          (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
        1} ≤
        ENNReal.ofReal (8*((n:ℝ)+1)*Real.exp (-ε/2*a))) := by
  let c := Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
  obtain ⟨ε,hε,h3ε,h2ε,l,u,hw,hl0,hu0,hbal,hupper,hwidth⟩ :=
    exists_nested_corridor_for_small_roots h hpos (c:=c) (by dsimp [c]; positivity)
      (show 0 < η/4 by positivity)
  let gap := min ((u v-l v)/2) (η/4)
  let γ := u v-l v-gap
  have hg : 0 < gap := lt_min (by linarith [hw v]) (by positivity)
  have hgw : gap ≤ (u v-l v)/2 := min_le_left _ _
  have hgη : gap ≤ η/4 := min_le_right _ _
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith [hw v]
  have hγw : γ < u v-l v := by dsimp [γ]; linarith
  refine ⟨ε,hε,h3ε,by linarith,l,u,hw,hupper,γ,hγ,hγw,?_,?_⟩
  · dsimp [γ,c] at *
    linarith [hupper v,hwidth v,hgη]
  have hb' (t : unitInterval) : l t = -h 0+3*ε + Real.pi^2/2 *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 l u (Set.projIcc 0 1 zero_le_one s)) *
        (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) := by
    rw [hbal]
    dsimp [c]
    ring
  have hl : l ⊥ < 0 := by change l 0 < 0; rw [hl0]; linarith
  have hu : 0 < u ⊥ := by change 0 < u 0; rw [hu0]; exact hε
  have H := eventually_measure_sum_grid_markedPathCount_le_floor_terminal_gap φ μ hb hcenter hvar hEscape
    l u hw (-h 0+3*ε) (ε/4) (by positivity) hb' hl hu hv horizon hh ht
    (htail _ (by positivity)) γ hγ hγw
    (h 0-2*ε) (by linarith) (τ:=ε/4) (by positivity)
    (fun n => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h 0-2*ε))⌋₊)
    (fun n => Finset.card_range _)
  filter_upwards [H] with n hn
  dsimp only at hn ⊢
  have hB : 0 ≤ (h 0-2*ε)+(-h 0+3*ε)+(u-l) v-γ-2*(ε/4) := by
    change 0 ≤ (h 0-2*ε)+(-h 0+3*ε)+(u v-l v)-γ-2*(ε/4)
    dsimp [γ]
    linarith
  have hle : (1:ENNReal) ≤ ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*
      ((h 0-2*ε)+(-h 0+3*ε)+(u-l) v-γ-2*(ε/4)))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (by positivity) hB))
  refine (measure_mono (fun field hf => le_trans hf hle)).trans (hn.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  congr 1
  congr 1
  ring

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
