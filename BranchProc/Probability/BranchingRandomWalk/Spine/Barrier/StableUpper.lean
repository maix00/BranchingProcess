/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Crossing
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Prefix
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace BranchProc

/-!
# Stable critical-scale upper bound for survival below a line

## Public declarations

* `ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_le_exp_of_critical_scale`:
  under original exponential normalization, uncentered scalar stable attraction
  of the original spinal increment law, its escape law/clock, a_n→∞ and
  `a_n κ_X(a_n)/n→1`, put `K=−d C 2^α`. If w>0, θ≥0 and
  `θ=K w^(−α)−w/(α+1)`, then for every ε>0, eventually
  `P(∃|u|=n: V(u_j)≤θ a_n j/n, 0≤j≤n)≤exp(a_n(−w+ε))`.
  Offspring slots are countable, marks may be arbitrary measurable objects,
  and no cross moment, finite variance, nonextinction or finite family is required.

This is the reflected, original-increment-clock upper estimate in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 3.3 and proof, pp.8–9. The shrinking corridor, finite preceding-cut
mesh, common threshold, actual first-crossing sum and vanishing logarithmic
n factor are derived. The public entry is exponential, so it also covers
zero survival probability without treating Real.log(0) as negative infinity.

The coefficient K retains the derived raw clock d and reference half-width
escape constant C; it is not silently equated with the printed limiting-law
clock constant. The positive solution w is specified by its equation, avoiding
an unnecessary separate inverse-function model. Research independently retains
the original prefix, energy, first-crossing and mesh proof; no Research import
is used by this production module.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators
set_option backward.isDefEq.respectTransparency false

private lemma shrinking_integral {α τ : ℝ} (hα : 0 < α) :
    (∫ t in (0 : ℝ)..τ, (1 - t) ^ (-α / (α + 1))) =
      (α + 1) * (1 - (1 - τ) ^ (1 / (α + 1))) := by
  have hpos : 0 < α + 1 := by linarith
  have hp : -1 < -α / (α + 1) := by apply (lt_div_iff₀ hpos).2; linarith
  have he : -α / (α + 1) + 1 = 1 / (α + 1) := by field_simp; ring
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-α / (α + 1))) 1,
    integral_rpow (Or.inl hp), he]
  simp only [sub_zero, Real.one_rpow]
  field_simp

private lemma shrinking_width_energy {α τ width : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hτ1 : τ < 1) (hwidth : 0 < width)
    (lower upper : C(unitInterval, ℝ))
    (hw : ∀ t : unitInterval, upper t - lower t =
      width * (1 - τ * (t : ℝ)) ^ (1 / (α + 1))) :
    continuousBoundaryRealEnergy α lower upper =
      width ^ (-α) * (α + 1) / τ * (1 - (1 - τ) ^ (1 / (α + 1))) := by
  let F : ℝ → ℝ := fun t => width ^ (-α) * (1 - τ * t) ^ (-α / (α + 1))
  have he (t : unitInterval) : continuousBoundaryDensity α lower upper t = F t := by
    unfold continuousBoundaryDensity
    rw [hw t, Real.mul_rpow hwidth.le (Real.rpow_nonneg (by nlinarith [t.property.2] : 0 ≤ 1 - τ * (t : ℝ)) _),
      ← Real.rpow_mul (by nlinarith [t.property.2] : 0 ≤ 1 - τ * (t : ℝ))]
    dsimp [F]
    congr 2
    ring
  have hI : (∫ t : unitInterval, F t) = ∫ x in (0 : ℝ)..1, F x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc F]
  unfold continuousBoundaryRealEnergy
  rw [integral_congr_ae (Filter.Eventually.of_forall he), hI]
  change (∫ x in (0 : ℝ)..1, width ^ (-α) * (1 - τ * x) ^ (-α / (α + 1))) = _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t : ℝ => (1 - t) ^ (-α / (α + 1))) hτ.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [shrinking_integral hα]
  ring

/-- Explicit shrinking-prefix energy in Mallein v2 Lemma 3.3, p.9. -/
private lemma shrinking_prefix_upper_of_stable_attraction
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) (horizon : ℕ → ℕ)
    {τ width : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hw : 0 < width)
    (hratio : Tendsto (fun n => (horizon n : ℝ) / n) atTop (𝓝 τ))
    (hwidth : ∀ t : unitInterval, upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / n) atTop (𝓝 0))
    {D : ℝ} (hD : d * C * 2 ^ α * width ^ (-α) * (α + 1) / τ *
      (1 - (1 - τ) ^ (1 / (α + 1))) < D) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin (horizon n + 1),
        lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
          initial + (scale n)⁻¹ * AdditivePath.displacement j increment ∧
        initial + (scale n)⁻¹ * AdditivePath.displacement j increment ≤
          upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / stableScaleTime α ν (scale n))) := by
  have hα := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable.alpha_pos
  let l : C(unitInterval, ℝ) :=
    ⟨fun t => lower (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
  let u : C(unitInterval, ℝ) :=
    ⟨fun t => upper (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
  have hwidth' (t : unitInterval) : u t - l t =
      width * (1 - τ * (t : ℝ)) ^ (1 / (α + 1)) := by
    have ht : τ * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg hτ.le t.property.1
      · nlinarith [t.property.2]
    simpa only [l, u, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one ht] using
      hwidth (Set.projIcc 0 1 zero_le_one (τ * t))
  have hsep (t : unitInterval) : l t < u t := by
    have hb : 0 < 1 - τ * (t : ℝ) := by nlinarith [t.property.2]
    have hp := mul_pos hw (Real.rpow_pos_of_pos hb (1 / (α + 1)))
    rw [← hwidth' t] at hp
    linarith
  have he := shrinking_width_energy hα hτ hτ1 hw l u hwidth'
  apply eventually_prefixProbability_le_exp_of_stableDomain ν hDOA hEscape hd hclock lower upper horizon
    hτ hratio hsep scale hscale hsmall
  change d * C * 2 ^ α * continuousBoundaryRealEnergy α l u < D
  rw [he]
  convert hD using 1
  ring

/-- Critical norming converts the prefix estimate to the source survival scale. -/
private lemma shrinking_prefix_upper_of_critical_scale
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) (horizon : ℕ → ℕ)
    {τ width : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hw : 0 < width)
    (hratio : Tendsto (fun n => (horizon n : ℝ) / n) atTop (𝓝 τ))
    (hwidth : ∀ t : unitInterval, upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n * stableScaleTime α ν (scale n) / n)
      atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin (horizon n + 1),
        lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
          initial + (scale n)⁻¹ * AdditivePath.displacement j increment ∧
        initial + (scale n)⁻¹ * AdditivePath.displacement j increment ≤
          upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (scale n *
          (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
            (1 - (1 - τ) ^ (1 / (α + 1))) + ε))) := by
  intro ε hε
  let L := d * C * 2 ^ α * width ^ (-α) * (α + 1) *
    (1 - (1 - τ) ^ (1 / (α + 1)))
  let D := L / τ + ε / (2 * τ)
  have hD : d * C * 2 ^ α * width ^ (-α) * (α + 1) / τ *
      (1 - (1 - τ) ^ (1 / (α + 1))) < D := by
    have he : d * C * 2 ^ α * width ^ (-α) * (α + 1) / τ *
        (1 - (1 - τ) ^ (1 / (α + 1))) = L / τ := by dsimp [L]; ring
    rw [he]
    dsimp [D]
    linarith [div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hτ)]
  have hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / n)
      atTop (𝓝 0) := by
    have h := hbalance.div_atTop hscale
    apply h.congr'
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    change (scale n * stableScaleTime α ν (scale n) / (n : ℝ)) / scale n =
      stableScaleTime α ν (scale n) / n
    field_simp
  have hbound := shrinking_prefix_upper_of_stable_attraction ν hDOA hEscape hd hclock
    lower upper horizon hτ hτ1 hw hratio hwidth scale hscale hsmall hD
  have hrate : Tendsto (fun n => (D * (horizon n : ℝ) /
      stableScaleTime α ν (scale n)) / scale n) atTop (𝓝 (L + ε / 2)) := by
    have h := (hratio.div hbalance (by norm_num : (1 : ℝ) ≠ 0)).const_mul D
    have hconst : D * (τ / 1) = L + ε / 2 := by dsimp [D]; field_simp
    rw [hconst] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change D * (((horizon n : ℝ) / n) /
      (scale n * stableScaleTime α ν (scale n) / n)) =
        (D * (horizon n : ℝ) / stableScaleTime α ν (scale n)) / scale n
    field_simp
  filter_upwards [hbound, hscale.eventually_gt_atTop 0,
    hrate.eventually (gt_mem_nhds (show L + ε / 2 < L + ε by linarith))] with n hn hs hr
  intro initial
  refine (hn initial).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := (div_lt_iff₀ hs).mp hr
  simpa only [L, mul_comm] using hh.le

private lemma critical_curve_cost_le {α θ width K t : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcrit : θ = K * width ^ (-α) - width / (α + 1)) :
    θ * t - width * (1 - t) ^ (1 / (α + 1)) -
      K * width ^ (-α) * (α + 1) * (1 - (1 - t) ^ (1 / (α + 1))) ≤ -width := by
  have ha : 0 < α + 1 := by linarith
  have hr0 : 0 ≤ 1 / (α + 1) := by positivity
  have hr1 : 1 / (α + 1) ≤ 1 := (div_le_one ha).2 (by linarith)
  have h := rpow_one_add_le_one_add_mul_self (s := -t)
    (by linarith [ht.2]) hr0 hr1
  rw [show 1 + -t = 1 - t by ring] at h
  have hb : t ≤ (α + 1) * (1 - (1 - t) ^ (1 / (α + 1))) := by
    have hh := mul_le_mul_of_nonneg_left h ha.le
    have he : (α + 1) * (1 + 1 / (α + 1) * -t) = α + 1 - t := by field_simp; ring
    rw [he] at hh
    nlinarith
  have hc : K * width ^ (-α) * (α + 1) = θ * (α + 1) + width := by
    have hh := congrArg (fun x : ℝ => x * (α + 1)) hcrit
    field_simp at hh
    nlinarith [hh]
  have hp := mul_le_mul_of_nonneg_left hb hθ
  rw [hc]
  nlinarith [hp]

/-- The finite exponential optimization in Mallein v2 Lemma 3.3, p.9.
The supplied prefix probabilities are assembled separately from actual
small deviations; a near-by mesh endpoint incurs only the displayed error. -/
private lemma shrinking_crossing_sum_le
    {ι : Type*} [Fintype ι] {α θ width K a ε η : ℝ}
    (hα : 0 < α) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hcrit : θ = K * width ^ (-α) - width / (α + 1))
    (time endpoint : ι → ℝ) (p : ι → ℝ≥0∞)
    (htime : ∀ i, time i ∈ Set.Icc (0 : ℝ) 1)
    (hnear : ∀ i, θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1)) ≤
      θ * time i - width * (1 - time i) ^ (1 / (α + 1)) + ε)
    (hp : ∀ i, p i ≤ ENNReal.ofReal (Real.exp
      (a * (η - K * width ^ (-α) * (α + 1) *
        (1 - (1 - time i) ^ (1 / (α + 1))))))) :
    (∑ i, ENNReal.ofReal (Real.exp
      (a * (θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1))))) * p i) ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (a * (-width + ε + η))) := by
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (a * (-width + ε + η))) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp
        (a * (θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1)))))))
          (hp i)).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hc := critical_curve_cost_le hα hθ (htime i) hcrit
      have ht : θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1)) -
          K * width ^ (-α) * (α + 1) *
            (1 - (1 - time i) ^ (1 / (α + 1))) ≤ -width + ε := by
        linarith [hnear i]
      have hh := add_le_add_right (mul_le_mul_of_nonneg_left ht ha) (a * η)
      convert hh using 1 <;> ring
    _ = _ := by simp [nsmul_eq_mul]


/-- Actual-tree finite first-crossing bound in the proof of Mallein v2
Lemma 3.3, p.9, after obtaining the mesh-prefix probability bounds. -/
private lemma measure_survival_le_of_shrinking_prefix_bounds
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (N : ℕ)
    (lower upper : ℕ → ℝ) (hstart : lower 0 < 0) (hend : upper N ≤ lower N)
    {α θ width K a ε η : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hcrit : θ = K * width ^ (-α) - width / (α + 1))
    (time : Fin N → ℝ) (htime : ∀ k, time k ∈ Set.Icc (0 : ℝ) 1)
    (hcurve : ∀ k : Fin N, lower (k + 1) =
      a * (θ * ((k + 1 : ℕ) : ℝ) / N -
        width * (1 - ((k + 1 : ℕ) : ℝ) / N) ^ (1 / (α + 1))))
    (hnear : ∀ k : Fin N,
      θ * ((k + 1 : ℕ) : ℝ) / N -
        width * (1 - ((k + 1 : ℕ) : ℝ) / N) ^ (1 / (α + 1)) ≤
      θ * time k - width * (1 - time k) ^ (1 / (α + 1)) + ε)
    (hp : ∀ k : Fin N, tiltedIncrementFieldLaw φ μ {increment |
        ∀ j : Fin (k + 1), lower j < history (k + 1) 0 increment j.castSucc ∧
          history (k + 1) 0 increment j.castSucc ≤ upper j} ≤
      ENNReal.ofReal (Real.exp (a * (η - K * width ^ (-α) * (α + 1) *
        (1 - (1 - time k) ^ (1 / (α + 1))))))) :
    offspringFieldLaw μ (hasPathHistoryIn (ι := ι) φ N 0
      {p | ∀ j : Fin (N + 1), p j ≤ upper j}) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (a * (-width + ε + η))) := by
  have h := measure_upperPath_le_sum_exp_mul_spinePrefix φ μ hboundary N 0 lower upper hstart hend
  refine h.trans ?_
  have hsum := shrinking_crossing_sum_le hα hθ ha hcrit time
    (fun k : Fin N => ((k + 1 : ℕ) : ℝ) / N)
    (fun k => tiltedIncrementFieldLaw φ μ {increment |
      ∀ j : Fin (k + 1), lower j < history (k + 1) 0 increment j.castSucc ∧
        history (k + 1) 0 increment j.castSucc ≤ upper j}) htime
    (by intro k; simpa only [mul_div_assoc] using hnear k) hp
  simpa only [sub_zero, hcurve, mul_div_assoc, Fintype.card_fin] using hsum

private lemma exists_uniform_prefix_mesh (f : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∀ k : Fin n,
      ∃ j : Fin m, Asymptotics.FloorPartition.cut m n j ≤ k ∧
        f (Set.projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) / n)) ≤
          f (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) + ε := by
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hmesh⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨m, hm, ?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop (0 : ℕ)] with n hnm hn
  intro k
  obtain ⟨j, hj, hlo, hhi⟩ := Asymptotics.FloorPartition.exists_prefix_cut hm hn k.isLt
  refine ⟨j, hj, ?_⟩
  have hinv : 1 / (n : ℝ) ≤ 1 / (m : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hm)
    exact_mod_cast hnm
  have hdist : dist
      (Set.projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) / n))
      (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    apply lt_of_le_of_lt (Set.abs_projIcc_sub_projIcc zero_le_one) ?_
    rw [abs_of_nonneg hlo]
    have he : (2 : ℝ) / m = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
    rw [he] at hmesh
    linarith
  have hh := (abs_lt.mp (by simpa only [Real.dist_eq] using hf hdist)).2
  linarith

private lemma eventually_uniform_grid_prefix_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) {width : ℝ} (hw : 0 < width)
    (hwidth : ∀ t : unitInterval, upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n * stableScaleTime α ν (scale n) / n)
      atTop (𝓝 1)) {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin m,
      iidSequenceLaw ν {increment : ℕ → ℝ |
        ∀ i : Fin (Asymptotics.FloorPartition.cut m n j + 1),
          lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) ≤
            (scale n)⁻¹ * AdditivePath.displacement i increment ∧
          (scale n)⁻¹ * AdditivePath.displacement i increment ≤
            upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (scale n *
          (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
            (1 - (1 - (j : ℝ) / m) ^ (1 / (α + 1))) + η))) := by
  have hall : ∀ j : Fin m, ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw ν {increment : ℕ → ℝ |
        ∀ i : Fin (Asymptotics.FloorPartition.cut m n j + 1),
          lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) ≤
            (scale n)⁻¹ * AdditivePath.displacement i increment ∧
          (scale n)⁻¹ * AdditivePath.displacement i increment ≤
            upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (scale n *
          (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
            (1 - (1 - (j : ℝ) / m) ^ (1 / (α + 1))) + η))) := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · filter_upwards [hscale.eventually_gt_atTop 0] with n hn
      apply (prob_le_one).trans
      have hp : 1 ≤ ENNReal.ofReal (Real.exp (scale n * η)) := by
        have h := ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_nonneg hn.le hη.le))
        simpa only [ENNReal.ofReal_one] using h
      simpa only [hj, Nat.cast_zero, zero_div, sub_zero, Real.one_rpow, sub_self,
        mul_zero, zero_add] using hp
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have ht : 0 < (j : ℝ) / m := by
        apply div_pos _ hmR
        exact_mod_cast Nat.pos_of_ne_zero hj
      have ht1 : (j : ℝ) / m < 1 := (div_lt_one hmR).2 (by exact_mod_cast j.isLt)
      have hratio : Tendsto (fun n => (Asymptotics.FloorPartition.cut m n j : ℝ) / n)
          atTop (𝓝 ((j : ℝ) / m)) :=
        Asymptotics.tendsto_floorTime_div_nat ht.le
      have h := shrinking_prefix_upper_of_critical_scale ν hDOA hEscape hd hclock lower upper
        (fun n => Asymptotics.FloorPartition.cut m n j) ht ht1 hw hratio hwidth
        scale hscale hbalance η hη
      filter_upwards [h] with n hn
      simpa only [zero_add] using hn 0
  simpa only [Finset.mem_univ, forall_const] using Finset.univ.eventually_all.2
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hall j)


private lemma strict_prefix_subset_grid_prefix
    (lower upper : C(unitInterval, ℝ)) {a : ℝ} (ha : 0 < a)
    (n k H : ℕ) (hH : H ≤ k) :
    {increment : ℕ → ℝ | ∀ j : Fin (k + 1),
      a * lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) <
        history (k + 1) 0 increment j.castSucc ∧
      history (k + 1) 0 increment j.castSucc ≤
        a * upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ⊆
    {increment : ℕ → ℝ | ∀ i : Fin (H + 1),
      lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) ≤
        a⁻¹ * AdditivePath.displacement i increment ∧
      a⁻¹ * AdditivePath.displacement i increment ≤
        upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n))} := by
  intro increment hi i
  have h := hi ⟨i, by omega⟩
  simp only [history_eq_fromIncrements, AdditivePath.fromIncrements, zero_add] at h
  change a * lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) <
      AdditivePath.displacement i increment ∧ AdditivePath.displacement i increment ≤
        a * upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) at h
  rw [← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ ha).2
    simpa only [mul_comm] using h.1.le
  · exact (div_le_iff₀ ha).2 (by simpa only [mul_comm] using h.2)

/-- The quantitative original-clock version of Mallein v2 Lemma 3.3,
pp.8–9, in the library exp(−X) convention, with no extra cross moment. -/
theorem eventually_measure_survival_le_exp_of_critical_scale
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (ν : Measure (Step ι X)) [IsProbabilityMeasure ν]
    (hboundary : HasBoundaryNormalization φ ν)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ ν hboundary
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) ν) μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) ν) (B n) /
      (n : ℝ)) atTop (𝓝 d))
    {θ width : ℝ} (hθ : 0 ≤ θ) (hw : 0 < width)
    (hcrit : θ = (-d * C * 2 ^ α) * width ^ (-α) - width / (α + 1))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n *
      stableScaleTime α (tiltedPotentialLaw φ (-1) ν) (scale n) / n) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      offspringFieldLaw ν (hasPathHistoryIn (ι := ι) φ n 0
        {p | ∀ j : Fin (n + 1), p j ≤ scale n * (θ * ((j : ℝ) / n))}) ≤
        ENNReal.ofReal (Real.exp (scale n * (-width + ε))) := by
  intro ε hε
  let law := tiltedPotentialLaw φ (-1) ν
  let : IsProbabilityMeasure law := tiltedPotentialLaw_isProbability φ ν hboundary
  have hα := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable.alpha_pos
  have hr : 0 < 1 / (α + 1) := by positivity
  let lower : C(unitInterval, ℝ) :=
    ⟨fun t => θ * (t : ℝ) - width * (1 - (t : ℝ)) ^ (1 / (α + 1)), by
      fun_prop (disch := exact Or.inr hr.le)⟩
  let upper : C(unitInterval, ℝ) := ⟨fun t => θ * (t : ℝ), by fun_prop⟩
  have hwidth (t : unitInterval) : upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)) := by dsimp [lower, upper]; ring
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨m, hm, hmesh⟩ := exists_uniform_prefix_mesh lower hη
  have hpref := eventually_uniform_grid_prefix_upper law hDOA hEscape hd hclock
    lower upper hw hwidth scale hscale hbalance hm hη
  have hlog := StableScaleTime.tendsto_log_nat_div (b := 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hscale
    (hbalance.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  filter_upwards [hmesh, hpref, hscale.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ), hlog.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with n hn hp hs hn0 hlogn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let l := fun j : ℕ => scale n * lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))
  let u := fun j : ℕ => scale n * upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))
  choose slot hslot hnear using hn
  let time := fun k : Fin n => (slot k : ℝ) / m
  have htime (k : Fin n) : time k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hmR.le, ?_⟩
    exact (div_le_one hmR).2 (by exact_mod_cast (slot k).isLt.le)
  have hpoint (k : Fin n) : ((k + 1 : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    exact (div_le_one hnR).2 (by exact_mod_cast Nat.succ_le_of_lt k.isLt)
  have hstart : l 0 < 0 := by
    dsimp only [l]
    simp only [Nat.cast_zero, zero_div, Set.projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
    dsimp [lower]
    simp only [mul_zero, sub_zero, Real.one_rpow, mul_one, zero_sub]
    exact mul_neg_of_pos_of_neg hs (neg_neg_of_pos hw)
  have hend : u n ≤ l n := by
    dsimp [u, l, upper, lower]
    rw [div_self hnR.ne', Set.projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
    simp only [sub_self, Real.zero_rpow hr.ne', mul_zero, sub_zero]
    exact le_rfl
  have hcurve (k : Fin n) : l (k + 1) =
      scale n * (θ * ((k + 1 : ℕ) : ℝ) / n -
        width * (1 - ((k + 1 : ℕ) : ℝ) / n) ^ (1 / (α + 1))) := by
    dsimp [l, lower]
    rw [Set.projIcc_of_mem zero_le_one (hpoint k)]
    simp only [mul_div_assoc]
  have hnear' (k : Fin n) :
      θ * ((k + 1 : ℕ) : ℝ) / n -
        width * (1 - ((k + 1 : ℕ) : ℝ) / n) ^ (1 / (α + 1)) ≤
      θ * time k - width * (1 - time k) ^ (1 / (α + 1)) + η := by
    have ht : (slot k : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := htime k
    simpa only [lower, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one (hpoint k),
      Set.projIcc_of_mem zero_le_one ht, mul_div_assoc, time] using hnear k
  have hprefix (k : Fin n) : tiltedIncrementFieldLaw φ ν {increment |
      ∀ j : Fin (k + 1), l j < history (k + 1) 0 increment j.castSucc ∧
        history (k + 1) 0 increment j.castSucc ≤ u j} ≤
      ENNReal.ofReal (Real.exp (scale n * (η - (-d * C * 2 ^ α) * width ^ (-α) *
        (α + 1) * (1 - (1 - time k) ^ (1 / (α + 1)))))) := by
    have hb := (measure_mono (strict_prefix_subset_grid_prefix lower upper hs n k
      (Asymptotics.FloorPartition.cut m n (slot k)) (hslot k))).trans (hp (slot k))
    change iidSequenceLaw law _ ≤ _
    have he : scale n * (η - (-d * C * 2 ^ α) * width ^ (-α) *
        (α + 1) * (1 - (1 - time k) ^ (1 / (α + 1)))) =
      scale n * (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
        (1 - (1 - time k) ^ (1 / (α + 1))) + η) := by ring
    rw [he]
    exact hb
  have hfinite := measure_survival_le_of_shrinking_prefix_bounds φ ν hboundary n l u hstart hend
    hα hθ hs.le hcrit time htime hcurve hnear' hprefix
  have hevent : hasPathHistoryIn (ι := ι) φ n 0
      {p | ∀ j : Fin (n + 1), p j ≤ scale n * (θ * ((j : ℝ) / n))} ⊆
      hasPathHistoryIn (ι := ι) φ n 0 {p | ∀ j : Fin (n + 1), p j ≤ u j} := by
    rintro field ⟨v, hv, hs', hpath⟩
    refine ⟨v, hv, hs', ?_⟩
    intro j
    have ht : (j : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      exact (div_le_one hnR).2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    simpa only [u, upper, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one ht] using hpath j
  refine (measure_mono hevent).trans (hfinite.trans ?_)
  have hnexp : (n : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log (n : ℝ))) := by
    rw [Real.exp_log hnR]
    simp
  rw [hnexp, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hlog' := (div_lt_iff₀ hs).mp hlogn
  dsimp [η]
  nlinarith [hlog']


end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end
