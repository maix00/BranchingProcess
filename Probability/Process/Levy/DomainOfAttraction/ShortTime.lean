/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.DomainOfAttraction.RealTime
public import Probability.Process.IndepIncrements.Maximal.Cadlag
public import Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Attraction

/-!
# Uniform short-duration bounds from scalar stable attraction

## Public declarations

- `ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortIncrement_bound_of_attraction`:
  from uncentered stable attraction of the time-one law, `0<α<2`, `α≠1`,
  for every `ε,η>0` there exists `δ>0` such that eventually, simultaneously
  for every deterministic `s,d≥0` with `d≤δn`,
  `P(ε≤|X(s+d)−X(s)|/Bₙ)≤η`.
  No moment, regular variation, inverse-norming or tightness input is added.

- `ProbabilityTheory.IsLevyProcess.exists_eventually_uniform_shortMaximum_bound_of_attraction`:
  under the same attraction hypotheses, for every `ε,η>0` there is `δ>0`
  such that eventually all deterministic `s,d` with `d≤δn` satisfy
  `P(∃t∈[s,s+d], εBₙ<|X(t)−X(s)|)≤η`.
  The terminal-remainder probability in Ottaviani's inequality is derived
  from the preceding increment bound, not supplied as a new assumption.

Integer times are controlled by the existing truncated block inequality after
its scalar-attraction adapter. The fractional-time remainder is controlled
uniformly by stationary increments and càdlàg bounded-time scaling. This is
an input to A. A. Mogul'skii, “Small deviations in the sample function space”,
Theorem 4, §5 (1974), DOI:10.1137/1119081. The index-one case and the continuous
J₁ oscillation-partition argument are separate obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory.IsLevyProcess

/-- Scalar attraction controls every short deterministic increment uniformly,
without moment assumptions, for stable index strictly between zero and two
and different from one. -/
theorem exists_eventually_uniform_shortIncrement_bound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2) (hα₁ : α ≠ 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
      (d : ℝ) ≤ δ * n →
        P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
          ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hblock⟩ :=
    RandomWalk.FunctionalLimit.Stable.exists_eventually_shortBlock_bound_of_attraction
      hlimit hDOA hα₂ hα₁ (half_pos hε) (half_pos hη)
  have hfactors := tendsto_inv_atTop_zero.comp (hDOA.tendsto_scale_atTop hlimit)
  have hgap := h.stationaryIncrements.eventually_uniform_measure_smul_increment_le
    h.ae_cadlag h.aemeasurable_eval 1 hfactors (half_pos hε)
    (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hblock, hgap, hDOA.eventually_scale_pos] with n hb hg hB
  have hinteger (i : ℕ) (hi : i ≤ ⌊δ * n⌋₊) :
      P {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ≤
        ENNReal.ofReal (η / 2) := by
    by_cases hi0 : i = 0
    · have heq : {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} =ᵐ[P] ∅ := by
        filter_upwards [h.ae_start_eq_zero] with ω hω
        simp [hi0, hω, not_le_of_gt (half_pos hε)]
      rw [measure_congr heq, measure_empty]
      exact bot_le
    · have hid : IdentDistrib (fun ω => X (i : ℝ≥0) ω)
          (fun path : ℕ → ℝ => ∑ k ∈ Finset.range i, path k) P
          (iidSequenceLaw (ν : Measure ℝ)) := by
        refine ⟨h.aemeasurable_eval _, (Finset.measurable_sum _
          (fun k _ => measurable_pi_apply k)).aemeasurable, ?_⟩
        simpa only [← hν] using h.map_eval_nat_eq_iidSum i (Nat.pos_of_ne_zero hi0)
      have hlaw := (hid.comp (show Measurable
        (fun x : ℝ => (normalization n)⁻¹ * x) by fun_prop)).measure_mem_eq
        (s := {x : ℝ | ε / 2 ≤ ‖x‖}) (measurableSet_le measurable_const measurable_id.norm)
      change P {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} =
        (iidSequenceLaw (ν : Measure ℝ))
          {path | ε / 2 ≤ ‖(normalization n)⁻¹ * (∑ k ∈ Finset.range i, path k)‖}
        at hlaw
      rw [hlaw]
      refine (measure_mono ?_).trans hb
      intro path hp
      change ε / 2 ≤ ‖(normalization n)⁻¹ * (∑ k ∈ Finset.range i, path k)‖ at hp
      have hlarge : ε / 2 * normalization n ≤ |∑ k ∈ Finset.range i, path k| := by
        apply (le_div_iff₀ hB).mp
        simpa only [Function.comp_def, norm_mul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hB, div_eq_mul_inv, mul_comm] using hp
      exact RandomWalk.blockPrefixExceedance_of_displacementDifference path
        (mul_pos (half_pos hε) hB) (Nat.zero_le i) (by simpa using hi)
        (by simpa [AdditivePath.displacement] using hlarge)
  have heval (d : ℝ≥0) (hd : (d : ℝ) ≤ δ * n) :
      P {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} ≤ ENNReal.ofReal η := by
    let i : ℕ := ⌊(d : ℝ)⌋₊
    have hi : i ≤ ⌊δ * n⌋₊ := Nat.floor_mono hd
    have hile : (i : ℝ≥0) ≤ d := by
      exact_mod_cast (Nat.floor_le d.2)
    let remainder : ℝ≥0 := d - (i : ℝ≥0)
    have hr : remainder ≤ 1 := by
      rw [show remainder = d - (i : ℝ≥0) from rfl, tsub_le_iff_right]
      have hh : (d : ℝ) ≤ 1 + (i : ℝ) := by
        dsimp [i]
        linarith [(Nat.lt_floor_add_one (d : ℝ)).le]
      exact_mod_cast hh
    have htime : (i : ℝ≥0) + remainder = d := add_tsub_cancel_of_le hile
    have hrem := hg (i : ℝ≥0) remainder hr
    rw [htime] at hrem
    have hsplit : {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} ⊆
        {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ∪
          {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω)‖} := by
      intro ω hω
      by_cases ha : ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖
      · exact Or.inl ha
      · apply Or.inr
        by_contra hc
        have heq : (normalization n)⁻¹ * X d ω =
            (normalization n)⁻¹ * X (i : ℝ≥0) ω +
              (normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω) := by ring
        have hn := norm_add_le ((normalization n)⁻¹ * X (i : ℝ≥0) ω)
          ((normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω))
        rw [← heq] at hn
        have hc' : ¬ ε / 2 ≤
            ‖(normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω)‖ := hc
        have hω' : ε ≤ ‖(normalization n)⁻¹ * X d ω‖ := hω
        linarith [lt_of_not_ge ha, lt_of_not_ge hc']
    calc
      _ ≤ P ({ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ∪
          {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω)‖}) :=
        measure_mono hsplit
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add (hinteger i hi) hrem
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]
        congr 1
        ring
  intro s d hd
  have hid := (h.stationaryIncrements.identDistrib_increment_of_ae_start
    h.ae_start_eq_zero s d).comp
    (show Measurable (fun x : ℝ => (normalization n)⁻¹ * x) by fun_prop)
  have hlaw := hid.measure_mem_eq (s := {x : ℝ | ε ≤ ‖x‖})
    (measurableSet_le measurable_const measurable_id.norm)
  change P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} =
    P {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} at hlaw
  rw [hlaw]
  exact heval d hd

/-- The entire short physical-time interval, rather than just one increment,
has small maximum-excursion probability under scalar stable attraction. -/
theorem exists_eventually_uniform_shortMaximum_bound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2) (hα₁ : α ≠ 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
      (d : ℝ) ≤ δ * n →
        P {ω | ∃ t ∈ Icc s (s + d),
          ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal η := by
  let ζ : ℝ := min (η / 4) (1 / 4)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨δ, hδ, hinc⟩ := h.exists_eventually_uniform_shortIncrement_bound_of_attraction
    ν μ hν hlimit hDOA hα₂ hα₁ (half_pos hε) hζ
  have hζhalf : ENNReal.ofReal ζ ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal ζ ≤ ENNReal.ofReal (1 / 4) :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ ≤ 1 / 2 := by
        have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) := by
          simp
        rw [hh]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hinc, hDOA.eventually_scale_pos] with n hi hB
  have htail (s d : ℝ≥0) (hd : (d : ℝ) ≤ δ * n) :
      P {ω | ε * normalization n / 2 < ‖X (s + d) ω - X s ω‖} ≤
        ENNReal.ofReal ζ := by
    apply (measure_mono ?_).trans (hi s d hd)
    intro ω hω
    have hω' : ε / 2 * normalization n ≤ ‖X (s + d) ω - X s ω‖ := by
      change ε * normalization n / 2 < ‖X (s + d) ω - X s ω‖ at hω
      nlinarith
    change ε / 2 ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖
    simpa only [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hB,
      div_eq_mul_inv, mul_comm] using (le_div_iff₀ hB).mpr hω'
  intro s d hd
  have hgood (t : ℝ≥0) (ht : t ∈ Icc s (s + d)) :
      (1 / 2 : ℝ≥0∞) ≤ P {ω | ‖X (s + d) ω - X t ω‖ ≤ ε * normalization n / 2} := by
    let good : Set Ω := {ω | ‖X (s + d) ω - X t ω‖ ≤ ε * normalization n / 2}
    have hm : NullMeasurableSet good P :=
      ((h.aemeasurable_eval _).sub (h.aemeasurable_eval _) |>.norm).nullMeasurableSet_preimage
        measurableSet_Iic
    have hrem : s + d - t ≤ d := tsub_le_iff_right.mpr (by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add ht.1 (le_refl d))
    have hremR : ((s + d - t : ℝ≥0) : ℝ) ≤ δ * n :=
      (show ((s + d - t : ℝ≥0) : ℝ) ≤ (d : ℝ) from by exact_mod_cast hrem).trans hd
    have htime : t + (s + d - t) = s + d := add_tsub_cancel_of_le ht.2
    have hbad : P goodᶜ ≤ ENNReal.ofReal ζ := by
      simpa only [good, Set.compl_ofPred, not_le, htime] using htail t (s + d - t) hremR
    have heq : P good = 1 - P goodᶜ := by
      simpa only [compl_compl] using prob_compl_eq_one_sub₀ hm.compl
    calc
      (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - P goodᶜ := tsub_le_tsub_left (hbad.trans hζhalf) 1
      _ = P good := heq.symm
  have hmax := h.indepIncrements.measure_intervalMaximum_mul_le h.aemeasurable_eval
    h.ae_cadlag s d (a := ε * normalization n / 2) (b := ε * normalization n / 2)
    (q := (1 / 2 : ℝ≥0∞)) hgood
  rw [add_halves] at hmax
  have hdoub := mul_le_mul_of_nonneg_left hmax (bot_le : 0 ≤ (2 : ℝ≥0∞))
  have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [← mul_assoc, htwo, one_mul] at hdoub
  calc
    _ ≤ 2 * P {ω | ε * normalization n / 2 < ‖X (s + d) ω - X s ω‖} := hdoub
    _ ≤ 2 * ENNReal.ofReal ζ := mul_le_mul_of_nonneg_left (htail s d hd) bot_le
    _ = ENNReal.ofReal (2 * ζ) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal η := by
      apply ENNReal.ofReal_le_ofReal
      have hz : ζ ≤ η / 4 := min_le_left _ _
      linarith

end ProbabilityTheory.IsLevyProcess

end
