/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.RealTime
public import BranchProc.Probability.Process.IndepIncrements.Maximal.RightContinuous
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Attraction

open BranchProc

/-!
This preserves the implementation at root revision
`b5eb386ae1940c7ba97fe9e72b29ddee076705c3` before the shared transfer and
finite-prefix normalization repair. It is a recovered formalization route,
not a claim that the cited reference prints these exact quantitative APIs.

# Uniform short-duration bounds from scalar stable attraction

## Public declarations

- `LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_shortIncrement_constants_of_attraction`:
  for each `ε>0`, obtain `C,δ₀>0`, independent of `δ`, so that for every
  `0<δ≤δ₀`, eventually all deterministic `s,d≥0` with `d≤δn` satisfy
  `P(ε≤|X(s+d)−X(s)|/Bₙ)≤Cδ`.
- `LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_shortMaximum_constants_of_attraction`:
  with the same quantifier order, `P(∃t∈[s,s+d], εBₙ<|X(t)−X(s)|)≤Cδ`.

- `LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_eventually_uniform_shortIncrement_bound_of_attraction`:
  from uncentered stable attraction of the time-one law, `0<α<2`, with source
  sine-centering at `α=1`,
  for every `ε,η>0` there exists `δ>0` such that eventually, simultaneously
  for every deterministic `s,d≥0` with `d≤δn`,
  `P(ε≤|X(s+d)−X(s)|/Bₙ)≤η`.
  No moment, regular variation, inverse-norming or tightness input is added.

- `LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_eventually_uniform_shortMaximum_bound_of_attraction`:
  under the same attraction hypotheses, for every `ε,η>0` there is `δ>0`
  such that eventually all deterministic `s,d` with `d≤δn` satisfy
  `P(∃t∈[s,s+d], εBₙ<|X(t)−X(s)|)≤η`.
  The terminal-remainder probability in Ottaviani's inequality is derived
  from the preceding increment bound, not supplied as a new assumption.

All statements assume uncentered scalar attraction of the time-one law to a
nondegenerate stable law with `0<α<2`. At `α=1`, the source condition
`n ∫ sin(x/Bₙ) ν(dx) → 0` remains explicit. The constants are chosen before
`δ`; the eventual horizon may depend on the fixed `δ`. No uniform cutoff
simultaneous over all `δ` is asserted.

Integer times are controlled by the existing truncated block inequality after
its scalar-attraction adapter. The fractional-time remainder is controlled
uniformly by stationary increments and càdlàg bounded-time scaling. This is
an input to A. A. Mogul'skii, “Small deviations in the sample function space”,
Theorem 4, §5 (1974), DOI:10.1137/1119081. The continuous J₁
oscillation-partition argument remains a separate obligation.
At index one the original sine-centering condition remains explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.ProbabilityTheory.RandomWalk _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions

/-- Scalar attraction controls every short deterministic increment uniformly,
without moment assumptions, for stable index strictly between zero and two.
At index one the source sine-centering condition is explicit. -/
theorem exists_shortIncrement_constants_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
        (d : ℝ) ≤ δ * n →
          P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
            ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, δ₀, hδ₀, hblockProvider⟩ :=
    RandomWalk.FunctionalLimit.Stable.exists_shortBlock_constants_of_attraction
      hlimit hDOA hα₂ hcenter (half_pos hε)
  refine ⟨C + 1, by positivity, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle
  have hlength : ∀ᶠ n : ℕ in atTop, 0 < ⌊δ * n⌋₊ := by
    have ht : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    exact (ht.eventually (eventually_ge_atTop (1 : ℝ))).mono
      (fun _ hn => Nat.floor_pos.mpr hn)
  have hratio : ∀ᶠ n : ℕ in atTop, (⌊δ * n⌋₊ : ℝ) / n ≤ δ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hnR).mpr (Nat.floor_le (mul_nonneg hδ.le hnR.le))
  have hblock := hblockProvider δ hδ hδle (fun n => ⌊δ * n⌋₊) hlength hratio
  have hfactors := tendsto_inv_atTop_zero.comp (hDOA.tendsto_scale_atTop hlimit)
  have hgap := h.stationaryIncrements.eventually_uniform_measure_smul_increment_le
    h.ae_cadlag h.aemeasurable_eval 1 hfactors (half_pos hε)
    (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [hblock, hgap, hDOA.eventually_scale_pos] with n hb hg hB
  have hinteger (i : ℕ) (hi : i ≤ ⌊δ * n⌋₊) :
      P {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ≤
        ENNReal.ofReal (C * δ) := by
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
      P {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} ≤ ENNReal.ofReal ((C + 1) * δ) := by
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
      _ ≤ ENNReal.ofReal (C * δ) + ENNReal.ofReal δ :=
        add_le_add (hinteger i hi) hrem
      _ = ENNReal.ofReal ((C + 1) * δ) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC.le hδ.le) hδ.le]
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
theorem exists_shortMaximum_constants_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
        (d : ℝ) ≤ δ * n →
          P {ω | ∃ t ∈ Icc s (s + d),
            ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, δ₁, hδ₁, hincProvider⟩ := exists_shortIncrement_constants_of_attraction h
    ν μ hν hlimit hDOA hα₂ hcenter (half_pos hε)
  let δ₀ := min δ₁ (1 / (4 * C))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨2 * C, by positivity, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle
  let ζ : ℝ := C * δ
  have hζquarter : ζ ≤ 1 / 4 := by
    have hd : δ ≤ 1 / (4 * C) := hδle.trans (min_le_right _ _)
    have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hd
    dsimp [ζ]
    nlinarith
  have hinc := hincProvider δ hδ (hδle.trans (min_le_left _ _))
  have hζhalf : ENNReal.ofReal ζ ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal ζ ≤ ENNReal.ofReal (1 / 4) :=
        ENNReal.ofReal_le_ofReal hζquarter
      _ ≤ 1 / 2 := by
        have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) := by
          simp
        rw [hh]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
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
  have hmax := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_mul_le (h := h.indepIncrements) h.aemeasurable_eval
    (h.ae_cadlag.mono fun _ hc => hc.isRightContinuous) s d (a := ε * normalization n / 2) (b := ε * normalization n / 2)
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
    _ = ENNReal.ofReal (2 * ζ) := by
      simpa only [ENNReal.ofReal_ofNat] using
        (ENNReal.ofReal_mul (p := (2 : ℝ)) (q := ζ) (by norm_num)).symm
    _ = ENNReal.ofReal ((2 * C) * δ) := by
      congr 1
      dsimp [ζ]
      ring

/-- Small-error form of the quantitative short-increment estimate. -/
theorem exists_eventually_uniform_shortIncrement_bound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
      (d : ℝ) ≤ δ * n →
        P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
          ENNReal.ofReal η := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ := exists_shortIncrement_constants_of_attraction h
    ν μ hν hlimit hDOA hα₂ hcenter hε
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_pos_mul_lt hη C
  let δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hcost : C * δ ≤ η :=
    ((mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₀) hC.le).trans_lt hsmall).le
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbound δ hδ (min_le_right _ _)] with n hn
  intro s d hd
  exact (hn s d hd).trans (ENNReal.ofReal_le_ofReal hcost)

/-- Small-error form of the quantitative short-maximum estimate. -/
theorem exists_eventually_uniform_shortMaximum_bound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
      (d : ℝ) ≤ δ * n →
        P {ω | ∃ t ∈ Icc s (s + d),
          ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ := exists_shortMaximum_constants_of_attraction h
    ν μ hν hlimit hDOA hα₂ hcenter hε
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_pos_mul_lt hη C
  let δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hcost : C * δ ≤ η :=
    ((mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₀) hC.le).trans_lt hsmall).le
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbound δ hδ (min_le_right _ _)] with n hn
  intro s d hd
  exact (hn s d hd).trans (ENNReal.ofReal_le_ofReal hcost)

end LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions

end

#print axioms LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_shortIncrement_constants_of_attraction
#print axioms LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_shortMaximum_constants_of_attraction
#print axioms LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_eventually_uniform_shortIncrement_bound_of_attraction
#print axioms LiteratureProofTest.Mogulskii1974.ContinuousShortExcursions.exists_eventually_uniform_shortMaximum_bound_of_attraction
