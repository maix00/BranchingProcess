/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.ShortTime
public import BranchProc.Probability.Process.Levy.PathLaw.UnitInterval
public import BranchProc.Probability.Process.Path.Skorokhod.Oscillation.ShortMaximum
public import BranchProc.MeasureTheory.Measure.CadlagPath.OscillationBounds
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Separable

namespace BranchProc

/-!
# Oscillation partitions of the actual normalized Lévy path laws

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_partitionBound_of_shortMaximum`:
  quantitative short maxima and eventual scale positivity give partition
  bounds, independently of any attraction or stable index.

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_partitionBound_of_attraction`:
  for every tolerance `ε>0` and probability budget `η>0`, a fixed positive
  partition gap controls the actual normalized path laws eventually.
- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_uniform_partitionSequence_of_attraction`:
  positive gap and vanishing tolerance sequences control their simultaneous
  partition failure probability uniformly in every horizon.

The laws are `Law((X(nt)/Bₙ)₀≤t≤1)`, not skeleton laws. Assumptions are
scalar attraction to a stable law with `0<α<2`, and Mogul'skii's original
sine-centering condition at index one. No moments or tightness premise is
introduced. A fixed uniform grid has `m+1` windows, short-maximum error
`C(2/m)`, and total partition error at most
`(m+1)(C(2/m))²+2C(2/m)→0`. Each scale's finite prefix is absorbed using
individual tightness in the existing Polish Skorokhod space before taking
any countable intersection. This is the functional-limit input (6) used by
A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5 (1974), DOI:10.1137/1119081. The generic maximum-input assembly also
serves the Gaussian endpoint.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Uniform finite windows and both endpoint estimates control partitions
under the actual normalized Lévy path law, without a tightness input. -/
theorem exists_eventually_partitionBound_of_shortMaximum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    {normalization : ℕ → ℝ}
    (hscalePos : ∀ᶠ n : ℕ in atTop, 0 < normalization n)
    (hmaximum : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0,
          (d : ℝ) ≤ δ * n → P {ω | ∃ t ∈ Icc s (s + d),
            ε * normalization n < ‖X t ω - X s ω‖} ≤ ENNReal.ofReal (C * δ))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop,
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹)) : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.admitsOscillationPartition (E := ℝ) g ε)ᶜ ≤ η := by
  let a := ε / 12
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ := hmaximum a ha
  let budget := min η 1
  have hbudget : 0 < budget.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_min hη (by norm_num)))
      (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by simp)))
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hδlim : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
  have herrlim : Tendsto (fun m : ℕ =>
      ((m : ℝ) + 1) * (C * (2 / m)) ^ 2 + 2 * (C * (2 / m))) atTop (𝓝 0) := by
    have heq : (fun m : ℕ => ((m : ℝ) + 1) * (C * (2 / m)) ^ 2 + 2 * (C * (2 / m))) =ᶠ[atTop]
        (fun m => 4 * C ^ 2 * ((m : ℝ)⁻¹ + ((m : ℝ)⁻¹) ^ 2) + 4 * C * (m : ℝ)⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      field_simp
      ring
    apply Tendsto.congr' heq.symm
    convert ((tendsto_const_nhds (x := 4 * C ^ 2)).mul
      (hinv.add (hinv.pow 2))).add
        ((tendsto_const_nhds (x := 4 * C)).mul hinv) using 1; simp
  obtain ⟨m, hm, hδsmall, herr⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hδlim.eventually (Iio_mem_nhds hδ₀)).and
      (herrlim.eventually (Iio_mem_nhds hbudget)))).exists
  have hδ : 0 < (2 : ℝ) / m := by positivity
  have hnum : (m + 1 : ℕ) * (ENNReal.ofReal (C * (2 / m))) ^ 2 +
      2 * ENNReal.ofReal (C * (2 / m)) ≤ η := by
    have hn : 0 ≤ C * (2 / m) := by positivity
    have heq : (m + 1 : ℕ) * (ENNReal.ofReal (C * (2 / m))) ^ 2 +
        2 * ENNReal.ofReal (C * (2 / m)) =
        ENNReal.ofReal (((m : ℝ) + 1) * (C * (2 / m)) ^ 2 + 2 * (C * (2 / m))) := by
      rw [← ENNReal.ofReal_pow hn, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity),
        show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_cast
    rw [heq]
    exact ((ENNReal.ofReal_le_iff_le_toReal (by dsimp [budget]; simp)).2 herr.le).trans (min_le_left _ _)
  refine ⟨1 / (32 * m), by positivity, ?_⟩
  filter_upwards [hbound (2 / m) hδ hδsmall.le, hscalePos] with n hn hB
  let clock (t : unitInterval) : ℝ≥0 := (n : ℝ≥0) * unitInterval.toNNReal t
  have hmono : Monotone clock := fun _ _ hst => mul_le_mul_of_nonneg_left hst (by positivity)
  have hcont : Continuous clock := continuous_const.mul unitInterval.toNNReal_continuous
  let Z (t : unitInterval) (ω : Ω) := (normalization n)⁻¹ * X (clock t) ω
  have hZ : ∀ t, AEMeasurable (Z t) P := fun t =>
    aemeasurable_const.mul (h.aemeasurable_eval (clock t))
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω) := by
    filter_upwards [h.ae_cadlag] with ω hω
    exact (BranchProc.IsCadlag.comp_monotone_continuous (hf := hω) hmono hcont).continuous_comp
      (continuous_const.mul continuous_id)
  have hi : HasIndepIncrements Z P := by
    exact BranchProc.ProbabilityTheory.HasIndepIncrements.comp_time (hX := ((h.map (AddMonoidHom.mulLeft (normalization n)⁻¹)
      (by change Measurable (fun x : ℝ => (normalization n)⁻¹ * x); fun_prop)
      (by change Continuous (fun x : ℝ => (normalization n)⁻¹ * x); fun_prop)).indepIncrements)) clock hmono
  have hp := BranchProc.ProbabilityTheory.HasIndepIncrements.pathLaw_partitionFailure_le_of_shortMaximum (h := hi) hZ hc m hm ha
    (b := ENNReal.ofReal (C * (2 / m))) (by
      intro l r hlr hlength
      have hlen : ((clock r - clock l : ℝ≥0) : ℝ) ≤ (2 / m) * n := by
        rw [NNReal.coe_sub (hmono hlr)]
        change (n : ℝ) * (r : ℝ) - n * (l : ℝ) ≤ (2 / m) * n
        nlinarith [mul_le_mul_of_nonneg_left hlength (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine (measure_mono ?_).trans (hn (clock l) (clock r - clock l) hlen)
      rintro ω ⟨t, ht, hbig⟩
      refine ⟨clock t, ⟨hmono ht.1, ?_⟩, ?_⟩
      · simpa only [add_tsub_cancel_of_le (hmono hlr)] using hmono ht.2
      · have hnorm : ‖Z t ω - Z l ω‖ = ‖X (clock t) ω - X (clock l) ω‖ / normalization n := by
          dsimp [Z]
          rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hB]
          ring
        exact (lt_div_iff₀ hB).1 (by rwa [hnorm] at hbig))
  have hlaw : (((h.unitIntervalPathLaw (n : ℝ≥0)).map
      (Skorokhod.scalePath (normalization n)⁻¹)) : Measure (CadlagPath unitInterval ℝ)) =
      Process.Path.Cadlag.pathLaw P Z hZ := by
    rw [ProbabilityMeasure.toMeasure_map]
    rw [← h.unitIntervalPathLaw_smul (n : ℝ≥0) (normalization n)⁻¹]
    rfl
  rw [hlaw]
  have heps : 12 * a = ε := by dsimp [a]; ring
  exact (by simpa only [heps] using hp.trans hnum)

/-- The non-Gaussian attraction adapter supplies its short-maximum bounds to
the shared continuous window and partition assembly. -/
theorem exists_eventually_partitionBound_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0)) (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop,
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹)) : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.admitsOscillationPartition (E := ℝ) g ε)ᶜ ≤ η := by
  exact h.exists_eventually_partitionBound_of_shortMaximum hDOA.eventually_scale_pos
    (fun ε hε => h.exists_shortMaximum_constants_of_attraction ν μ hν hlimit hDOA
      hα₂ hcenter hε) hε hη

/-- Every fixed-scale cutoff is absorbed before the countable intersection;
no common cutoff for infinitely many scales is assumed. -/
theorem exists_uniform_partitionSequence_of_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} (hlimit : IsAlphaStable α (μ : Measure ℝ))
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0)) (hα₂ : α < 2)
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ gap tolerance : ℕ → ℝ, (∀ m, 0 < gap m) ∧ (∀ m, 0 < tolerance m) ∧
      Tendsto tolerance atTop (𝓝 0) ∧ ∀ n : ℕ,
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹)) : Measure (CadlagPath unitInterval ℝ))
        (Skorokhod.admitsOscillationPartitionSequence (E := ℝ) gap tolerance)ᶜ ≤ η := by
  apply MeasureTheory.exists_uniform_oscillationPartitions_of_eventual_levelBounds _
    (fun _ => isTightMeasureSet_singleton) _ hη
  intro ε hε η hη
  exact h.exists_eventually_partitionBound_of_attraction ν μ hν hlimit hDOA hα₂ hcenter hε hη

end ProbabilityTheory.IsLevyProcess

end
