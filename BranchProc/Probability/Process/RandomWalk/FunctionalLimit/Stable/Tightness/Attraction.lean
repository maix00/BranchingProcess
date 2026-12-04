/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Mogulskii
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Centering
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.BlockTail
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.BlockOscillation

namespace BranchProc

/-!
# Short-block bounds from scalar stable attraction

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_shortBlock_constants_of_attraction`:
  for each `ε>0`, obtain `C,δ₀>0` such that every block-length profile with
  `0<lengthₙ` and `lengthₙ/n≤δ≤δ₀` eventually satisfies
  `P(max_{j≤lengthₙ}|Sⱼ|≥εBₙ)≤Cδ` eventually. Neither constant depends on `δ`
  or the block-length profile; the eventual index may depend on them.
- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_localOscillation_constants_of_attraction`:
  the normalized step-path failure of the double-excursion control is bounded
  by `(⌊n/widthₙ⌋+1)(Cδ)²`, and endpoint failure by `2Cδ`, when
  `2 widthₙ/n≤δ≤δ₀` and `n endpointDelta≤widthₙ` eventually. The same
  `C,δ₀` work for every block fraction and window profile.

- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_eventually_shortBlock_bound_of_attraction`:
  if `Sₙ/Bₙ` converges to a nondegenerate stable law with `0<α<2`, with
  the source sine-centering condition at `α=1`,
  then for every `ε,η>0` there is `δ>0` such that eventually
  `P(max_{1≤j≤⌊δn⌋}|Sⱼ|≥εBₙ) ≤ η`.
  No moment, regular variation or inverse-norming hypothesis is added.

All statements assume uncentered attraction to a nondegenerate stable law
with `0<α<2`, and retain `n ∫ sin(x/Bₙ) ν(dx) → 0` at `α=1`. The source
condition is imposed on the original normalization; it is not silently
assumed for a newly rescaled one.

The existing scalar-attraction Tauberian and norming-rescaling theorems supply
regular variation and the source normalization. Above index one, integrability
and zero mean are derived from the uncentered attraction. The proof then reuses
the existing truncated local-block bound; it does not repeat its maximal proof.
The source sine-centering condition at index one is transferred through the
existing norming reindexing theorem, rather than assumed for a new normalization.
This is a short-block input to A. A. Mogul'skii, “Small deviations in the sample
function space”, Theorem 4, §5 (1974), DOI:10.1137/1119081; it is not the
complete continuous-time functional limit theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory

/-- Scalar stable attraction supplies a quantitative local block bound.
At index one the sine-centering condition from Mogul'skii's introduction,
p. 755, is retained explicitly. The coefficient is independent of the block
fraction and of the block-length sequence. -/
theorem exists_shortBlock_constants_of_attraction
    {α : ℝ} {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization : ℕ → ℝ}
    (hlimit : IsAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → IsMogulskiiIndexOneCentered ν normalization)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ length : ℕ → ℕ,
        (∀ᶠ n : ℕ in atTop, 0 < length n) →
        (∀ᶠ n : ℕ in atTop, (length n : ℝ) / n ≤ δ) →
        ∀ᶠ n : ℕ in atTop,
          (iidSequenceLaw ν) (blockPrefixExceedance 0 (length n) (ε * normalization n)) ≤
            ENNReal.ofReal (C * δ) := by
  have hα₀ := hlimit.alpha_pos
  obtain ⟨d, hd, _hclock, m, hmpos, hmratio, scale, hnorm, hscaleEq, hratio, hprob, hstable, hattract⟩ :=
    hDOA.exists_source_stable_norming hlimit
      (hDOA.exists_pos_tendsto_stableScaleTime_div_of_zeroCenter hlimit)
  let := hprob
  let k : ℝ := d ^ (1 / α)
  have hk : 0 < k := Real.rpow_pos_of_pos hd _
  let θ : ℝ := ε * (k / 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let C : ℝ := (2 - α) / α + 1 + 8 / θ ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let D : ℝ := if α < 1 then truncationBiasConstant α 1 else
    if α = 1 then indexOneTruncationBiasConstant 1 else discardedTailBiasConstant α 1
  have hD : 0 ≤ D := by
    dsimp [D, truncationBiasConstant, discardedTailBiasConstant, indexOneTruncationBiasConstant]
    split_ifs with hlt heq
    · positivity
    · positivity
    · have hgt : 1 < α := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      positivity
  obtain ⟨δ₀, hδ₀, hsmallD⟩ := exists_pos_mul_lt (half_pos hθ) D
  refine ⟨C, hC, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle length hlength hlengthRatio
  have hδD : δ * D < θ / 2 := by
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left hδle hD).trans_lt hsmallD
  have htail := hDOA.isRegularlyVarying_twoSidedTail hlimit hα₀ hα₂
  have hblock : ∀ᶠ n : ℕ in atTop,
      (iidSequenceLaw ν) (blockPrefixExceedance 0 (length n) (θ * scale n)) ≤
        ENNReal.ofReal (δ * C) := by
    rcases lt_trichotomy α 1 with hlt | heq | hgt
    · have hb := eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_lt_one
        hnorm hα₀ hlt htail (by norm_num : (0 : ℝ) < 1) hθ hδ
        (by simpa [D, hlt] using hδD) length hlength hlengthRatio
      simpa [C, show (4 : ℝ) * (1 + 1) = 8 by norm_num] using hb
    · subst α
      have hsourceCenter := (hcenter rfl).of_reindexedNorming
        hd m hmratio hmpos hscaleEq
      have hb := eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_one
        hnorm htail (by norm_num : (0 : ℝ) < 1) hθ hsourceCenter hδ
        (by simpa [D] using hδD) length hlength hlengthRatio
      norm_num [C] at hb ⊢
      exact hb
    · have hint := integrable_id_of_twoSidedTail_regularlyVarying hgt htail
      have hmean := hattract.integral_eq_zero_of_index_gt_one hstable hnorm hgt hα₂
      have hb := eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_gt_one
        hnorm hα₀ hgt hα₂ htail (by norm_num : (0 : ℝ) < 1) hθ hδ
        (by simpa [D, not_lt_of_gt hgt, ne_of_gt hgt] using hδD)
        hint hmean length hlength hlengthRatio
      simpa [C, show (4 : ℝ) * (1 + 1) = 8 by norm_num] using hb
  have hscaleRatio : ∀ᶠ n : ℕ in atTop, k / 2 ≤ normalization n / scale n := by
    exact (hratio.eventually (Ioi_mem_nhds (show k / 2 < k by linarith))).mono
      (fun _ hn => hn.le)
  filter_upwards [hblock, hscaleRatio, eventually_gt_atTop (0 : ℕ)] with n hb hr hn
  have hscale := hnorm.1 n hn
  have hthreshold : θ * scale n ≤ ε * normalization n := by
    have hh := (le_div_iff₀ hscale).mp hr
    dsimp [θ]
    nlinarith
  exact (measure_mono (show blockPrefixExceedance 0 (length n) (ε * normalization n) ⊆
      blockPrefixExceedance 0 (length n) (θ * scale n) from by
        rintro path ⟨i, hi⟩
        exact ⟨i, hthreshold.trans hi⟩)).trans
    (by simpa only [mul_comm] using hb)

/-- The quantitative block bound yields an arbitrarily small excursion
probability on a sufficiently short fixed fraction of the sample horizon. -/
theorem exists_eventually_shortBlock_bound_of_attraction
    {α : ℝ} {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization : ℕ → ℝ}
    (hlimit : IsAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → IsMogulskiiIndexOneCentered ν normalization)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (iidSequenceLaw ν) (blockPrefixExceedance 0 ⌊δ * n⌋₊ (ε * normalization n)) ≤
        ENNReal.ofReal η := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ :=
    exists_shortBlock_constants_of_attraction hlimit hDOA hα₂ hcenter hε
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_pos_mul_lt hη C
  let δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hδC : C * δ ≤ η :=
    ((mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₀) hC.le).trans_lt hsmall).le
  let length : ℕ → ℕ := fun n => ⌊δ * n⌋₊
  have hlength : ∀ᶠ n : ℕ in atTop, 0 < length n := by
    have ht : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    exact (ht.eventually (eventually_ge_atTop (1 : ℝ))).mono
      (fun _ hn => Nat.floor_pos.mpr hn)
  have hratio : ∀ᶠ n : ℕ in atTop, (length n : ℝ) / n ≤ δ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hnR).mpr (Nat.floor_le (mul_nonneg hδ.le hnR.le))
  refine ⟨δ, hδ, ?_⟩
  exact (hbound δ hδ (min_le_right _ _) length hlength hratio).mono
    (fun _ hn => hn.trans (ENNReal.ofReal_le_ofReal hδC))

/-- Quantitative double-excursion and endpoint failure bounds for the actual
normalized step paths. The distribution-independent first-crossing, window
cover and endpoint estimates are all reused from `FunctionalLimit.BlockOscillation`. -/
theorem exists_localOscillation_constants_of_attraction
    {α : ℝ} {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization : ℕ → ℝ}
    (hlimit : IsAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hα₂ : α < 2)
    (hcenter : α = 1 → IsMogulskiiIndexOneCentered ν normalization)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (endpointDelta : ℝ) (width : ℕ → ℕ),
        (∀ n, 0 < width n) →
        (∀ᶠ n : ℕ in atTop, (n : ℝ) * endpointDelta ≤ width n) →
        (∀ᶠ n : ℕ in atTop, (2 * width n : ℝ) / n ≤ δ) →
        ∀ᶠ n : ℕ in atTop,
          (iidSequenceLaw ν) {path | ¬ Skorokhod.HasDoubleExcursionBound
            (normalizedStepCadlagPathIcc normalization n path) endpointDelta ε} ≤
              ((n / width n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * δ) ^ 2 ∧
          (iidSequenceLaw ν) {path | ¬ Skorokhod.HasEndpointOscillationBound
            (normalizedStepCadlagPathIcc normalization n path) endpointDelta ε} ≤
              2 * ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, δ₀, hδ₀, hbound⟩ :=
    exists_shortBlock_constants_of_attraction hlimit hDOA hα₂ hcenter (half_pos hε)
  refine ⟨C, hC, δ₀, hδ₀, ?_⟩
  intro δ hδ hδle endpointDelta width hwidth hwidthLower hratio
  have hblock := hbound δ hδ hδle (fun n => 2 * width n)
    (Eventually.of_forall fun n => Nat.mul_pos (by norm_num) (hwidth n))
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hratio)
  have hblock' : ∀ᶠ n : ℕ in atTop,
      (iidSequenceLaw ν) (blockPrefixExceedance 0 (2 * width n)
        (ε * normalization n / 2)) ≤ ENNReal.ofReal (C * δ) := by
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hblock
  have hdouble :=
    eventually_measure_not_hasDoubleExcursionBound_le_of_blockPrefixBound
      hε (ENNReal.ofReal (C * δ)) hDOA.eventually_scale_pos width hwidth hwidthLower hblock'
  have hsmallBlock : ∀ᶠ n : ℕ in atTop,
      (iidSequenceLaw ν) (blockPrefixExceedance 0 (width n)
        (ε * normalization n / 2)) ≤ ENNReal.ofReal (C * δ) := by
    filter_upwards [hblock'] with n hn
    refine (measure_mono ?_).trans hn
    rintro path ⟨i, hi⟩
    exact ⟨⟨i.val, by omega⟩, hi⟩
  have hendpoint :=
    eventually_measure_not_hasEndpointOscillationBound_le_of_blockPrefixBound
      hε (ENNReal.ofReal (C * δ)) hDOA.eventually_scale_pos width hwidthLower hsmallBlock
  filter_upwards [hdouble, hendpoint] with n hn₁ hn₂
  exact ⟨hn₁, hn₂⟩

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

end
