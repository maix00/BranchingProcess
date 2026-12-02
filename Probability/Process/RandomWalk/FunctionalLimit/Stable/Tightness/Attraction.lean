/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Distributions.Stable.Attraction.Norming.Rescaling.Mogulskii
public import Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Centering
public import Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.BlockTail

/-!
# Short-block bounds from scalar stable attraction

## Public declarations

- `ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_eventually_shortBlock_bound_of_attraction`:
  if `Sₙ/Bₙ` converges to a nondegenerate stable law with `0<α<2`, `α≠1`,
  then for every `ε,η>0` there is `δ>0` such that eventually
  `P(max_{1≤j≤⌊δn⌋}|Sⱼ|≥εBₙ) ≤ η`.
  No moment, regular variation or inverse-norming hypothesis is added.

The existing scalar-attraction Tauberian and norming-rescaling theorems supply
regular variation and the source normalization. Above index one, integrability
and zero mean are derived from the uncentered attraction. The proof then reuses
the existing truncated local-block bound; it does not repeat its maximal proof.
The index-one sine-drift case is not covered by this declaration.
This is a short-block input to A. A. Mogul'skii, “Small deviations in the sample
function space”, Theorem 4, §5 (1974), DOI:10.1137/1119081; it is not the
complete continuous-time functional limit theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

/-- Scalar uncentered stable attraction supplies uniformly small probabilities
of a short initial-block excursion, away from stable index one. -/
theorem exists_eventually_shortBlock_bound_of_attraction
    {α : ℝ} {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization : ℕ → ℝ}
    (hlimit : IsAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hα₂ : α < 2) (hα₁ : α ≠ 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (iidSequenceLaw ν) (blockPrefixExceedance 0 ⌊δ * n⌋₊ (ε * normalization n)) ≤
        ENNReal.ofReal η := by
  have hα₀ := hlimit.alpha_pos
  obtain ⟨d, hd, _, _, _, scale, hnorm, _, hratio, hprob, hstable, hattract⟩ :=
    hDOA.exists_source_stable_norming hlimit hα₂
  let := hprob
  let k : ℝ := d ^ (1 / α)
  have hk : 0 < k := Real.rpow_pos_of_pos hd _
  let θ : ℝ := ε * (k / 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let C : ℝ := (2 - α) / α + 1 + 8 / θ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D : ℝ := if α < 1 then truncationBiasConstant α 1 else discardedTailBiasConstant α 1
  have hD : 0 ≤ D := by
    dsimp [D, truncationBiasConstant, discardedTailBiasConstant]
    split_ifs with hlt
    · positivity
    · have hgt : 1 < α := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hα₁)
      positivity
  obtain ⟨δ₁, hδ₁, hsmallC⟩ := exists_pos_mul_lt hη C
  obtain ⟨δ₂, hδ₂, hsmallD⟩ := exists_pos_mul_lt (half_pos hθ) D
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδC : δ * C < η := by
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₂) hC).trans_lt hsmallC
  have hδD : δ * D < θ / 2 := by
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left (min_le_right δ₁ δ₂) hD).trans_lt hsmallD
  let length : ℕ → ℕ := fun n => ⌊δ * n⌋₊
  have hlength : ∀ᶠ n in atTop, 0 < length n := by
    have ht : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    exact Nat.floor_pos.mpr hn
  have hlengthRatio : ∀ᶠ n in atTop, (length n : ℝ) / n ≤ δ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hnR).mpr (Nat.floor_le (mul_nonneg hδ.le hnR.le))
  have htail := hDOA.isRegularlyVarying_twoSidedTail hlimit hα₀ hα₂
  have hblock : ∀ᶠ n in atTop,
      (iidSequenceLaw ν) (blockPrefixExceedance 0 (length n) (θ * scale n)) ≤
        ENNReal.ofReal (δ * C) := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hb := eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_lt_one
        hnorm hα₀ hlt htail (by norm_num : (0 : ℝ) < 1) hθ hδ
        (by simpa [D, hlt] using hδD) length hlength hlengthRatio
      simpa [C, show (4 : ℝ) * (1 + 1) = 8 by norm_num] using hb
    · have hint := integrable_id_of_twoSidedTail_regularlyVarying hgt htail
      have hmean := hattract.integral_eq_zero_of_index_gt_one hstable hnorm hgt hα₂
      have hb := eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_gt_one
        hnorm hα₀ hgt hα₂ htail (by norm_num : (0 : ℝ) < 1) hθ hδ
        (by simpa [D, not_lt_of_gt hgt] using hδD) hint hmean length hlength hlengthRatio
      simpa [C, show (4 : ℝ) * (1 + 1) = 8 by norm_num] using hb
  have hscaleRatio : ∀ᶠ n in atTop, k / 2 ≤ normalization n / scale n := by
    exact (hratio.eventually (Ioi_mem_nhds (show k / 2 < k by linarith))).mono
      (fun _ hn => hn.le)
  refine ⟨δ, hδ, ?_⟩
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
    (hb.trans (ENNReal.ofReal_le_ofReal hδC.le))

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

end
