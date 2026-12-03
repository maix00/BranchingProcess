/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.UniformReturn
public import BranchProc.Probability.Process.IndepIncrements.Corridor.Concatenation

namespace BranchProc

/-!
# Source-process endpoint comparison with negligible steering cost

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_endpoint_comparison`: source
  scalar stable attraction gives slow terminal times `mₙ=o(n)`, positive
  probabilities `pₙ` with `κ(xₙ)/n log pₙ→0`, `κ(xₙ)/n→0`, and one finite constant `N>0`.
  For every real horizon `T>mₙ`,
  `pₙ P(corridor to T−mₙ, ±r xₙ) ≤ N P(return to T, ±(1+ε)xₙ,
  ((l−ε)xₙ,(u+ε)xₙ))`. The same bound holds for all such horizons.

This is the finite endpoint cover in A. A. Mogul'skii, “Small deviations in
the sample function space”, Lemma 1(II), reused in Theorem 4, §5,
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, *Theory of Probability and Its Applications* 19(4)
(1975), 726--736, DOI:10.1137/1119081. Source slow steering replaces exact
stable scaling; independence is used only at a deterministic cut. Overlapping
endpoint bins contribute a finite cardinality, not an independence assumption.
This probability comparison is not yet the prescribed-horizon endpoint log
rate, nor the uniform-start or finite-partition assembly.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory Skorokhod _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- A slow terminal steering block gives one finite-window comparison valid
at every real horizon longer than that block. Its full-horizon logarithmic cost is
zero; no source exact-scaling identity or extra moment is used. -/
theorem exists_slow_endpoint_comparison
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {w δ l u innerLower innerUpper : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hwidth : w + δ ≤ 1)
    (hl : -w < innerLower) (hlu : innerLower < innerUpper) (hu : innerUpper ≤ w)
    (hterminalLower : l + δ ≤ innerLower) (hterminalUpper : innerUpper ≤ u - δ)
    {r ε : ℝ} (hr : 0 < r) (hrw : r < w) (hε : 0 < ε) :
    ∃ time : ℕ → ℕ, Tendsto time atTop atTop ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))
        atTop (nhds 0) ∧
      ∃ p : ℕ → ℝ≥0∞, (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
        Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
          Real.log (p n).toReal) atTop (nhds 0) ∧
        ∃ N : ℕ, 0 < N ∧ ∀ᶠ n : ℕ in atTop, ∀ total : ℝ≥0, (time n : ℝ≥0) < total →
          p n * P (fullSegmentCorridorEvent X 0 (total - (time n : ℝ≥0)) (-r * scale n) (r * scale n)) ≤
            (N : ℝ≥0∞) * P (fullSegmentCorridorReturnEvent X 0 total
              (-(1 + ε) * scale n) ((1 + ε) * scale n)
              ((l - ε) * scale n) ((u + ε) * scale n)) := by
  obtain ⟨C, hC, hRange, time, htop, hsmallTime, hκtime, htimePos, p, hp, _, hzero, hbound⟩ :=
    h.exists_slow_uniformReturn_log_lower ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf hw hδ hwidth hl hlu hu hterminalLower hterminalUpper
  obtain ⟨N, hN, hNbound⟩ :=
    BranchProc.ProbabilityTheory.HasIndepIncrements.exists_card_mul_return_bound_of_uniform_continuation (h := h.indepIncrements)
      h.stationaryIncrements (fun t => h.aemeasurable_eval t) h.ae_cadlag
      hr.le (by linarith) hε
  have hκsmall : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))
      atTop (nhds 0) := by
    have hh := hsmallTime.mul hκtime
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [htimePos] with n hn
    have ht : (time n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [ht]
  refine ⟨time, htop, hsmallTime, hκsmall, p, hp, hzero, N, hN, ?_⟩
  filter_upwards [hbound, htimePos, hscale.eventually_gt_atTop 0] with n hn ht hx total htotal
  have hb := hNbound (scale n) hx (total - (time n : ℝ≥0)) (time n : ℝ≥0)
    (tsub_pos_iff_lt.2 htotal) (by exact_mod_cast ht) l u (p n)
    (fun z hz => hn z (by constructor <;> linarith [hz.1, hz.2]))
  simpa only [tsub_add_cancel_of_le htotal.le] using hb

end ProbabilityTheory.IsLevyProcess

end
