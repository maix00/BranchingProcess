/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

/-!
# Original-law global-cutoff blocks in Mallein's enriched-walk proof

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_clockBlocks_of_stableDomain`:
  actual scalar stable attraction supplies the path limit and open-window
  masses. The source clock constant, block-normalization ratio and local loss are
  derived from scalar attraction and (2.5); the product bounds every horizon.

This is a source-assumption/parameter regression for Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, (2.5), (2.7)–(2.8), using the general library theorems.
It no longer takes a functional limit or limiting window masses as inputs.
It is not an independent Prokhorov proof or the complete sharp rate of
Lemma 2.6. The actual raw time constant is retained, α<2 is explicit and
the index-one sine condition is not claimed to follow from the source.
The sharp full-time rate, unrestricted α=1 drift and Gaussian case remain
separate obligations. Source normalization caveats are in the audit.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.FunctionalBlocks
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology

/-- Global n is unchanged on each shorter block; the path law and the stable
window lower masses are derived from actual scalar attraction. -/
theorem globalCutoff_clockBlocks_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    {lower upper ε : ℝ} (hε : 0 < ε)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hwindows : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lower + 4 * ε < (((i : ℝ) - 1) * ε) ∧
        ((i : ℝ) + 1) * ε < upper - 4 * ε) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ δ > 0, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A > A₀,
            ∀ scale : ℕ → ℝ, Tendsto scale atTop atTop →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | (n : ℝ) ≤ z.2}) atTop (𝓝 0) →
            ∀ᶠ n in atTop, ∀ total : ℕ,
              ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
              ENNReal.ofReal (Real.exp
                ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * (d * A)) / 2) ^
                  (total / ⌊A * stableScaleTime α (ν.map Prod.fst) (scale n)⌋₊ + 1) ≤
                iidSequenceLaw ν
                  (corridorEvent (lower * scale n) (upper * scale n) 0 n total x) := by
  obtain ⟨d, hd, htime, P, hP, C, hEscape, hblocks⟩ :=
    exists_corridorClockBlockLowerBound_of_stableDomain
      ν hDOA hStable hα₂ hcenter hcdf hε hlower hupper hwindows
  refine ⟨d, hd, htime, P, hP, C, hEscape, ?_⟩
  intro δ hδ
  obtain ⟨A₀, hA₀, hreturn⟩ := hblocks δ hδ
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA scale hscale htail
  have hκ := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hStable.alpha_pos hStable.alpha_le_two
    (hDOA.isSlowlyVarying_stableSlowVariation hStable hStable.alpha_pos hα₂)).comp hscale
  have he : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
      ν.real {z | (n : ℝ) < z.2}) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ htail
    · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn measureReal_nonneg
    · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (fun z (hz : (n : ℝ) < z.2) => hz.le)) hn
  exact hreturn A hA scale (fun n => n) hscale he

end LiteratureProofTest.Mallein2018Stable.FunctionalBlocks

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_clockBlocks_of_stableDomain
