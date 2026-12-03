/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks
import LiteratureProofTest.Mallein2018Stable.MarkedBlocks

/-!
# Original-law global-cutoff blocks in Mallein's enriched-walk proof

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_returnBlocks_of_stableDomain`:
  actual scalar stable attraction supplies the path limit and open-window
  masses. Under the source clock `bₙ=⌊Aκₙ⌋`, its explicit normalization
  ratio and (2.5), the marked return product bounds every horizon.

This is a source-assumption/parameter regression for Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, (2.5), (2.7)–(2.8), using the general library theorems.
It no longer takes a functional limit or limiting window masses as inputs.
It is not an independent Prokhorov proof or the complete sharp rate of
Lemma 2.6. The raw scale ratio is explicit, α<2 is retained and the index-one
sine condition is not claimed to be an assumption of Mallein's theorem.
The canonical clock calculation, unrestricted α=1 drift and Gaussian case
remain separate obligations. Source normalization caveats are in the audit.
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
theorem globalCutoff_returnBlocks_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsStrictlyAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    {lower upper ε : ℝ} (hε : 0 < ε)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hwindows : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lower + 4 * ε < (((i : ℝ) - 1) * ε) ∧
        ((i : ℝ) + 1) * ε < upper - 4 * ε) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
        ∀ δ > 0, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r > r₀,
          ∀ A > 0, ∀ (scale κ : ℕ → ℝ), Tendsto κ atTop atTop →
          (∀ᶠ n in atTop, 0 < scale n) →
          Tendsto (fun n => B ⌊A * κ n⌋₊ / scale n) atTop (𝓝 r) →
          Tendsto (fun n => κ n * ν.real {z | (n : ℝ) ≤ z.2}) atTop (𝓝 0) →
          ∀ᶠ n in atTop, ∀ total : ℕ,
            ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
            ENNReal.ofReal (Real.exp
              ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * r ^ α) / 2) ^
                (total / ⌊A * κ n⌋₊ + 1) ≤ iidSequenceLaw ν
              (corridorEvent (lower * scale n) (upper * scale n) 0 n total x) := by
  obtain ⟨P, hP, C, hEscape, hblocks⟩ := exists_corridorBlockLowerBound_of_stableDomain
    ν hDOA hStable hα₂ hcenter hcdf hε hlower hupper hwindows
  refine ⟨P, hP, C, hEscape, ?_⟩
  intro δ hδ
  obtain ⟨r₀, hr₀, hreturn⟩ := hblocks δ hδ
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr A hA scale κ hκ hscale hratio htail
  have hlen : Tendsto (fun n => ⌊A * κ n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hκ.const_mul_atTop hA)
  have he := MarkedBlocks.tendsto_floorBlock_discardMass ν Prod.snd
    (hκ.eventually_ge_atTop 0) hA.le htail
  exact hreturn r hr scale (fun n => ⌊A * κ n⌋₊) hscale hlen hratio (fun n => n) he

end LiteratureProofTest.Mallein2018Stable.FunctionalBlocks

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_returnBlocks_of_stableDomain
