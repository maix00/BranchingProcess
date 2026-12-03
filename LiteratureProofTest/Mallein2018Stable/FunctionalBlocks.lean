/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.PathLawLower
import LiteratureProofTest.Mallein2018Stable.MarkedBlocks

/-!
# Global-cutoff blocks in Mallein's enriched-walk proof

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_returnBlocks_of_pathLawLimit`:
  under the actual source clock `bₙ=⌊Aκₙ⌋`, (2.5) and a functional block
  limit with strict open return-window masses imply the marked corridor
  bound `(p/2)^(⌊H/bₙ⌋+1)` uniformly over initial return-core states and H.

This checks the parameter/endpoint/global-cutoff connection in Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, (2.5), (2.7)–(2.8), using the general library theorems.
It is a source-parameter regression, not an independent proof of Theorem 2.4
or the complete sharp rate in Lemma 2.6. The independent recovered local
proofs and the exact source hash are in `MarkedBlocks.lean` and its manifest.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.FunctionalBlocks
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology

/-- Source (2.5) keeps the n-th global cutoff on every local block, while
Portmanteau and the existing return kernel include the true block endpoint. -/
theorem globalCutoff_returnBlocks_of_pathLawLimit
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale κ : ℕ → ℝ) {A : ℝ} (hA : 0 < A)
    (hκ : Tendsto κ atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (RandomWalk.normalizedStepBlockCadlagPathIcc scale (fun n => ⌊A * κ n⌋₊))
      atTop Z (fun _ => iidSequenceLaw (ν.map Prod.fst)) P)
    (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (htail : Tendsto (fun n => κ n * ν.real {z | (n : ℝ) ≤ z.2}) atTop (𝓝 0))
    {lower upper ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hbelow : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      ENNReal.ofReal p < P.map Z
        (Skorokhod.rangeInOpenIntervalEndsIn
          (lower + 4 * ε) (upper - 4 * ε)
          (((i : ℝ) - 1) * ε) (((i : ℝ) + 1) * ε))) :
    ∀ᶠ n in atTop, ∀ total : ℕ,
      ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
      ENNReal.ofReal (p / 2) ^ (total / ⌊A * κ n⌋₊ + 1) ≤ iidSequenceLaw ν
        (corridorEvent (lower * scale n) (upper * scale n) 0 n total x) := by
  have hlen : ∀ᶠ n in atTop, 0 < ⌊A * κ n⌋₊ := by
    filter_upwards [hκ.eventually_ge_atTop (1 / A)] with n hn
    apply Nat.floor_pos.mpr
    have h := (div_le_iff₀ hA).mp hn
    nlinarith
  have he := MarkedBlocks.tendsto_floorBlock_discardMass ν Prod.snd
    (hκ.eventually_ge_atTop 0) hA.le htail
  exact eventually_corridorProbability_ge_pow_of_pathLawLimit ν scale
    (fun n => ⌊A * κ n⌋₊) Z hlimit hscale hlen hε hp hlower hupper hbelow
    (fun n => n) he

end LiteratureProofTest.Mallein2018Stable.FunctionalBlocks

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_returnBlocks_of_pathLawLimit
