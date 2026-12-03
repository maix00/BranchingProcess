module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.PathLawLower

open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology

@[expose] public section

-- No mark/displacement independence or moment hypothesis is supplied.
-- This checks the target is the actual last-step endpoint in the same core.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (block : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (RandomWalk.normalizedStepBlockCadlagPathIcc scale block)
      atTop Z (fun _ => iidSequenceLaw (ν.map Prod.fst)) P)
    (hscale : ∀ᶠ n in atTop, 0 < scale n) (hlen : ∀ᶠ n in atTop, 0 < block n)
    {lower upper ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hbelow : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      ENNReal.ofReal p < P.map Z
        (Skorokhod.rangeInOpenIntervalEndsIn
          (lower + 4 * ε) (upper - 4 * ε)
          (((i : ℝ) - 1) * ε) (((i : ℝ) + 1) * ε)))
    (threshold : ℕ → ℝ)
    (he : Tendsto (fun n => (block n : ℝ) * ν.real {z | threshold n < z.2})
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
      ENNReal.ofReal (p / 2) ≤ iidSequenceLaw ν
        (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
          (threshold n) (block n) x
          (Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)))) :=
  eventually_returnBlockProbability_ge_of_pathLawLimit ν scale block Z hlimit
    hscale hlen hε hp hlower hupper hbelow threshold he

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_returnBlockProbability_ge_of_pathLawLimit
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_corridorProbability_ge_pow_of_pathLawLimit
