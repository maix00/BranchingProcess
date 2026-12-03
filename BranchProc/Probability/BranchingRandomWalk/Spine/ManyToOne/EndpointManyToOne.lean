/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Probability.Process.RandomWalk.Kernel.Endpoint

namespace BranchProc

/-!
# Endpoint form of the iterated many-to-one identity

This file isolates the analytic induction behind the endpoint version of the
many-to-one formula.  A branching transition sums over every surviving slot;
the corresponding spine transition integrates against the tilted potential
law.  The one-generation identities imply equality of their iterates.

The later tree theorem identifies the recursive branching transition with the
actual generation of the pre-sampled branching field.

For measurable `d : Mark → Position`, measurable
`potential : Position → ℝ`, and measurable `f : ℝ → [0,∞]`, let
`φ = potential.comp d hd` be the observed potential and assume its boundary
normalization under the step law `μ`.  The weighted endpoint recursion gives,
for every generation `n`,

\[
\operatorname{weightedBranchingEndpointIterate}(\varphi,\mu,n,f)
=\operatorname{endpointIterate}
  (\operatorname{tiltedPotentialLaw}(\varphi,-1,\mu),n,f).
\]

The corresponding unweighted recursion is

\[
\operatorname{branchingEndpointIterate}(\varphi,\mu,n,f)
=\operatorname{exponentialEndpointIterate}
  (\operatorname{tiltedPotentialLaw}(\varphi,-1,\mu),n,f).
\]

## Public declarations

- `weightedBranchingEndpointOperator` and `branchingEndpointOperator`:
  define the one-step weighted and unweighted branching endpoint operators.
- `weightedBranchingEndpointOperator_eq_tilted` and
  `branchingEndpointOperator_eq_untilted`: identify them with the generic
  endpoint operators of the tilted increment law.
- `weightedBranchingEndpointIterate` and `branchingEndpointIterate`: define
  the iterated branching operators.
- `weightedEndpointManyToOne` and `endpointManyToOne`: for every nonnegative
  endpoint test $f$, identify the $n$-generation exponentially weighted
  branching sum with `RandomWalk.endpointIterate`, and the unweighted
  branching sum with `RandomWalk.exponentialEndpointIterate` under the tilted
  increment law.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk

/-- One exponentially weighted branching generation, viewed from position
`x`. -/
noncomputable def weightedBranchingEndpointOperator {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (f : ℝ → ENNReal) (x : ℝ) : ENNReal :=
  ∫⁻ ξ, ∑' i : ι, realizedPotentialWeight φ (-1) ξ i *
    f (x + ξ.potentialValue' φ i) ∂μ

/-- One unweighted branching generation, viewed from position `x`. -/
noncomputable def branchingEndpointOperator {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    (f : ℝ → ENNReal) (x : ℝ) : ENNReal :=
  ∫⁻ ξ, ∑' i : ι,
    survivingPotentialTest φ (fun y => f (x + y)) ξ i ∂μ

/-- The weighted branching transition is exactly the tilted spine
transition. -/
theorem weightedBranchingEndpointOperator_eq_tilted {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    {f : ℝ → ENNReal} (hf : Measurable f) :
    weightedBranchingEndpointOperator φ μ f =
      endpointOperator (tiltedPotentialLaw φ (-1) μ) f := by
  funext x
  symm
  exact lintegral_tiltedPotentialLaw φ (-1) μ
    (fun y => f (x + y)) (by fun_prop)

/-- The unweighted branching transition is the reciprocal-weight spine
transition. -/
theorem branchingEndpointOperator_eq_untilted {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X))
    {f : ℝ → ENNReal} (hf : Measurable f) :
    branchingEndpointOperator φ μ f =
      exponentialEndpointOperator (tiltedPotentialLaw φ (-1) μ) f := by
  funext x
  symm
  simpa [exponentialEndpointOperator, branchingEndpointOperator] using
    (lintegral_tiltedPotentialLaw_cancel φ (-1) μ
      (fun y => f (x + y)) (by fun_prop))

/-- Recursive `n`-step weighted branching endpoint functional. -/
noncomputable def weightedBranchingEndpointIterate {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X)) :
    ℕ → (ℝ → ENNReal) → ℝ → ENNReal
  | 0, f => f
  | n + 1, f => weightedBranchingEndpointOperator φ μ
      (weightedBranchingEndpointIterate φ μ n f)

/-- Recursive `n`-step unweighted branching endpoint functional. -/
noncomputable def branchingEndpointIterate {ι X : Type*}
    [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Combinatorics.Branching.Step ι X)) :
    ℕ → (ℝ → ENNReal) → ℝ → ENNReal
  | 0, f => f
  | n + 1, f => branchingEndpointOperator φ μ
      (branchingEndpointIterate φ μ n f)

/-- Weighted endpoint recursion when raw edge marks are first interpreted in
an abstract position space and then observed through a real potential. -/
theorem weightedEndpointManyToOne
    {ι Mark Position : Type*} [Countable ι]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    (d : Mark → Position) (hd : Measurable d)
    (potential : Potential Position)
    (μ : Measure (Combinatorics.Branching.Step ι Mark))
    (hboundary : HasBoundaryNormalization (potential.comp d hd) μ)
    {f : ℝ → ENNReal} (hf : Measurable f) :
    ∀ n, weightedBranchingEndpointIterate (potential.comp d hd) μ n f =
      endpointIterate
        (tiltedPotentialLaw (potential.comp d hd) (-1) μ) n f
  | 0 => rfl
  | n + 1 => by
      let φ := potential.comp d hd
      let _ : IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ) :=
        tiltedPotentialLaw_isProbability φ μ hboundary
      rw [weightedBranchingEndpointIterate, endpointIterate,
        weightedEndpointManyToOne d hd potential μ hboundary hf n]
      exact weightedBranchingEndpointOperator_eq_tilted φ μ
        (measurable_endpointIterate _ hf n)

/-- Unweighted endpoint recursion with separate raw marks, positions, and
real-valued potential. -/
theorem endpointManyToOne
    {ι Mark Position : Type*} [Countable ι]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    (d : Mark → Position) (hd : Measurable d)
    (potential : Potential Position)
    (μ : Measure (Combinatorics.Branching.Step ι Mark))
    (hboundary : HasBoundaryNormalization (potential.comp d hd) μ)
    {f : ℝ → ENNReal} (hf : Measurable f) :
    ∀ n, branchingEndpointIterate (potential.comp d hd) μ n f =
      exponentialEndpointIterate
        (tiltedPotentialLaw (potential.comp d hd) (-1) μ) n f
  | 0 => rfl
  | n + 1 => by
      let φ := potential.comp d hd
      let _ : IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ) :=
        tiltedPotentialLaw_isProbability φ μ hboundary
      rw [branchingEndpointIterate, exponentialEndpointIterate,
        endpointManyToOne d hd potential μ hboundary hf n]
      exact branchingEndpointOperator_eq_untilted φ μ
        (measurable_exponentialEndpointIterate _ hf n)

end ProbabilityTheory.BranchingRandomWalk.Spine
