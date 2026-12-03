/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BranchProc

/-!
# Parameters for the Lemma 3.2 partition proof

## Internal proof declarations

The definitions used by the internal equal-partition proof are:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.partitionTubeParameter`:
  $\alpha_{m,k}=(1-k/m)/(1+1/m)$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.partitionTubeWidth`:
  the widened width $(1+1/m)\Delta$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.smallDeviationBlockFactor`:
  $\lfloor un^v/(2d)\rfloor+1$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.smallDeviationBlockLength`:
  $n^2(\lfloor un^v/(2d)\rfloor+1)$.

The equal-partition parameters are the finite cover used in Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*,
Chapter 3, Lemma 3.2 and its following remark.
-/

section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube

open scoped _root_.NNReal

/-- Parameter of the `k`-th fixed corridor in an equal partition. -/
noncomputable def partitionTubeParameter (m : ℕ) (k : Fin m) : ℝ :=
  (1 - (k : ℝ) / m) / (1 + 1 / m)

/-- Width of the fixed corridor obtained by enlarging a tube by `1 + 1/m`. -/
noncomputable def partitionTubeWidth (m : ℕ) (width : ℝ) : ℝ :=
  (1 + 1 / m) * width

/-- Number of equal-length subblocks at width index `n` and remainder
coefficient `u`; the factor `1/2` leaves room for floor rounding. -/
noncomputable def smallDeviationBlockFactor (u v d : ℝ) (n : ℕ) : ℕ :=
  ⌊u * (n : ℝ) ^ v / (2 * d)⌋₊ + 1

/-- Length of an iterated equal-partition block at width index `n`. -/
noncomputable def smallDeviationBlockLength (u v d : ℝ) (n : ℕ) : ℕ :=
  n ^ 2 * smallDeviationBlockFactor u v d n

end ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube

end
