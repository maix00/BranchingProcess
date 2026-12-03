/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.Scaling.UnitInterval
public import BranchProc.Topology.ContinuousMap.Oscillation

namespace BranchProc

/-!
# Range-oscillation mass of a continuous process

## Public declarations

- `BranchProc.ProbabilityTheory.Process.Path.rangeOscillationMass` is the path-law mass
  $P(|B_s-B_t|\leq\varepsilon\text{ for all }s,t\in[0,1])$, represented as the image
  measure of the bundled continuous path under Mathlib's oscillation set.

The deterministic oscillation sets and measure-convergence bounds live in the
topology, measure, and convergence layers. This file connects a continuous
process to its path law.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.Process.Path

/-- The mass of the range-oscillation set under the continuous-path image of
an arbitrary real-valued process. -/
noncomputable def rangeOscillationMass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ}
    (hcontinuous : ∀ ω, Continuous (B · ω)) (width : ℝ) : ENNReal :=
  P.map (continuousunitIntervalPath B hcontinuous)
    (ContinuousMap.rangeOscillationSet width)

end ProbabilityTheory.Process.Path

end
