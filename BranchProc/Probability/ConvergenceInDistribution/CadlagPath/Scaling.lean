/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.ConvergenceInDistribution.DeterministicParameter
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Separable
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Scaling

namespace BranchProc

/-!
# Weak convergence with a moving spatial scale

## Public declarations

- `BranchProc.MeasureTheory.ProbabilityMeasure.tendsto_map_scalePath`: if `μᵢ⇒μ`
  and `cᵢ→c`, the laws of `cᵢ f` converge to the law of `c f`.

No positivity, moment, probability-boundary or process assumption is needed.
The proof is the existing corridor-transfer calculation, moved without a
parallel implementation and using Mathlib's product/continuous-mapping API.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology

namespace MeasureTheory.ProbabilityMeasure
open _root_.MeasureTheory _root_.MeasureTheory.ProbabilityMeasure

variable {ι : Type*} {l : Filter ι}
  {μs : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ)}
  {μ : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
  {scales : ι → ℝ} {scale : ℝ}

theorem tendsto_map_scalePath
    (hμ : Tendsto μs l (nhds μ)) (hc : Tendsto scales l (nhds scale)) :
    Tendsto (fun i => (μs i).map (scalePath (scales i))) l
      (nhds (μ.map (scalePath scale))) := by
  let g : CadlagPath unitInterval ℝ × ℝ → CadlagPath unitInterval ℝ :=
    fun p => scalePath p.2 p.1
  have hg : Continuous g := continuous_scalePath.comp continuous_swap
  have h := tendsto_map_prod_dirac_of_tendsto μs μ hμ scales scale hc g hg
  have heq (ν : ProbabilityMeasure (CadlagPath unitInterval ℝ)) (c : ℝ) :
      (ν.prod (diracProba c)).map g = ν.map (scalePath c) := by
    apply Subtype.ext
    change ((ν : Measure _).prod (Measure.dirac c)).map g =
      (ν : Measure _).map (scalePath c)
    rw [Measure.prod_dirac, Measure.map_map hg.measurable
      (show Measurable (fun x : CadlagPath unitInterval ℝ => (x, c)) from
        measurable_id.prodMk measurable_const)]
    rfl
  simpa only [heq] using h


end MeasureTheory.ProbabilityMeasure

end
