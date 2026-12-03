/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.Representation.Cadlag
public import BranchProc.Probability.Process.Levy.PathLaw.UnitInterval
public import BranchProc.Probability.Process.Stable.FiniteDimensional
public import BranchProc.Probability.Process.Stable.Levy
public import BranchProc.Probability.Process.Stable.PathLaw.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Scaling

namespace BranchProc

/-!
# Unit-interval path law of a stable Lévy process

The public declarations are:

- `BranchProc.ProbabilityTheory.IsStableLevyProcess.unitIntervalPathLaw`: the canonical
  law of the process path on $[0,1]$ in càdlàg Skorokhod space.
- `BranchProc.ProbabilityTheory.IsStableLevyProcess.isStableClockProcessLaw_unitIntervalPathLaw`:
  this canonical path law has the corresponding stable clock-process law.
- `BranchProc.ProbabilityTheory.IsStableClockProcessLaw.spatialScale`: scaling paths by
  $q>0$ pushes the increment law forward by $x\mapsto qx$.

An actual stable Lévy process on nonnegative time induces its canonical
càdlàg path law on `[0,1]`. This adapter constructs that law from the process
itself by specializing `IsLevyProcess.unitIntervalPathLaw` at horizon $1$,
so the stable and general Lévy interfaces use the same path realization.
## Public declarations

- `IsStableLevyProcess.unitIntervalPathLaw` is the law of the stable Lévy
  process restricted to $[0,1]$ as a càdlàg Skorokhod path.
- `isStableClockProcessLaw_unitIntervalPathLaw` proves that this law has the
  stable clock-increment property with $c(t)=t$.
- `IsStableClockProcessLaw.spatialScale` identifies the pushforward of path
  scaling $f\mapsto qf$ with the corresponding increment law scaled by $q>0$.

-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The canonical unit-interval path law induced by an actual stable Lévy
process, using its almost-everywhere measurable coordinates. -/
noncomputable def IsStableLevyProcess.unitIntervalPathLaw
    {α : ℝ} {μ : Measure ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStableLevyProcess α μ X Q) :
    ProbabilityMeasure (CadlagPath unitInterval ℝ) :=
  (hX.toIsLevyProcess).unitIntervalPathLaw 1

/-- The restriction of a stable Lévy process to `[0,1]`, represented in
Skorokhod space by the canonical rational-coordinate path map, has the
corresponding stable clock-process law. -/
theorem IsStableLevyProcess.isStableClockProcessLaw_unitIntervalPathLaw
    {α : ℝ} {μ : Measure ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStableLevyProcess α μ X Q) :
    IsStableClockProcessLaw α μ unitInterval.clock hX.unitIntervalPathLaw := by
  let pathProcess : unitInterval → Ω → ℝ :=
    fun t ω => X (unitInterval.toNNReal t) ω
  let coordinates : ∀ t, AEMeasurable (pathProcess t) Q := by
    intro t
    exact hX.increments.aemeasurable_eval (unitInterval.toNNReal t)
  let pathLaw : Measure (CadlagPath unitInterval ℝ) := hX.unitIntervalPathLaw
  have htime : Monotone unitInterval.toNNReal := fun _ _ h => h
  have htimeBot : unitInterval.toNNReal ⊥ = 0 := by
    apply NNReal.coe_injective
    rfl
  have hincrements := hX.increments.comp_time
    unitInterval.toNNReal htime htimeBot
  have hclockEq :
      (fun t : unitInterval =>
        ((unitInterval.toNNReal t : ℝ≥0) : ℝ)) = unitInterval.clock := by
    funext t
    rfl
  have hincrements' : HasStableClockIncrements α μ unitInterval.clock
      pathProcess Q := by
    simpa only [pathProcess, hclockEq] using hincrements
  have hcadlag : ∀ᵐ ω ∂Q,
      IsCadlag (fun t : unitInterval => pathProcess t ω) := by
    filter_upwards [hX.ae_cadlag] with ω hω
    exact BranchProc.IsCadlag.comp_monotone_continuous (hf := hω) htime unitInterval.toNNReal_continuous
  have hpath := Process.Path.Cadlag.hasLaw_pathMap pathProcess coordinates
  have hpathEval : ∀ t,
      (fun ω => Process.Path.Cadlag.pathMap pathProcess ω t) =ᵐ[Q]
        pathProcess t := by
    intro t
    exact Process.Path.Cadlag.pathMap_ae_eval_eq pathProcess hcadlag t
  have hstable := hincrements'.law_of_pathMap_ae hpath
    (fun t => Skorokhod.measurable_apply t) hpathEval
  simpa [pathLaw, IsStableLevyProcess.unitIntervalPathLaw,
    IsLevyProcess.unitIntervalPathLaw, pathProcess] using hstable

set_option linter.style.haveILetI false in
/-- Spatially scaling a stable unit-interval path law pushes its increment
law forward by the same factor. -/
theorem IsStableClockProcessLaw.spatialScale
    {α : ℝ} {μ : Measure ℝ} {P : Measure (CadlagPath unitInterval ℝ)}
    [IsProbabilityMeasure P]
    (h : IsStableClockProcessLaw α μ unitInterval.clock P)
    (q : ℝ) (hq : 0 < q) :
    IsStableClockProcessLaw α (μ.map fun x => q * x) unitInterval.clock
      (P.map (Skorokhod.scalePath q)) := by
  change HasStableClockIncrements α μ unitInterval.clock cadlagPathProcess P at h
  let X : unitInterval → CadlagPath unitInterval ℝ → ℝ := fun t f => q * f t
  let Q : Measure (CadlagPath unitInterval ℝ) :=
    P.map (Skorokhod.scalePath q)
  have hcontScale : Continuous (fun f : CadlagPath unitInterval ℝ =>
      Skorokhod.scalePath q f) := by
    have hp : Continuous (fun f : CadlagPath unitInterval ℝ => (q, f)) := by
      fun_prop
    exact Skorokhod.continuous_scalePath.comp hp
  letI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hcontScale.aemeasurable).2 inferInstance
  have hscaled : HasStableClockIncrements α (μ.map fun x => q * x)
      unitInterval.clock X P := by
    simpa [X, cadlagPathProcess] using h.map_spaceScale_measure q hq
  have hpathMapEq (f : CadlagPath unitInterval ℝ) :
      Process.Path.Cadlag.pathMap X f = Skorokhod.scalePath q f := by
    let p : CadlagPath unitInterval ℝ :=
      ⟨fun t => q * f t, f.isCadlag_toFun.const_smul q⟩
    have hcoords :
        (fun r : RationalCoordinate.UnitInterval =>
          X (RationalCoordinate.toUnitInterval r) f) =
        MeasureTheory.CadlagPath.denseEvaluation
          RationalCoordinate.toUnitInterval p := by
      funext r
      rfl
    have hmap : Process.Path.Cadlag.pathMap X f = p := by
      change Function.extend
        (MeasureTheory.CadlagPath.denseEvaluation
          RationalCoordinate.toUnitInterval)
        id (fun _ => Skorokhod.ofContinuousMap
          (ContinuousMap.const unitInterval 0))
        (fun r : RationalCoordinate.UnitInterval =>
          X (RationalCoordinate.toUnitInterval r) f) = p
      rw [hcoords]
      exact Skorokhod.measurableEmbedding_rationalEvaluation.injective.extend_apply
        _ _ _
    rw [hmap]
    rfl
  have hpath : HasLaw (Process.Path.Cadlag.pathMap X) Q P := by
    have hmap : HasLaw (Skorokhod.scalePath q) Q P :=
      hasLaw_map hcontScale.aemeasurable
    exact hmap.congr (ae_of_all _ fun f => hpathMapEq f)
  have hcadlag : ∀ᵐ f ∂P, IsCadlag (fun t => X t f) := by
    filter_upwards with f
    exact f.isCadlag_toFun.const_smul q
  have heval : ∀ t,
      Measurable (fun f : CadlagPath unitInterval ℝ => f t) := by
    intro t
    exact Skorokhod.measurable_apply t
  have hpathEval : ∀ t,
      (fun f => Process.Path.Cadlag.pathMap X f t) =ᵐ[P] X t := by
    intro t
    exact Process.Path.Cadlag.pathMap_ae_eval_eq X hcadlag t
  have hresult := hscaled.law_of_pathMap_ae hpath heval hpathEval
  simpa [Q] using hresult

end ProbabilityTheory

end
