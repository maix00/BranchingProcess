/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.Basic
public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.Path.TerminalLeft
public import BranchProc.Topology.Order.UnitInterval.Rational

namespace BranchProc

/-!
# Measurability of the terminal left-limit modification

The left-limit functional and the path transformation that replaces the
terminal value by that left limit are Borel measurable for the Skorokhod
`J₁` path-space structure.

## Public declarations

- `BranchProc.MeasureTheory.CadlagPath.measurableSet_terminalLeftPathSpace`: the
  terminal-left domain `D₀` is Borel.
- The functional $f\mapsto f(1-)$ and the terminal modification that takes
  value $f(t)$ at each $t<1$ and $f(1-)$ at $t=1$ are Borel measurable.
-/

@[expose] public section

open _root_.Filter
open _root_.BranchProc.Skorokhod
open scoped _root_.Topology

namespace MeasureTheory.CadlagPath
open _root_.MeasureTheory

/-- The terminal left-limit functional is Borel measurable on Skorokhod path
space. It is the pointwise limit of evaluations along rational times increasing
to `1`. -/
theorem measurable_terminalLeftValue :
    Measurable
      (fun path : CadlagPath unitInterval ℝ =>
        Function.leftLim (fun s : unitInterval => path s) ⊤) := by
  let time := RationalCoordinate.toUnitInterval
  have htimeMono : Monotone time := by
    intro s t hst
    change ((s : ℚ) : ℝ) ≤ ((t : ℚ) : ℝ)
    exact_mod_cast hst
  have hbotTop : (⊥ : unitInterval) < ⊤ := by
    norm_num [unitInterval]
  obtain ⟨u, _, hu, hulim⟩ :=
    RationalCoordinate.denseRange_toUnitInterval.exists_seq_strictMono_tendsto_of_lt
      htimeMono hbotTop
  have hwithin : Tendsto (fun n => time (u n)) atTop (𝓝[<] (⊤ : unitInterval)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hulim, Filter.Eventually.of_forall fun n => (hu n).2⟩
  have hlimit : Tendsto
      (fun n (path : CadlagPath unitInterval ℝ) => path (time (u n))) atTop
      (𝓝 fun path : CadlagPath unitInterval ℝ =>
        Function.leftLim (fun s : unitInterval => path s) ⊤) := by
    rw [tendsto_pi_nhds]
    intro path
    exact (path.isCadlag_toFun.tendsto_nhdsLT_leftLim ⊤).comp hwithin
  exact measurable_of_tendsto_metrizable
    (fun n => Skorokhod.measurable_apply (time (u n))) hlimit

/-- The terminal left-limit transformation is Borel measurable for the
Skorokhod `J₁` path-space structure. The proof checks the rational-coordinate
embedding: coordinates before `1` are unchanged, and the endpoint coordinate
is the measurable left-limit functional. -/
theorem measurable_terminalLeftPath :
    Measurable (terminalLeftPath :
      CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ) := by
  let evaluation := MeasureTheory.CadlagPath.denseEvaluation RationalCoordinate.toUnitInterval
  have hevaluation : MeasurableEmbedding
      (evaluation : CadlagPath unitInterval ℝ →
        RationalCoordinate.UnitInterval → ℝ) :=
    Skorokhod.measurableEmbedding_rationalEvaluation
  have hleft : Measurable (fun path : CadlagPath unitInterval ℝ =>
      Function.leftLim (fun s : unitInterval => path s) ⊤) :=
    measurable_terminalLeftValue
  have hcoordinates : Measurable
      (evaluation ∘ terminalLeftPath : CadlagPath unitInterval ℝ →
        RationalCoordinate.UnitInterval → ℝ) := by
    rw [measurable_pi_iff]
    intro q
    change Measurable (fun path : CadlagPath unitInterval ℝ =>
      terminalLeftPath path (RationalCoordinate.toUnitInterval q))
    by_cases hq : RationalCoordinate.toUnitInterval q = ⊤
    · have heq : (fun path : CadlagPath unitInterval ℝ =>
          terminalLeftPath path (RationalCoordinate.toUnitInterval q)) = fun path =>
          Function.leftLim (fun s : unitInterval => path s) ⊤ := by
        funext path
        simp [terminalLeftPath, hq]
      rw [heq]
      exact hleft
    · have heq : (fun path : CadlagPath unitInterval ℝ =>
          terminalLeftPath path (RationalCoordinate.toUnitInterval q)) =
            fun path => path (RationalCoordinate.toUnitInterval q) := by
        funext path
        simp [terminalLeftPath, hq]
      rw [heq]
      exact Skorokhod.measurable_apply (RationalCoordinate.toUnitInterval q)
  exact hevaluation.measurable_comp_iff.mp hcoordinates

/-- The terminal-left endpoint convention defines a Borel subset of path space. -/
theorem measurableSet_terminalLeftPathSpace :
    MeasurableSet (terminalLeftPathSpace (E := ℝ)) := by
  exact measurableSet_eq_fun (Skorokhod.measurable_apply ⊤) measurable_terminalLeftValue

end MeasureTheory.CadlagPath

end
