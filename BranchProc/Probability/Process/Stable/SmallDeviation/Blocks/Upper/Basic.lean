/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Probability.Bounds
public import BranchProc.Probability.Process.Stable.Levy
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Probability.Independence
import BranchProc.Probability.Process.Stable.FiniteDimensional
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Probability.Stationarity

namespace BranchProc

/-!
# Uniform-block upper bound for stable processes

## Public declarations

For a stable process and `blocks` equal subintervals, the public inequalities
control the width-`w` unit-time tube by the product of identical block
probabilities, hence by a `blocks`-th power. The horizon form states
$P(T_1(w))\le P(T_{1/N}(w))^N$. These are the rational-coordinate
finite-block upper estimates used by the stable small-deviation rate proof.


Independence of translated blocks gives the finite product formula. Equality
of their laws turns that product into the power in the Mogulskii upper bound.

* `IsStableLevyProcess.measure_rationalTube_le_pow_uniformBlocks` states
  `P(path on [0,1] lies in the width tube) ≤
  P(first uniform block lies in the width tube) ^ blocks`.
* `IsStableLevyProcess.measure_rationalHorizonTube_le_pow_shortHorizon`
  states `P(tube on horizon 1) ≤ P(tube on horizon 1 / blocks) ^ blocks`;
  this is the rational-coordinate form of Mogulskii's equation (23).
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

/-- The original stable-process block upper inequality follows directly from
independent increments and equality of translated-block laws. -/
theorem IsStableLevyProcess.measure_rationalTube_le_pow_uniformBlocks
    {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} {μ : Measure ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsStableLevyProcess α μ X P) (blocks : ℕ) (hblocks : 0 < blocks)
    (width : ℝ) :
    P ((fun ω q => X (RationalCoordinate.toNNReal q) ω) ⁻¹'
        Skorokhod.rationalCoordinateOscillationTube width) ≤
      (P (rationalUniformBlockTubeEvent X width hblocks ⟨0, hblocks⟩)) ^ blocks := by
  let Xq : ↑RationalCoordinate.UnitInterval → Ω → ℝ :=
    fun q ω => X (RationalCoordinate.toNNReal q) ω
  have hindep : iIndepFun (rationalUniformBlockProcess Xq hblocks) P := by
    convert BranchProc.ProbabilityTheory.HasIndepIncrements.iIndepFun_rationalUniformBlocks (h := h.increments.indepIncrements)
      (fun t => h.increments.aemeasurable_eval t) blocks hblocks using 1
    funext j ω q
    simp [Xq, rationalUniformBlockProcess, rationalTubeBlockIncrement,
      rationalUniformBlockProcessFromTime, rationalUniformBlockAbsoluteTime]
  exact ProbabilityTheory.measure_rationalTube_le_pow_of_iIndep_uniformBlocks
    P Xq hblocks width hindep (fun j =>
      BranchProc.ProbabilityTheory.HasIndepIncrements.rationalUniformBlockProcess_identDistrib (h := h.increments.indepIncrements)
        h.toIsLevyProcess.stationaryIncrements blocks hblocks j ⟨0, hblocks⟩)

/-- Rational-coordinate counterpart of Lemma 2(c), equation (23): a full
unit-time range tube is bounded by a power of the short-block tube. The
statement is on càdlàg path sets and uses `X(0,c) J₁`; that bridge is
separate. This corresponds to Lemma 2(c), equation (23), of A. A. Mogul'skii,
“Small deviations in the sample function space,” *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755–765; English translation, “Small Deviations in
a Space of Trajectories,” *Theory of Probability and Its Applications* 19(4)
(1975), 726–736, DOI 10.1137/1119081. -/
theorem IsStableLevyProcess.measure_rationalHorizonTube_le_pow_shortHorizon
    {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} {μ : Measure ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsStableLevyProcess α μ X P) (blocks : ℕ) (hblocks : 0 < blocks)
    (width : ℝ) :
    P (rationalHorizonTubeEvent X 1 width) ≤
      (P (rationalHorizonTubeEvent X
        (rationalUniformBlockBoundary blocks 1 hblocks) width)) ^ blocks := by
  have hone : rationalHorizonTubeEvent X 1 width =
      (fun ω q => X (RationalCoordinate.toNNReal q) ω) ⁻¹'
        Skorokhod.rationalCoordinateOscillationTube width := by
    ext ω
    change (fun q => X (1 * RationalCoordinate.toNNReal q) ω) ∈
      Skorokhod.rationalCoordinateOscillationTube width ↔
      (fun q => X (RationalCoordinate.toNNReal q) ω) ∈
        Skorokhod.rationalCoordinateOscillationTube width
    simp
  rw [hone, ← rationalUniformBlockTubeEvent_zero_eq_horizon X width hblocks]
  exact h.measure_rationalTube_le_pow_uniformBlocks blocks hblocks width

end ProbabilityTheory
