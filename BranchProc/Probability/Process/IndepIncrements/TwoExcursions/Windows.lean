/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.RightContinuous
public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.DoubleExcursion.Converse

namespace BranchProc

/-!
# Finite window covers for the continuous double-excursion criterion

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_not_hasDoubleExcursionBound_le_of_windowCover`:
  if `N` deterministic windows cover all intervals of duration less than `δ`,
  and each future maximum inside each window has probability at most `b` at
  threshold `a`, then the failure probability of the double-excursion bound
  at tolerance `2a` is at most `N*b²`.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_noOscillationPartition_le_of_windowCover`:
  with the same cover, `0<δ≤1`, `a>0`, and endpoint-failure probability at
  most `e`, the probability that no partition with mesh at least `δ/16` and
  cell oscillation at most `10a` exists is at most `N*b²+e`.

The paths take values in a normed additive commutative group with measurable
subtraction and open sets. Only coordinate a.e. measurability and independent
increments and a.e. right continuity are assumed for the interior bound;
the partition conclusion additionally uses càdlàg paths. Path maps themselves
need not be measurable.
The cover and endpoint bounds are explicit inputs to this distribution-free
assembly, not conclusions about tightness. If `b=Cδ` and `N≤K/δ`, the interior
error is at most `KC²δ`; the endpoint error remains separate. This implements
the local-to-global step in P. Billingsley, *Convergence of Probability Measures*,
Wiley, 1968, Chapter 3, §14, Theorem 14.4, p. 119,
https://ru.djvu.online/file/vaaIHv9IWlVeK, via the existing deterministic converse.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- A finite deterministic cover turns the continuous two-excursion product
bound into Billingsley's interior-modulus probability bound. -/
theorem measure_not_hasDoubleExcursionBound_le_of_windowCover
    {Ω E W : Type*} [MeasurableSpace Ω] [Fintype W]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} (path : Ω → unitInterval → E)
    (h : HasIndepIncrements (fun t ω => path ω t) P)
    (hmeas : ∀ t, AEMeasurable (fun ω => path ω t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (path ω))
    (left right : W → unitInterval) (horder : ∀ w, left w ≤ right w)
    {δ a : ℝ} {b : ℝ≥0∞}
    (hcover : ∀ s u : unitInterval, s ≤ u → dist s u < δ →
      ∃ w, left w ≤ s ∧ u ≤ right w)
    (hmax : ∀ w, ∀ t ∈ Icc (left w) (right w),
      P {ω | ∃ u ∈ Icc t (right w), a < ‖path ω u - path ω t‖} ≤ b) :
    P {ω | ¬ Skorokhod.HasDoubleExcursionBound (path ω) δ (2 * a)} ≤
      (Fintype.card W : ℝ≥0∞) * b ^ 2 := by
  classical
  let A (w : W) : Set Ω := {ω | ∃ i ∈ Icc (left w) (right w),
    ∃ j ∈ Icc (left w) (right w), ∃ k ∈ Icc (left w) (right w),
    ∃ v ∈ Icc (left w) (right w), i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
    2 * a < ‖path ω j - path ω i‖ ∧ 2 * a < ‖path ω v - path ω k‖}
  have hlocal (w : W) : P (A w) ≤ b ^ 2 := by
    simpa only [A, pow_two] using BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalTwoExcursions_le_mul (h := h) hmeas
      hright
      (left w) (right w) (horder w) (hmax w _ ⟨le_rfl, horder w⟩) (hmax w)
  have hsub : {ω | ¬ Skorokhod.HasDoubleExcursionBound (path ω) δ (2 * a)} ⊆
      ⋃ w, A w := by
    intro ω hbad
    simp only [Skorokhod.HasDoubleExcursionBound, not_forall, not_le] at hbad
    obtain ⟨s, t, u, hst, htu, _, hsu, i, j, k, v, hsi, hij, hjt, htk, hkv, hvu, hmin⟩ := hbad
    obtain ⟨w, hls, hur⟩ := hcover s u (hst.trans htu).le hsu
    have hlj := (hls.trans hsi).trans hij
    have hjr := ((hjt.trans htk).trans hkv).trans (hvu.trans hur)
    have hlk := hlj.trans (hjt.trans htk)
    have hkr := hkv.trans (hvu.trans hur)
    have h1 : 2 * a < ‖path ω j - path ω i‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using (lt_min_iff.1 hmin).1
    have h2 : 2 * a < ‖path ω v - path ω k‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using (lt_min_iff.1 hmin).2
    exact mem_iUnion.2 ⟨w, i, ⟨hls.trans hsi, hij.trans hjr⟩,
      j, ⟨hlj, hjr⟩, k, ⟨hlk, hkr⟩,
      v, ⟨hlk.trans hkv, hvu.trans hur⟩, hij, hjt.trans htk, hkv, h1, h2⟩
  calc
    _ ≤ P (⋃ w, A w) := measure_mono hsub
    _ ≤ ∑' w, P (A w) := measure_iUnion_le _
    _ ≤ ∑' _w : W, b ^ 2 := tsum_le_tsum hlocal
    _ = (Fintype.card W : ℝ≥0∞) * b ^ 2 := by simp

/-- Adding the endpoint error and invoking the existing deterministic converse
gives an explicit oscillation-partition failure bound. -/
theorem measure_noOscillationPartition_le_of_windowCover
    {Ω E W : Type*} [MeasurableSpace Ω] [Fintype W]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} (path : Ω → CadlagPath unitInterval E)
    (h : HasIndepIncrements (fun t ω => path ω t) P)
    (hmeas : ∀ t, AEMeasurable (fun ω => path ω t) P)
    (left right : W → unitInterval) (horder : ∀ w, left w ≤ right w)
    {δ a : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 0 < a) {b e : ℝ≥0∞}
    (hcover : ∀ s u : unitInterval, s ≤ u → dist s u < δ →
      ∃ w, left w ≤ s ∧ u ≤ right w)
    (hmax : ∀ w, ∀ t ∈ Icc (left w) (right w),
      P {ω | ∃ u ∈ Icc t (right w), a < ‖path ω u - path ω t‖} ≤ b)
    (hend : P {ω | ¬ Skorokhod.HasEndpointOscillationBound (path ω) δ (2 * a)} ≤ e) :
    P {ω | ¬ ∃ partition : Skorokhod.OscillationPartition,
      δ / 16 ≤ partition.mesh ∧
      Skorokhod.OscillationBoundedOnPartition partition (path ω) (10 * a)} ≤
        (Fintype.card W : ℝ≥0∞) * b ^ 2 + e := by
  have hsub : {ω | ¬ ∃ partition : Skorokhod.OscillationPartition,
      δ / 16 ≤ partition.mesh ∧
      Skorokhod.OscillationBoundedOnPartition partition (path ω) (10 * a)} ⊆
      {ω | ¬ Skorokhod.HasDoubleExcursionBound (path ω) δ (2 * a)} ∪
      {ω | ¬ Skorokhod.HasEndpointOscillationBound (path ω) δ (2 * a)} := by
    intro ω hbad
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨partition, hmesh, hosc⟩ := hn.1.exists_oscillation_partition
      hn.2 hδ hδ₁ (by positivity)
    exact hbad ⟨partition, hmesh, by convert hosc using 1; ring⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (BranchProc.ProbabilityTheory.HasIndepIncrements.measure_not_hasDoubleExcursionBound_le_of_windowCover (h := h)
      (fun ω => path ω) hmeas
      (Filter.Eventually.of_forall fun ω => (path ω).isCadlag_toFun.isRightContinuous)
      left right horder hcover hmax) hend))

end ProbabilityTheory.HasIndepIncrements

end
