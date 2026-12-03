/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Law.Excursions
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Core
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Range

namespace BranchProc

/-!
# Range bounds for random-walk step paths

The range condition itself belongs to the general càdlàg path layer. This
adapter identifies a range exit for a normalized random-walk step path with
an excursion among its finitely many partial sums, and transfers the event to
the corresponding path law.

## Public declarations

* `normalizedStepCadlagPathIcc_mem_rangeIn_closedInterval_iff_partialSumBounds`
  identifies path containment in `[-radius, radius]` with the bounds
  `|(scale n)⁻¹ * S_k| ≤ radius` for every grid partial sum `S_k`.
* `not_mem_rangeIn_closedInterval_subset_blockPrefixExceedance` turns an exit
  from that interval into a prefix event with threshold `radius * scale n`.
* `measure_normalizedStepPathLaw_rangeIn_closedInterval_compl_le_of_blockPrefixExceedance`
  transfers an increment-law bound on that prefix event to the probability
  that the normalized step-path law exits the interval.

Writing \(X_n(t)=c_n^{-1}S_{\lfloor nt\rfloor}\), the deterministic identity
is \(X_n([0,1])\subseteq[-r,r]\) iff
\(|c_n^{-1}S_k|\le r\) for every \(0\le k\le n\).
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory

/-- A normalized step path stays in a symmetric closed interval exactly when
all the partial sums through its terminal time do. This is the deterministic
finite-grid characterization underlying the range-exit probability bound. -/
theorem normalizedStepCadlagPathIcc_mem_rangeIn_closedInterval_iff_partialSumBounds
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {radius : ℝ} (increment : ℕ → ℝ) :
    normalizedStepCadlagPathIcc scale n increment ∈
        CadlagPath.rangeIn (T := unitInterval) (Set.Icc (-radius) radius) ↔
      ∀ k : Fin (n + 1),
        |(scale n)⁻¹ * AdditivePath.displacement k.val increment| ≤ radius := by
  constructor
  · intro hpath k
    change ∀ t : unitInterval,
      normalizedStepCadlagPathIcc scale n increment t ∈ Set.Icc (-radius) radius at hpath
    have hk : k.val ≤ n := by omega
    let t : unitInterval := ⟨(k.val : ℝ) / n, by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        exact_mod_cast hk⟩
    have hvalue := hpath t
    change -radius ≤ normalizedStepPath scale n increment ((k.val : ℝ) / n) ∧
      normalizedStepPath scale n increment ((k.val : ℝ) / n) ≤ radius at hvalue
    rw [normalizedStepPath_grid scale hn increment] at hvalue
    exact abs_le.mpr hvalue
  · intro hpartial t
    let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hk : k ≤ n := by
      apply Nat.floor_le_of_le
      calc
        (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
        _ = n := by ring
    let j : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hvalue := hpartial j
    rw [Set.mem_Icc]
    simpa [normalizedStepCadlagPathIcc_apply, normalizedStepPath, j, k] using
      abs_le.mp hvalue

/-- If a normalized step path leaves a symmetric closed interval, one of its
nonempty partial sums reaches the corresponding unnormalized threshold. -/
theorem not_mem_rangeIn_closedInterval_subset_blockPrefixExceedance
    (scale : ℕ → ℝ) {n : ℕ}
    {radius : ℝ} (hradius : 0 < radius) (hscale : 0 < scale n)
    (increment : ℕ → ℝ) :
    (normalizedStepCadlagPathIcc scale n increment ∉
      CadlagPath.rangeIn (T := unitInterval) (Set.Icc (-radius) radius)) →
      increment ∈ blockPrefixExceedance 0 n (radius * scale n) := by
  intro hnot
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    apply hnot
    change ∀ t : unitInterval,
      normalizedStepCadlagPathIcc scale 0 increment t ∈ Set.Icc (-radius) radius
    intro t
    rw [normalizedStepCadlagPathIcc_apply]
    simp [normalizedStepPath, AdditivePath.displacement_zero, hradius.le]
  have hpartialNotAll : ¬ ∀ k : Fin (n + 1),
      |(scale n)⁻¹ * AdditivePath.displacement k.val increment| ≤ radius := by
    intro hpartial
    exact hnot <|
      (normalizedStepCadlagPathIcc_mem_rangeIn_closedInterval_iff_partialSumBounds
        scale hn (radius := radius) increment).2 hpartial
  obtain ⟨k, hk⟩ := not_forall.mp hpartialNotAll
  have hvalue : radius <
      |(scale n)⁻¹ * AdditivePath.displacement k.val increment| := not_le.mp hk
  have hk0 : k.val ≠ 0 := by
    intro hk0
    have hzero : AdditivePath.displacement k.val increment = 0 := by
      simp [hk0, AdditivePath.displacement]
    rw [hzero] at hvalue
    simp at hvalue
    linarith
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
  have hraw : radius * scale n < |AdditivePath.displacement k.val increment| := by
    have hmul : radius < (scale n)⁻¹ *
        |AdditivePath.displacement k.val increment| := by
      simpa [abs_mul, abs_of_pos (inv_pos.mpr hscale)] using hvalue
    calc
      radius * scale n <
          ((scale n)⁻¹ * |AdditivePath.displacement k.val increment|) * scale n :=
        mul_lt_mul_of_pos_right hmul hscale
      _ = |AdditivePath.displacement k.val increment| := by
        field_simp
  let j : Fin n := ⟨k.val - 1, by omega⟩
  have hj : j.val + 1 = k.val := by
    dsimp [j]
    omega
  refine ⟨j, ?_⟩
  rw [hj, AdditivePath.blockSum_eq_displacement_natAdd]
  simpa using hraw.le

/-- The law of a normalized step path assigns to a range-exit event no more
mass than the probability of the corresponding partial-sum excursion. -/
theorem measure_normalizedStepPathLaw_rangeIn_closedInterval_compl_le_of_blockPrefixExceedance
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (n : ℕ)
    {radius : ℝ} (hradius : 0 < radius) (hscale : 0 < scale n)
    (bound : ENNReal)
    (hbound : (iidSequenceLaw ν)
      (blockPrefixExceedance 0 n (radius * scale n)) ≤ bound) :
    normalizedStepPathLaw ν scale n
        (CadlagPath.rangeIn (T := unitInterval) (Set.Icc (-radius) radius))ᶜ ≤ bound := by
  have hmeas : MeasurableSet
      (CadlagPath.rangeIn (T := unitInterval) (Set.Icc (-radius) radius)) :=
    Skorokhod.measurableSet_rangeIn isClosed_Icc
  have hsubset :
      normalizedStepCadlagPathIcc scale n ⁻¹'
          (CadlagPath.rangeIn (T := unitInterval) (Set.Icc (-radius) radius))ᶜ ⊆
        blockPrefixExceedance 0 n (radius * scale n) := by
    intro increment hexit
    exact not_mem_rangeIn_closedInterval_subset_blockPrefixExceedance
      scale hradius hscale increment hexit
  rw [normalizedStepPathLaw, Measure.map_apply]
  · exact (measure_mono hsubset).trans
      (by simpa [iidSequenceLaw] using hbound)
  · exact measurable_normalizedStepCadlagPathIcc scale n
  · exact hmeas.compl

end ProbabilityTheory.RandomWalk

end
