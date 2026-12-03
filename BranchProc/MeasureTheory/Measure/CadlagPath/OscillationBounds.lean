/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.CadlagPath.Tightness
public import BranchProc.Topology.Cadlag.Skorokhod.Compactness.Basic

namespace BranchProc

/-!
# Summable oscillation bounds with scale-dependent cutoffs

## Public declarations

- `BranchProc.MeasureTheory.exists_uniform_oscillationPartitions_of_eventual_levelBounds`:
  individually tight real càdlàg path laws and eventual partition bounds at
  every fixed tolerance and probability budget give one sequence of positive
  gaps and vanishing tolerances whose simultaneous failure probability is
  uniformly bounded over all laws.

The eventual cutoff may depend on both the tolerance and the probability
budget. Each finite prefix is absorbed using its own compact set and the
existing uniform partition theorem for compact families. No exchange of an
infinite intersection with an eventual quantifier is made. This is the
summable-level construction for Billingsley's Skorokhod compactness criterion,
*Convergence of Probability Measures*, Wiley, 1968, Chapter 3, §14,
Theorem 14.4, p. 119, https://ru.djvu.online/file/vaaIHv9IWlVeK.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.ENNReal _root_.Topology

namespace MeasureTheory
open _root_.MeasureTheory

/-- Scale-dependent eventual partition bounds become simultaneous uniform
bounds by shrinking each scale to absorb its own finite prefix. -/
theorem exists_uniform_oscillationPartitions_of_eventual_levelBounds
    (μ : ℕ → Measure (CadlagPath unitInterval ℝ))
    (hsingle : ∀ n, IsTightMeasureSet {μ n})
    (hlevel : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
      ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop,
        μ n (Skorokhod.admitsOscillationPartition (E := ℝ) g ε)ᶜ ≤ η)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ gap tolerance : ℕ → ℝ,
      (∀ m, 0 < gap m) ∧ (∀ m, 0 < tolerance m) ∧
      Tendsto tolerance atTop (𝓝 0) ∧ ∀ n,
        μ n (Skorokhod.admitsOscillationPartitionSequence
          (E := ℝ) gap tolerance)ᶜ ≤ η := by
  classical
  let tolerance : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  let budget : ℕ → ℝ≥0∞ := fun m => (η / 2) * (2⁻¹ : ℝ≥0∞) ^ m
  have ht (m : ℕ) : 0 < tolerance m := by dsimp [tolerance]; positivity
  have hb (m : ℕ) : 0 < budget m := by
    apply ENNReal.mul_pos_iff.2
    exact ⟨ENNReal.div_pos_iff.mpr ⟨ne_of_gt hη, by norm_num⟩,
      ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _⟩
  have hsum : ∑' m : ℕ, budget m = η := by
    simp only [budget, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [ENNReal.div_eq_inv_mul]
    calc
      2⁻¹ * η * 2 = η * (2⁻¹ * 2) := by ac_rfl
      _ = η := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hone (m : ℕ) : ∃ g : ℝ, 0 < g ∧ ∀ n,
      μ n (Skorokhod.admitsOscillationPartition (E := ℝ) g (tolerance m))ᶜ ≤ budget m := by
    obtain ⟨g, hg, hevent⟩ := hlevel (tolerance m) (ht m) (budget m) (hb m)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    have hpref := isTightMeasureSet_image_Iio_of_singletons μ hsingle N
    obtain ⟨K, hK, hmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hpref (budget m) (hb m)
    obtain ⟨g', hg', hcover⟩ :=
      Skorokhod.exists_uniform_admitsOscillationPartition_of_isCompact_of_pos hK (ht m)
    refine ⟨min g g', lt_min hg hg', ?_⟩
    intro n
    by_cases hn : n < N
    · refine (measure_mono ?_).trans (hmass (μ n) ⟨n, hn, rfl⟩)
      intro path hnot hmem
      obtain ⟨partition, hmesh, b, hb', hosc⟩ := hcover path hmem
      exact hnot ⟨partition, lt_of_le_of_lt (min_le_right _ _) hmesh, b, hb', hosc⟩
    · refine (measure_mono ?_).trans (hN n (Nat.le_of_not_gt hn))
      intro path hnot hmem
      obtain ⟨partition, hmesh, b, hb', hosc⟩ := hmem
      exact hnot ⟨partition, lt_of_le_of_lt (min_le_left _ _) hmesh, b, hb', hosc⟩
  choose gap hgap hbound using hone
  refine ⟨gap, tolerance, hgap, ht, ?_, ?_⟩
  · simpa only [tolerance] using tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    calc
      _ ≤ μ n (⋃ m : ℕ, (Skorokhod.admitsOscillationPartition
          (E := ℝ) (gap m) (tolerance m))ᶜ) := by
            apply measure_mono
            intro path hpath
            simpa only [Skorokhod.admitsOscillationPartitionSequence,
              mem_compl_iff, mem_iInter, not_forall, mem_iUnion] using hpath
      _ ≤ ∑' m : ℕ, μ n (Skorokhod.admitsOscillationPartition
          (E := ℝ) (gap m) (tolerance m))ᶜ := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, budget m := tsum_le_tsum (fun m => hbound m n)
      _ = η := hsum

end MeasureTheory

end
