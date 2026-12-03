/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.CadlagPath.OscillationBounds
public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.Partition.Range
import BranchProc.Topology.Cadlag.Skorokhod.Evaluation.Measurable

namespace BranchProc

/-!
# J₁ tightness from evaluation tightness and fixed-scale partitions

## Public declarations

- `BranchProc.MeasureTheory.isTightMeasureSet_range_of_evalTight_of_eventual_partitionBounds`:
  individually tight real càdlàg measures with tight families of every fixed-time image
  and eventual partition bounds at every fixed tolerance and probability
  budget form a J₁-tight family.

The compact-range estimate is proved using a finite grid finer than one
high-probability partition. Scale-dependent finite prefixes are handled by
`exists_uniform_oscillationPartitions_of_eventual_levelBounds`. Thus neither
compact containment nor simultaneous multiscale control is an extra premise.
This is the finite-observation form of Billingsley's compactness criterion,
*Convergence of Probability Measures*, Wiley, 1968, Chapter 3, §14,
Theorem 14.4, p. 119, https://ru.djvu.online/file/vaaIHv9IWlVeK.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.ENNReal _root_.Topology

namespace MeasureTheory
open _root_.MeasureTheory

/-- Fixed-time tightness and fixed-scale eventual partition estimates imply
actual J₁ tightness, including finite prefixes and countably many scales. -/
theorem isTightMeasureSet_range_of_evalTight_of_eventual_partitionBounds
    (μ : ℕ → Measure (CadlagPath unitInterval ℝ))
    (hsingle : ∀ n, IsTightMeasureSet {μ n})
    (heval : ∀ t : unitInterval,
      IsTightMeasureSet (Set.range fun n =>
        ((μ n).map (fun path => path t))))
    (hlevel : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
      ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop,
        μ n (Skorokhod.admitsOscillationPartition (E := ℝ) g ε)ᶜ ≤ η) :
    IsTightMeasureSet (Set.range fun n => μ n) := by
  apply isTightMeasureSet_range_of_eventually_compactRange_and_oscillationPartitions _ hsingle
  · intro η hη
    have hhalf : 0 < η / 2 := ENNReal.div_pos (ne_of_gt hη) (by norm_num)
    obtain ⟨g, hg, hlarge⟩ := hlevel 1 (by norm_num) (η / 2) hhalf
    obtain ⟨m, hm'⟩ := exists_nat_gt (max (1 / g) 0)
    have hmR : 0 < (m : ℝ) := (le_max_right _ _).trans_lt hm'
    have hm : 0 < m := by exact_mod_cast hmR
    have hgap : 1 / (m : ℝ) < g := by
      have hx : 1 / g < m := (le_max_left _ _).trans_lt hm'
      exact (div_lt_iff₀ hmR).2 (by nlinarith [(div_lt_iff₀ hg).1 hx])
    let grid (j : Fin (m + 1)) : unitInterval :=
      ⟨(j : ℝ) / m, div_nonneg (by positivity) hmR.le,
        (div_le_one hmR).2 (by exact_mod_cast j.is_le)⟩
    let b : ℝ≥0∞ := (η / 2) / (m + 1 : ℕ)
    have hb : 0 < b := ENNReal.div_pos (ne_of_gt hhalf) (by simp)
    have hK (j : Fin (m + 1)) : ∃ K : Set ℝ, IsCompact K ∧
        ∀ n, ((μ n).map (fun path => path (grid j)) : Measure ℝ) Kᶜ ≤ b := by
      obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (heval (grid j)) b hb
      exact ⟨K, hK, fun n => hmass _ ⟨n, rfl⟩⟩
    choose K hK hmass using hK
    obtain ⟨R, hR⟩ := (isCompact_iUnion hK).isBounded.exists_norm_le
    refine ⟨Icc (-(R + 1)) (R + 1), isCompact_Icc, ?_⟩
    filter_upwards [hlarge] with n hn
    let A := (Skorokhod.admitsOscillationPartition (E := ℝ) g 1)ᶜ
    let B (j : Fin (m + 1)) := {path : CadlagPath unitInterval ℝ | path (grid j) ∉ K j}
    have hcoord (j : Fin (m + 1)) : μ n (B j) ≤ b := by
      have hx := hmass j n
      rw [Measure.map_apply (Skorokhod.measurable_apply _)
        (hK j).measurableSet.compl] at hx
      exact hx
    have hsub : (CadlagPath.rangeIn (T := unitInterval) (Icc (-(R + 1)) (R + 1)))ᶜ ⊆ A ∪ ⋃ j, B j := by
      intro path hbad
      by_contra hnot
      have ha : path ∉ A := fun hv => hnot (Or.inl hv)
      have hcoord : ∀ j, path (grid j) ∈ K j := by
        intro j
        by_contra hj
        exact hnot (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
      have hpart : path ∈ Skorokhod.admitsOscillationPartition g 1 := not_not.mp ha
      obtain ⟨partition, hmesh, c, hc, hosc⟩ := hpart
      have hosc' : Skorokhod.OscillationBoundedOnPartition partition path 1 := by
        intro s t hs ht hi
        exact (hosc s t hs ht hi).trans hc.le
      have hnorm := hosc'.norm_le_of_uniformGrid partition path (by norm_num) m hm
        (hgap.trans hmesh) grid (fun _ => rfl)
        (fun j => hR _ (mem_iUnion.2 ⟨j, hcoord j⟩))
      apply hbad
      intro t
      exact abs_le.1 (by simpa only [Real.norm_eq_abs] using hnorm t)
    calc
      _ ≤ μ n (A ∪ ⋃ j, B j) := measure_mono hsub
      _ ≤ μ n A + ∑' j, μ n (B j) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
      _ ≤ η / 2 + ∑' _j : Fin (m + 1), b := add_le_add hn (tsum_le_tsum hcoord)
      _ = η := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, b]
        have hc : ((m + 1 : ℕ) : ℝ≥0∞) * (η / 2 / (m + 1 : ℕ)) = η / 2 := by
          rw [ENNReal.div_eq_inv_mul]
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        rw [hc, ENNReal.add_halves]
  · intro η hη
    obtain ⟨gap, tolerance, hg, ht, hconv, hbound⟩ :=
      exists_uniform_oscillationPartitions_of_eventual_levelBounds
        (fun n => μ n) hsingle hlevel hη
    exact ⟨gap, tolerance, hg, ht, hconv, Filter.Eventually.of_forall hbound⟩

end MeasureTheory

end
