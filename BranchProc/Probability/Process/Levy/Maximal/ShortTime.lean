/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.MarginalLaws
public import BranchProc.Probability.Process.Levy.FiniteDimensional
public import BranchProc.Probability.Process.StationaryIncrements.Convergence
public import BranchProc.Probability.Process.IndepIncrements.Maximal.ShortTime
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Law.Excursions

namespace BranchProc

/-!
# Short continuous Lévy excursions from discrete block bounds

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.eventually_shortIncrement_bound_of_discreteMaximum`:
  a discrete maximum bound `Cδ` at threshold `εBₙ/2`, with `Bₙ→∞` and
  eventual positivity, implies a uniform physical-time increment bound
  `(C+1)δ` at threshold `εBₙ` for durations at most `δn`.

Only the existing Lévy assumptions and the explicit block/increment bounds
are used: there is no attraction, moment, stable-index or all-prefix
positivity assumption. The first proof separates integer and fractional
parts of a deterministic duration. The second invokes the moment-free
Ottaviani inequality, in R. M. Dudley, *Uniform Central Limit Theorems* (1999),
§1.3, 1.3.15, p. 17, DOI:10.1017/CBO9780511665622.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Integer block maxima and a vanishing fractional-time remainder control
all short deterministic increments uniformly over their starting times. -/
theorem eventually_shortIncrement_bound_of_discreteMaximum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {normalization : ℕ → ℝ}
    (hscaleTop : Tendsto normalization atTop atTop)
    (hscalePos : ∀ᶠ n : ℕ in atTop, 0 < normalization n)
    {ε δ C : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hblock : ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw (ν : Measure ℝ)
        (RandomWalk.blockPrefixExceedance 0 ⌊δ * n⌋₊ ((ε / 2) * normalization n)) ≤
        ENNReal.ofReal (C * δ)) :
    ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0, (d : ℝ) ≤ δ * n →
      P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
        ENNReal.ofReal ((C + 1) * δ) := by
  have hfactors := tendsto_inv_atTop_zero.comp hscaleTop
  have hgap := h.stationaryIncrements.eventually_uniform_measure_smul_increment_le
    h.ae_cadlag h.aemeasurable_eval 1 hfactors (half_pos hε)
    (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [hblock, hgap, hscalePos] with n hb hg hB
  have hinteger (i : ℕ) (hi : i ≤ ⌊δ * n⌋₊) :
      P {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ≤
        ENNReal.ofReal (C * δ) := by
    by_cases hi0 : i = 0
    · have heq : {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} =ᵐ[P] ∅ := by
        filter_upwards [h.ae_start_eq_zero] with ω hω
        simp [hi0, hω, not_le_of_gt (half_pos hε)]
      rw [measure_congr heq, measure_empty]
      exact bot_le
    · have hid : IdentDistrib (fun ω => X (i : ℝ≥0) ω)
          (fun path : ℕ → ℝ => ∑ k ∈ Finset.range i, path k) P
          (iidSequenceLaw (ν : Measure ℝ)) := by
        refine ⟨h.aemeasurable_eval _, (Finset.measurable_sum _
          (fun k _ => measurable_pi_apply k)).aemeasurable, ?_⟩
        simpa only [← hν] using h.map_eval_nat_eq_iidSum i (Nat.pos_of_ne_zero hi0)
      have hlaw := (hid.comp (show Measurable
        (fun x : ℝ => (normalization n)⁻¹ * x) by fun_prop)).measure_mem_eq
        (s := {x : ℝ | ε / 2 ≤ ‖x‖}) (measurableSet_le measurable_const measurable_id.norm)
      change P {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} =
        (iidSequenceLaw (ν : Measure ℝ))
          {path | ε / 2 ≤ ‖(normalization n)⁻¹ * (∑ k ∈ Finset.range i, path k)‖}
        at hlaw
      rw [hlaw]
      refine (measure_mono ?_).trans hb
      intro path hp
      change ε / 2 ≤ ‖(normalization n)⁻¹ * (∑ k ∈ Finset.range i, path k)‖ at hp
      have hlarge : ε / 2 * normalization n ≤ |∑ k ∈ Finset.range i, path k| := by
        apply (le_div_iff₀ hB).mp
        simpa only [Function.comp_def, norm_mul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hB, div_eq_mul_inv, mul_comm] using hp
      exact RandomWalk.blockPrefixExceedance_of_displacementDifference path
        (mul_pos (half_pos hε) hB) (Nat.zero_le i) (by simpa using hi)
        (by simpa [AdditivePath.displacement] using hlarge)
  have heval (d : ℝ≥0) (hd : (d : ℝ) ≤ δ * n) :
      P {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} ≤ ENNReal.ofReal ((C + 1) * δ) := by
    let i : ℕ := ⌊(d : ℝ)⌋₊
    have hi : i ≤ ⌊δ * n⌋₊ := Nat.floor_mono hd
    have hile : (i : ℝ≥0) ≤ d := by
      exact_mod_cast (Nat.floor_le d.2)
    let remainder : ℝ≥0 := d - (i : ℝ≥0)
    have hr : remainder ≤ 1 := by
      rw [show remainder = d - (i : ℝ≥0) from rfl, tsub_le_iff_right]
      have hh : (d : ℝ) ≤ 1 + (i : ℝ) := by
        dsimp [i]
        linarith [(Nat.lt_floor_add_one (d : ℝ)).le]
      exact_mod_cast hh
    have htime : (i : ℝ≥0) + remainder = d := add_tsub_cancel_of_le hile
    have hrem := hg (i : ℝ≥0) remainder hr
    rw [htime] at hrem
    have hsplit : {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} ⊆
        {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ∪
          {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω)‖} := by
      intro ω hω
      by_cases ha : ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖
      · exact Or.inl ha
      · apply Or.inr
        by_contra hc
        have heq : (normalization n)⁻¹ * X d ω =
            (normalization n)⁻¹ * X (i : ℝ≥0) ω +
              (normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω) := by ring
        have hn := norm_add_le ((normalization n)⁻¹ * X (i : ℝ≥0) ω)
          ((normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω))
        rw [← heq] at hn
        have hc' : ¬ ε / 2 ≤
            ‖(normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω)‖ := hc
        have hω' : ε ≤ ‖(normalization n)⁻¹ * X d ω‖ := hω
        linarith [lt_of_not_ge ha, lt_of_not_ge hc']
    calc
      _ ≤ P ({ω | ε / 2 ≤ ‖(normalization n)⁻¹ * X (i : ℝ≥0) ω‖} ∪
          {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * (X d ω - X (i : ℝ≥0) ω)‖}) :=
        measure_mono hsplit
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C * δ) + ENNReal.ofReal δ :=
        add_le_add (hinteger i hi) hrem
      _ = ENNReal.ofReal ((C + 1) * δ) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC hδ.le) hδ.le]
        congr 1
        ring
  intro s d hd
  have hid := (h.stationaryIncrements.identDistrib_increment_of_ae_start
    h.ae_start_eq_zero s d).comp
    (show Measurable (fun x : ℝ => (normalization n)⁻¹ * x) by fun_prop)
  have hlaw := hid.measure_mem_eq (s := {x : ℝ | ε ≤ ‖x‖})
    (measurableSet_le measurable_const measurable_id.norm)
  change P {ω | ε ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} =
    P {ω | ε ≤ ‖(normalization n)⁻¹ * X d ω‖} at hlaw
  rw [hlaw]
  exact heval d hd


end ProbabilityTheory.IsLevyProcess

end
