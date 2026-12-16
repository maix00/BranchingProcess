/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.CountConcentration
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths

/-!
# Concentration of the actual marked path count in an independent forest

## Public declarations

* `measure_sum_markedPathCount_le_exponential_mean`: Apply the root bound to actual marked path counts under their canonical state-tree laws.
* `measure_sum_markedPathCount_le_of_exponential_moment_bounds`: For actual marked counts, direct extended-real moment bounds imply P(S ≤ m exp(ab)/2) ≤ 4 exp(ac)/m.

Combine the canonical marked path count law and the independent-root concentration estimate without enlarging the second moment hypothesis.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
open BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess

/-- The source forest bound uses the actual state-tree marked path count
at each root, with its established additive law and moment estimates. -/
theorem measure_sum_markedPathCount_le_exponential_mean
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (A : Finset Root) (hA : 0 < A.card) (n : ℕ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (mean second : ℝ≥0∞) (hmeanTop : mean ≠ ∞) (hsecondTop : second ≠ ∞)
    (hfirst : (∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) = mean)
    (hsecond : (∫⁻ t, (State.markedPathCount 0
      (relativeSpinalWeight (ι := ι) realPotential) n F t)^2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤ second)
    (a b c : ℝ) (hmean : Real.exp (a*b) ≤ mean.toReal)
    (hsecondExp : second.toReal ≤ Real.exp (a*(2*b+c))) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {field | (∑ r ∈ A, State.markedPathCount 0
        (relativeSpinalWeight (ι := ι) realPotential) n F
        (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
        ENNReal.ofReal ((A.card : ℝ) * Real.exp (a*b) / 2)} ≤
      ENNReal.ofReal (4 * Real.exp (a*c) / (A.card : ℝ)) := by
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F
  let T := stateTree (α := ι) (fun (x : ℝ) (e : E) => x+φ e) 0
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      n hF).mono (State.treeFiltration.le n) le_rfl
  have hT : Measurable T :=
    (stateTree_measurable (fun (x : ℝ) (e : E) => x+φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  have hmap : (offspringFieldLaw μ).map T = State.treeKernel (offspringKernel φ μ) (some 0) :=
    map_stateTree_law φ μ 0
  refine RootIndexed.measure_sum_root_count_le_exponential_mean μ A hA
    (fun field => C (T field)) (hC.comp hT) mean second hmeanTop hsecondTop ?_ ?_
    a b c hmean hsecondExp
  · rw [← lintegral_map hC hT, hmap]
    exact hfirst
  · rw [← lintegral_map (hC.pow_const 2) hT, hmap]
    exact hsecond

/-- Exponential lower-tail control directly from the two extended-real moment bounds. -/
theorem measure_sum_markedPathCount_le_of_exponential_moment_bounds
    {Root ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (A : Finset Root) (hA : 0 < A.card) (n : ℕ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (a b c : ℝ)
    (hfirst : ENNReal.ofReal (Real.exp (a*b)) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t
        ∂State.treeKernel (offspringKernel φ μ) (some 0))
    (hsecond : (∫⁻ t, (State.markedPathCount 0
      (relativeSpinalWeight (ι := ι) realPotential) n F t)^2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
        ENNReal.ofReal (Real.exp (a*(2*b+c)))) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {field | (∑ r ∈ A, State.markedPathCount 0
        (relativeSpinalWeight (ι := ι) realPotential) n F
        (stateTree (fun (x : ℝ) e => x+φ e) 0 (field r))) ≤
        ENNReal.ofReal ((A.card : ℝ) * Real.exp (a*b) / 2)} ≤
      ENNReal.ofReal (4 * Real.exp (a*c) / (A.card : ℝ)) := by
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F
  let ν := State.treeKernel (offspringKernel φ μ) (some (0:ℝ))
  let mean := ∫⁻ t, C t ∂ν
  let second := ENNReal.ofReal (Real.exp (a*(2*b+c)))
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      n hF).mono (State.treeFiltration.le n) le_rfl
  have hbound : ∀ t, C t ≤ 1 + (C t)^2 := by
    intro t
    by_cases h : C t ≤ 1
    · exact h.trans (le_add_right le_rfl)
    · have h' : 1 ≤ C t := le_of_not_ge h
      rw [pow_two]
      calc
        C t = C t * 1 := by simp
        _ ≤ C t * C t := mul_le_mul' le_rfl h'
        _ ≤ 1 + C t * C t := le_add_left le_rfl
  have hmeanTop : mean ≠ ∞ := by
    have hm : mean ≤ ∫⁻ t, 1 + (C t)^2 ∂ν := lintegral_mono hbound
    rw [lintegral_add_left measurable_const, lintegral_const] at hm
    simp only [one_mul] at hm
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsecond⟩) hm
  apply measure_sum_markedPathCount_le_exponential_mean φ μ A hA n hF mean second
    hmeanTop ENNReal.ofReal_ne_top rfl hsecond a b c
  · have hm := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hmeanTop).2 hfirst
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hm
  · simp [second, ENNReal.toReal_ofReal (Real.exp_nonneg _)]


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
