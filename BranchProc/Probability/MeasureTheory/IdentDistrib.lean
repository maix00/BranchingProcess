/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Group.MinMax

namespace BranchProc

/-!
# Integrable differences of identically distributed variables

## Public declarations

* `BranchProc.ProbabilityTheory.IdentDistrib.integral_sub_eq_zero_of_integrable_sub`:
  on a finite measure space, equally distributed real variables `f,g` satisfy
  `E[f-g]=0` whenever `f-g` is integrable. The variables themselves need not
  be integrable, and no independence is required.

The proof clips both variables at the same deterministic levels and applies
native dominated convergence with dominator `|f-g|`. This is the truncation
step needed when comparing stationary random-walk maxima whose means may
be infinite. It is independent of random walks and stationarity constructions.
-/

@[expose] public section
namespace ProbabilityTheory.IdentDistrib
open _root_.ProbabilityTheory _root_.ProbabilityTheory.IdentDistrib
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

/-- Equal marginal laws force an integrable difference to have mean zero,
without requiring finite means of either marginal. -/
theorem integral_sub_eq_zero_of_integrable_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : Ω → ℝ} (h : IdentDistrib f g P P) (hi : Integrable (fun ω => f ω - g ω) P) :
    (∫ ω, f ω - g ω ∂P) = 0 := by
  let clip (n : ℕ) (x : ℝ) := max (-(n : ℝ)) (min (n : ℝ) x)
  have hc (n : ℕ) : Measurable (clip n) := by dsimp [clip]; fun_prop
  have hb (n : ℕ) (x : ℝ) : |clip n x| ≤ n := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) (min_le_left _ _)⟩
  have hd (n : ℕ) (x y : ℝ) : |clip n x - clip n y| ≤ |x-y| := by
    have h₁ := abs_max_sub_max_le_max (-(n : ℝ)) (min (n : ℝ) x)
      (-(n : ℝ)) (min (n : ℝ) y)
    have h₂ := abs_min_sub_min_le_max (n : ℝ) x (n : ℝ) y
    have hm : |min (n : ℝ) x - min (n : ℝ) y| ≤ |x-y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x-y))] using h₂
    have hx : |clip n x - clip n y| ≤ |min (n : ℝ) x - min (n : ℝ) y| := by
      simpa only [clip, sub_self, abs_zero,
        max_eq_right (abs_nonneg (min (n : ℝ) x - min (n : ℝ) y))] using h₁
    exact hx.trans hm
  have hfi (n : ℕ) : Integrable (fun ω => clip n (f ω)) P :=
    (integrable_const (n : ℝ)).mono' ((hc n).comp_aemeasurable h.aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb n (f ω))
  have hgi (n : ℕ) : Integrable (fun ω => clip n (g ω)) P :=
    (integrable_const (n : ℝ)).mono' ((hc n).comp_aemeasurable h.aemeasurable_snd).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb n (g ω))
  have hz (n : ℕ) : (∫ ω, clip n (f ω) - clip n (g ω) ∂P) = 0 := by
    rw [integral_sub (hfi n) (hgi n)]
    have he : (∫ ω, clip n (f ω) ∂P) = ∫ ω, clip n (g ω) ∂P := by
      simpa only [Function.comp_def] using (h.comp (hc n)).integral_eq
    rw [he, sub_self]
  have ht (x : ℝ) : ∀ᶠ n : ℕ in atTop, clip n x = x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    have hn₁ : -(n : ℝ) ≤ x := (abs_le.mp hn).1
    have hn₂ : x ≤ n := (le_abs_self x).trans hn
    simp only [clip, min_eq_right hn₂, max_eq_right hn₁]
  have hconv := tendsto_integral_of_dominated_convergence
    (F := fun n ω => clip n (f ω) - clip n (g ω)) (f := fun ω => f ω-g ω)
    (fun ω => |f ω - g ω|)
    (fun n => ((hfi n).sub (hgi n)).aestronglyMeasurable) hi.abs
    (fun n => ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hd n (f ω) (g ω))
    (ae_of_all _ fun ω => tendsto_const_nhds.congr' (by
      filter_upwards [ht (f ω), ht (g ω)] with n hf hg
      rw [hf,hg]))
  simp_rw [hz] at hconv
  exact (tendsto_nhds_unique tendsto_const_nhds hconv).symm

end ProbabilityTheory.IdentDistrib
