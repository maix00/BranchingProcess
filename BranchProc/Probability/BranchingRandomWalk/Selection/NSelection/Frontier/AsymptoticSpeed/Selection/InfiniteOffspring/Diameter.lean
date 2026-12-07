/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.Monotone
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter.Lemmas.Split
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter.Lemmas.Blocks
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter.Lemmas.LogarithmicTime

/-!
# Uniform diameter tail for the selected population

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_infiniteOffspringRun_diameter_tail_bound`:
  for a nonempty sibling-closed supercritical offspring law with
  E Σ exp(−X_i)=1 and E[X_0²]<∞, there is C>0 such that, for N≥2,
  y≥1 and n≥C(log N+log y),
  P(∃i,j:X_n(i)−X_n(j)≥y)≤C(N(log N+log y)/y)².
  The bound is uniform over every deterministic initial cloud. No stable-law,
  centering, finite offspring-count or cross-moment assumption is required.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3, pp.13–14, reflected to left selection.
The proof retains bounded-family growth followed by displacement-cost control;
the growth estimate uses the reciprocal count contraction in `Growth`.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open scoped _root_.ENNReal
open _root_.BranchProc.Combinatorics.Branching

/-- Mallein's quantitative selected-population diameter bound (Lemma 4.3,
arXiv:1503.03762v2), uniformly in the initial cloud, with left selection.
Sibling closure supplies the distinguished first and second children; their
marks need not already be ordered. -/
theorem exists_infiniteOffspringRun_diameter_tail_bound
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1)
    (hsibling : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hsquare : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ initial : Fin N → ℝ,
      ∀ y : ℝ, 1 ≤ y → ∀ n : ℕ,
      C*(Real.log (N : ℝ)+Real.log y) ≤ (n : ℝ) →
      generationEnvironmentLaw μ N {ω | ∃ i j,
        y ≤ measurableRepairedInfiniteOffspringRun n (initial,ω) i -
          measurableRepairedInfiniteOffspringRun n (initial,ω) j} ≤
        ENNReal.ofReal (C*((N : ℝ)*(Real.log (N : ℝ)+Real.log y)/y)^2) := by
  have hfirst : ∀ᵐ ξ ∂μ, survive ξ 0 := by
    have hne := (mem_ae_iff_prob_eq_one nonemptySupport_measurable).mpr hnonempty
    filter_upwards [hsibling,hne] with ξ hξ hneξ
    obtain ⟨i,hi⟩ := hneξ
    exact hξ.survive_of_le (Nat.zero_le i) hi
  obtain ⟨R,hR⟩ := exists_positive_slot_one_cutoff μ hsibling hsuper
  obtain ⟨C,hC,hchoose⟩ := exists_diameter_logarithmic_block (R : ℝ)
    (∫ ξ, (value' ξ 0)^2 ∂μ) (μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ (R : ℝ)})
    (integral_nonneg fun _ => sq_nonneg _) hR measureReal_le_one
  refine ⟨C,hC,?_⟩
  intro N hN initial y hy n hn
  obtain ⟨k,hk,hbound⟩ := hchoose N hN y hy
  have hkn : k ≤ n := by exact_mod_cast hk.trans hn
  have hblock := measure_repaired_run_diameter_block_le hN μ hboundary hfirst hsquare
    (R : ℝ) (Nat.cast_nonneg R) (n-k) k initial (by linarith : 0 < y/2)
  rw [Nat.sub_add_cancel hkn] at hblock
  have hh : 2*(y/2) = y := by ring
  simpa only [hh] using hblock.trans hbound

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
