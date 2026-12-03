/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.Step.Noise.Restriction
public import BranchProc.Probability.Kernel.Survival.Return.Basic
public import BranchProc.Probability.Kernel.Step.Noise.QuadraticTail

namespace BranchProc

/-!
# Long-horizon survival with correlated noise restrictions

## Public declarations

* `BranchProc.ProbabilityTheory.Kernel.eventually_pow_le_survival_restrictNoise_of_error_tendsto`:
  the same all-horizon lower bound below needs only
  `bₙ ν(acceptedₙᶜ)→0`, positive block lengths and unmarked return mass `p>0`.
  Neither a diffusion scale, variance, independence between rejection and
  update, nor measurable singletons in the state space is required.
* `BranchProc.ProbabilityTheory.Kernel.eventually_pow_le_survival_restrictNoise`:
  suppose a family of measurable partial steps has an unmarked return-block
  probability at least `p > 0`, uniformly on a measurable return set.
  If the block lengths satisfy `bₙ ≤ C Lₙ²`, `Lₙ → ∞`, and the noise mark
  has vanishing quadratic tail, then eventually, simultaneously for every
  horizon `H` and every return state `x`,
  `(p/2)^(⌊H/bₙ⌋+1) ≤ P(survive H steps from x, Bⱼ ≤ αLₙ for j<H)`.

There is no independence assumption between the mark and the state update.
The IID noise law remains unchanged. The tail estimate is applied once per
return block; the existing return-kernel theorem performs the arbitrarily
long concatenation. This is the block step in B. Mallein, *Necessary and
sufficient conditions for the convergence of the consistent maximal
displacement of the branching random walk*, §2.2, Theorem 2.3 and proof of
Lemma 2.5, arXiv:1510.00602v2, specialized to zero quadratic tail constant.
The scale-free local loss and return product also implement the block
mechanism in Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp. 6–7, (2.7)–(2.8). They do not assert
the sharp stable small-deviation rate.
-/

@[expose] public section
namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology _root_.Classical

set_option backward.isDefEq.respectTransparency false

/-- Rare-noise block retention followed by Markov return-block iteration,
with no prescribed scale or moment condition on the noise. -/
theorem eventually_pow_le_survival_restrictNoise_of_error_tendsto
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : ℕ → S → E → Option S)
    (hs : ∀ n, Measurable (Function.uncurry (step n)))
    (core : ℕ → Set S) (hc : ∀ n, MeasurableSet (core n))
    (acceptedAt : ℕ → Set E) (haccepted : ∀ n, MeasurableSet (acceptedAt n))
    {length : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (herror : Tendsto (fun n => (length n : ℝ) * ν.real (acceptedAt n)ᶜ) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < length n)
    (hrow : ∀ᶠ n in atTop, ∀ x : core n,
      p ≤ (returnKernel (ofPartialStep ν (step n) (hs n))
        (core n) (hc n) (length n) x Set.univ).toReal) :
    ∀ᶠ n in atTop, ∀ total : ℕ, ∀ x : core n,
      ENNReal.ofReal (p / 2) ^ (total / length n + 1) ≤
        iidSequenceLaw ν {ω | SurvivesPrefix (step n) total (x : S) ω ∧
          ∀ j < total, ω j ∈ acceptedAt n} := by
  have hretain := eventually_pow_restrictNoise_ge_sub ν step hs acceptedAt haccepted
    herror (show 0 < p / 2 by positivity)
  filter_upwards [hretain, hpos, hrow] with n hn hlen hrowN
  let accepted := acceptedAt n
  have ha : MeasurableSet accepted := haccepted n
  let constrained := restrictNoise (step n) accepted
  have hcon : Measurable (Function.uncurry constrained) :=
    measurable_restrictNoise (step n) (hs n) ha
  let K := ofPartialStep ν constrained hcon
  have hret : ∀ x : core n,
      ENNReal.ofReal (p / 2) ≤ returnKernel K (core n) (hc n) (length n) x Set.univ := by
    intro x
    rw [returnKernel_apply_univ]
    apply ENNReal.ofReal_le_of_le_toReal
    have h := hn (length n) le_rfl (x : S) (core n) (hc n)
    have hr := hrowN x
    rw [returnKernel_apply_univ] at hr
    linarith
  intro total x
  have h := pow_succ_div_le_remainingMass_of_returnKernel
    K (core n) (hc n) hlen total x (ENNReal.ofReal (p / 2)) hret
  rw [remainingMass, pow_apply_univ_ofPartialStep_eq_iidSequenceLaw
    ν constrained hcon] at h
  simpa only [constrained, survivesPrefix_restrictNoise_iff, accepted,
    Set.mem_ofPred_eq] using h


/-- Diffusive-block mark retention followed by return-kernel iteration.
Unlike a full-horizon union bound, this estimate allows arbitrary `total`. -/
theorem eventually_pow_le_survival_restrictNoise
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : ℕ → S → E → Option S)
    (hs : ∀ n, Measurable (Function.uncurry (step n)))
    (core : ℕ → Set S) (hc : ∀ n, MeasurableSet (core n))
    {mark : E → ℝ} (hm : Measurable mark)
    (htail : HasVanishingQuadraticTail ν mark)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {length : ℕ → ℕ} {C α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hlength : ∀ᶠ n in atTop, (length n : ℝ) ≤ C * scale n ^ 2)
    (hpos : ∀ᶠ n in atTop, 0 < length n)
    (hrow : ∀ᶠ n in atTop, ∀ x : core n,
      p ≤ (returnKernel (ofPartialStep ν (step n) (hs n))
        (core n) (hc n) (length n) x Set.univ).toReal) :
    ∀ᶠ n in atTop, ∀ total : ℕ, ∀ x : core n,
      ENNReal.ofReal (p / 2) ^ (total / length n + 1) ≤
        iidSequenceLaw ν {ω | SurvivesPrefix (step n) total (x : S) ω ∧
          ∀ j < total, mark (ω j) ≤ α * scale n} := by
  have herror : Tendsto (fun n => (length n : ℝ) *
      ν.real {z | mark z ≤ α * scale n}ᶜ) atTop (𝓝 0) := by
    simpa only [Set.compl_ofPred, not_le] using
      htail.tendsto_nat_mul_tail hscale hα hlength
  exact eventually_pow_le_survival_restrictNoise_of_error_tendsto ν step hs core hc
    (fun n => {z | mark z ≤ α * scale n})
    (fun _ => measurableSet_le hm measurable_const) hp herror hpos hrow

end ProbabilityTheory.Kernel
