/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.Step.Noise.Retention
public import BranchProc.Probability.Kernel.Step.Endpoint
public import BranchProc.Probability.Sequence.Maximal.QuadraticTail

namespace BranchProc

/-!
# Uniform finite transitions under weak-tail noise restrictions

## Public declarations

* `BranchProc.ProbabilityTheory.Kernel.eventually_pow_restrictNoise_ge`: if `Lₙ→∞`,
  `mₙ≤CLₙ²` eventually and `t²ν(mark>t)→0`, then for `α,p>0`, eventually
  `Kʳ(x,A)≥p ⇒ K_restrictedʳ(x,A)≥p/2` simultaneously for all `r≤mₙ`,
  states `x` and measurable targets `A`. The restricted step rejects noise
  values with `mark>αLₙ` and otherwise keeps the original update.

No independence between the mark and update is required. The proof derives the block loss from the quadratic tail and applies
`eventually_pow_restrictNoise_ge_sub`; the native partial-step endpoint law
is used only in that general retained-transition core. This is the zero-tail-constant local-block argument in B. Mallein,
*Necessary and sufficient conditions for the convergence of the consistent
maximal displacement of the branching random walk*, §2.2, Theorem 2.3 and
proof of Lemma 2.5, arXiv:1510.00602v2.
-/

@[expose] public section
namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology _root_.Classical

set_option backward.isDefEq.respectTransparency false

/-- Uniform mark retention for all shorter transition times and measurable
terminal sets. The mark restriction keeps the original joint noise law. -/
theorem eventually_pow_restrictNoise_ge
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (step : ℕ → S → E → Option S)
    (hs : ∀ n, Measurable (Function.uncurry (step n)))
    {mark : E → ℝ} (hm : Measurable mark)
    (htail : HasVanishingQuadraticTail ν mark)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {length : ℕ → ℕ} {C α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hlength : ∀ᶠ n in atTop, (length n : ℝ) ≤ C * scale n ^ 2) :
    ∀ᶠ n in atTop, ∀ m ≤ length n, ∀ x : S, ∀ target : Set S,
      MeasurableSet target →
      p ≤ ((ofPartialStep ν (step n) (hs n) ^ m) x target).toReal →
      ENNReal.ofReal (p / 2) ≤
        (ofPartialStep ν
          (restrictNoise (step n) {z | mark z ≤ α * scale n})
          (measurable_restrictNoise (step n) (hs n)
            (measurableSet_le hm measurable_const)) ^ m) x target := by
  have herror : Tendsto (fun n => (length n : ℝ) *
      ν.real {z | mark z ≤ α * scale n}ᶜ) atTop (𝓝 0) := by
    simpa only [Set.compl_ofPred, not_le] using
      htail.tendsto_nat_mul_tail hscale hα hlength
  have hretain := eventually_pow_restrictNoise_ge_sub ν step hs
    (fun n => {z | mark z ≤ α * scale n})
    (fun _ => measurableSet_le hm measurable_const) herror
    (show 0 < p / 2 by positivity)
  filter_upwards [hretain] with n hn
  intro m hm x target ht hmass
  apply ENNReal.ofReal_le_of_le_toReal
  have h := hn m hm x target ht
  linarith

end ProbabilityTheory.Kernel
