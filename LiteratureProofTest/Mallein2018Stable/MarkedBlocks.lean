/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.Step.Noise.Restriction
public import BranchProc.Probability.Kernel.Step.Endpoint
public import BranchProc.Probability.Kernel.Survival.Return.Basic
public import BranchProc.Probability.Sequence.Maximal.QuadraticTail

/-!
# Recovered quadratic local-block truncation argument

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.MarkedBlocks.tendsto_floorBlock_discardMass`:
  source (2.5) implies `⌊Aκₙ⌋ν(mark>n)→0`, with the global cutoff unchanged.

- `LiteratureProofTest.Mallein2018Stable.MarkedBlocks.eventually_pow_restrictNoise_ge`:
  the original direct IID-prefix proof retains at least `p/2` of a transition
  with mass `p` under `bₙ≤CLₙ²` and vanishing quadratic mark tails.
- `LiteratureProofTest.Mallein2018Stable.MarkedBlocks.eventually_pow_le_survival_restrictNoise`:
  the original return-block proof gives `(p/2)^(⌊H/bₙ⌋+1)` for all horizons.

Recovered from root revision 158f67cade0a5f92723c7d5ad772e964f5f5b811 before the production scale-free
retention refactor. These proofs do not call the new production retention
or survival wrappers. They preserve the former quadratic-tail implementation
of the local block method in B. Mallein, “Necessary and sufficient conditions
for the convergence of the consistent maximal displacement of the branching
random walk,” arXiv:1510.00602v2, §2.2, Theorem 2.3 and Lemma 2.5 proof.
The same local exclusion/return mechanism occurs in “N-branching random walk
with α-stable spine,” arXiv:1503.03762v2, Lemma 2.6, pp. 6–7, (2.7)–(2.8).
This entry does NOT prove the full stable marked small-deviation rate.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.MarkedBlocks
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology _root_.Classical

set_option backward.isDefEq.respectTransparency false

/-- Uniform mark retention for all shorter transition times and measurable
terminal sets. The mark restriction keeps the original joint noise law. -/
theorem eventually_pow_restrictNoise_ge
    {S E : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace E]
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
  have hmark (j : ℕ) : HasLaw (fun ω : ℕ → E => mark (ω j))
      (ν.map mark) (iidSequenceLaw ν) := by
    constructor
    · exact (hm.comp (measurable_pi_apply j)).aemeasurable
    · rw [show (fun ω : ℕ → E => mark (ω j)) = mark ∘ (fun ω => ω j) from rfl,
        ← Measure.map_map hm (measurable_pi_apply j), iidSequenceLaw_map_apply]
  have ht : HasVanishingQuadraticTail (ν.map mark) id :=
    (hasVanishingQuadraticTail_map_iff mark hm id measurable_id).2 htail
  have hretain := eventually_measureReal_inter_marks_ge hmark ht hscale hα hp hlength
  filter_upwards [hretain] with n hn
  intro m hmn x target htarget hmass
  rw [pow_apply_ofPartialStep_eq_iidSequenceLaw ν (step n) (hs n) htarget] at hmass
  have h := hn {ω | EndsInPrefix (step n) target m x ω} hmass
  rw [pow_apply_ofPartialStep_eq_iidSequenceLaw ν _ _ htarget]
  have he : {ω | EndsInPrefix
      (restrictNoise (step n) {z | mark z ≤ α * scale n}) target m x ω} =
      {ω | EndsInPrefix (step n) target m x ω ∧
        ∀ j < m, mark (ω j) ≤ α * scale n} := by
    ext ω
    exact endsInPrefix_restrictNoise_iff _ _ _ _ _ _
  rw [he, ← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans (measureReal_mono ?_)
  rintro ω ⟨hw, hmarks⟩
  exact ⟨hw, fun j hj => hmarks j (hj.trans_le hmn)⟩


/-- Diffusive-block mark retention followed by return-kernel iteration.
Unlike a full-horizon union bound, this estimate allows arbitrary `total`. -/
theorem eventually_pow_le_survival_restrictNoise
    {S E : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace E]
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
  have hretain := eventually_pow_restrictNoise_ge ν step hs hm htail hscale hα hp hlength
  filter_upwards [hretain, hpos, hrow] with n hn hlen hrowN
  let accepted := {z : E | mark z ≤ α * scale n}
  have ha : MeasurableSet accepted := measurableSet_le hm measurable_const
  let constrained := restrictNoise (step n) accepted
  have hcon : Measurable (Function.uncurry constrained) :=
    measurable_restrictNoise (step n) (hs n) ha
  let K := ofPartialStep ν constrained hcon
  have hret : ∀ x : core n,
      ENNReal.ofReal (p / 2) ≤ returnKernel K (core n) (hc n) (length n) x Set.univ := by
    intro x
    rw [returnKernel_apply_univ]
    apply hn (length n) le_rfl x (core n) (hc n)
    simpa only [returnKernel_apply_univ] using hrowN x
  intro total x
  have h := pow_succ_div_le_remainingMass_of_returnKernel
    K (core n) (hc n) hlen total x (ENNReal.ofReal (p / 2)) hret
  rw [remainingMass, pow_apply_univ_ofPartialStep_eq_iidSequenceLaw
    ν constrained hcon] at h
  simpa only [constrained, survivesPrefix_restrictNoise_iff, accepted,
    Set.mem_ofPred_eq] using h


/-- Mallein arXiv:1503.03762v2, Lemma 2.6, (2.5) and the block length
`rₙ=⌊Aκₙ⌋`: the same global cutoff `n` is used in every local block.
Neither an independent mark nor a quadratic scale is required. -/
theorem tendsto_floorBlock_discardMass
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (mark : E → ℝ) {κ : ℕ → ℝ} (hκ : ∀ᶠ n in atTop, 0 ≤ κ n)
    {A : ℝ} (hA : 0 ≤ A)
    (htail : Tendsto (fun n => κ n * ν.real {z | (n : ℝ) ≤ mark z})
      atTop (𝓝 0)) :
    Tendsto (fun n => (⌊A * κ n⌋₊ : ℝ) * ν.real {z | (n : ℝ) < mark z})
      atTop (𝓝 0) := by
  have hlim := tendsto_const_nhds.mul htail (a := A)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => mul_nonneg
    (Nat.cast_nonneg _) measureReal_nonneg) _ hlim
  filter_upwards [hκ] with n hn
  calc
    (⌊A * κ n⌋₊ : ℝ) * ν.real {z | (n : ℝ) < mark z} ≤
        (A * κ n) * ν.real {z | (n : ℝ) ≤ mark z} := by
      exact mul_le_mul (Nat.floor_le (mul_nonneg hA hn))
        (measureReal_mono (fun _ (hz : (n : ℝ) < mark _) => hz.le)) measureReal_nonneg (mul_nonneg hA hn)
    _ = A * (κ n * ν.real {z | (n : ℝ) ≤ mark z}) := by ring

end LiteratureProofTest.Mallein2018Stable.MarkedBlocks

#print axioms LiteratureProofTest.Mallein2018Stable.MarkedBlocks.eventually_pow_restrictNoise_ge
#print axioms LiteratureProofTest.Mallein2018Stable.MarkedBlocks.eventually_pow_le_survival_restrictNoise

#print axioms LiteratureProofTest.Mallein2018Stable.MarkedBlocks.tendsto_floorBlock_discardMass
