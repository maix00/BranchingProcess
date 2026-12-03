/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.FiniteGeneration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Optional
public import BranchProc.MeasureTheory.Integral.Convergence.LowerApproximation

namespace BranchProc

/-!
# Expected-mass preservation and convergence at arbitrary optional lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `measurable_optionalMass` observes the entire line mass in its stopped information.
* `tendsto_eLpNorm_one_truncateMass` proves `W_(L∧n) → W_L` in `L¹` whenever
  `E[W_L]=1`, for any optional line. Generation observability is unnecessary.

The state space is arbitrary and the local family bias is admissible at the
eligible initial state. No path coverage, bounded depth, harmonicity or extra
moment is imposed. Expected-mass preservation is explicit, not inferred from
optionality. This generalizes the mean-convergence part of Biggins–Kyprianou,
*Measure change in multitype branching* (2004), Lemma 14.3(ii), pp. 578–579,
DOI 10.1239/aap/1086957585. The increasing contribution of line members before
`n` lies below both masses; both expectations are one, so the common-lower-
approximation criterion applies. No generation-adapted martingale is asserted
for an arbitrary optional line.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Filter
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x

set_option backward.isDefEq.respectTransparency false

omit [MeasurableSpace S] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma read_history (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) (n : ℕ) :
    State.treeHistory n (readTree x) = fun k p => x k.1 ((), p.2) := by
  funext k p
  exact State.stateAt_ofFn x k.1 p

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma measurable_generationMass_stopped
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) (n : ℕ) :
    Measurable[hL.measurableSpace] (fun x => generationMass B L n (readTree x)) := by
  simp only [generationMass, read_history]
  let : MeasurableSpace (Π k : ℕ, (Unit × (Fin k → α)) → Option S) := hL.measurableSpace
  exact Measurable.tsum (fun z =>
    measurable_boundaryWeight B hD hr hL () n z)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The complete mass on an optional line is observable at that line, including
when its membership depends on later complementary branches. -/
theorem measurable_optionalMass
    (B : LocalBias S α) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    Measurable[hL.measurableSpace] (fun x => mass B L (readTree x)) := by
  simp only [mass_eq_tsum_generation]
  let : MeasurableSpace (Π k : ℕ, (Unit × (Fin k → α)) → Option S) := hL.measurableSpace
  exact Measurable.tsum (measurable_generationMass_stopped B hD hr hL)

/-- Biggins–Kyprianou (2004), Lemma 14.3(ii), extended to arbitrary optional
lines: preservation of expected mass implies `L¹` convergence of generation
truncations. No generation-observability premise is needed for this conclusion. -/
theorem tendsto_eLpNorm_one_truncateMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hmean : (∫⁻ x, mass B L (readTree x) ∂State.pathKernel Q (some s.1)) = 1) :
    Tendsto (fun n => eLpNorm (fun x =>
      (mass B (fun t => RootIndexed.Line.truncate (L t) n) (readTree x)).toReal -
        (mass B L (readTree x)).toReal) 1 (State.pathKernel Q (some s.1)))
      atTop (𝓝 0) := by
  let P := State.pathKernel Q (some s.1)
  let Y x := (mass B L (readTree x)).toReal
  let X n x := (mass B (fun t => RootIndexed.Line.truncate (L t) n) (readTree x)).toReal
  let A n x := ∑ k ∈ range n, (generationMass B L k (readTree x)).toReal
  have hm := (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density hL).mono
    hL.measurableSpace_le le_rfl
  have hfm : ∀ᵐ x ∂P, mass B L (readTree x) ≠ ∞ :=
    (ae_lt_top hm (hmean.trans_ne ENNReal.one_ne_top)).mono fun _ h => h.ne
  have hiY : Integrable Y P :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hmean.trans_ne ENNReal.one_ne_top)
  have hmX n : AEMeasurable (fun x =>
      mass B (fun t => RootIndexed.Line.truncate (L t) n) (readTree x)) P :=
    (measurable_condLExp' _ _ _).aemeasurable.congr (condLExp_totalWeight Q B hB s hL n)
  have hiX n : Integrable (X n) P :=
    integrable_toReal_of_lintegral_ne_top (hmX n)
      ((lintegral_truncateMass Q B hB s hL n).trans_ne ENNReal.one_ne_top)
  have hfX n : ∀ᵐ x ∂P,
      mass B (fun t => RootIndexed.Line.truncate (L t) n) (readTree x) ≠ ∞ :=
    (ae_lt_top' (hmX n)
      ((lintegral_truncateMass Q B hB s hL n).trans_ne ENNReal.one_ne_top)).mono fun _ h => h.ne
  have hA n : AEStronglyMeasurable (A n) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro k hk
    exact ((measurable_generationMass_stopped B hB.measurableSet_domain
      hB.measurable_density hL k).mono hL.measurableSpace_le le_rfl).ennreal_toReal
  have hbelow n : ∀ᵐ x ∂P, 0 ≤ A n x ∧ A n x ≤ X n x ∧ A n x ≤ Y x := by
    filter_upwards [hfm, hfX n] with x hx hn
    have hf k : generationMass B L k (readTree x) ≠ ∞ :=
      ne_top_of_le_ne_top hx (by rw [mass_eq_tsum_generation]; exact le_tsum (fun j => generationMass B L j (readTree x)) k)
    have he : A n x = (∑ k ∈ range n, generationMass B L k (readTree x)).toReal :=
      (ENNReal.toReal_sum (fun k _ => hf k)).symm
    refine ⟨sum_nonneg (fun _ _ => ENNReal.toReal_nonneg), ?_, ?_⟩
    · rw [he]
      apply ENNReal.toReal_mono hn
      rw [mass_truncate B L (readTree x) (hL.isLine x) n]
      exact le_self_add
    · exact sum_generation_toReal_le_mass B L (readTree x) hx n
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => A n x) atTop (𝓝 (Y x)) := by
    filter_upwards [hfm] with x hx
    exact tendsto_sum_generation_toReal B L (readTree x) hx
  have hmY : (∫ x, Y x ∂P) = 1 := by
    rw [integral_toReal hm.aemeasurable (hfm.mono fun _ h => h.lt_top), hmean, ENNReal.toReal_one]
  have hmI n : (∫ x, X n x ∂P) = 1 := by
    rw [integral_toReal (hmX n) ((hfX n).mono fun _ h => h.lt_top), lintegral_truncateMass Q B hB s hL n,
      ENNReal.toReal_one]
  exact tendsto_eLpNorm_one_of_lower_approximation (X := X) (Y := Y) (A := A) hiX hiY hA hbelow hlim
    (by
      change Tendsto (fun n => ∫ x, X n x ∂P) atTop (𝓝 (∫ x, Y x ∂P))
      simp only [hmI, hmY]
      exact tendsto_const_nhds)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
