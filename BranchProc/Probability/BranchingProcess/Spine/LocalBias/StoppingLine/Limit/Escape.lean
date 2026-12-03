/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Increasing
import Mathlib.Analysis.Normed.Group.Tannery

namespace BranchProc

/-!
# Weighted escape from each fixed generation

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `ae_tendsto_mass_zero_of_weighted_escape`: increasing simple optional lines
  with per-node weighted escape inherit a zero ordinary generation limit,
  without expected-mass preservation.

* `tendsto_generationMass_of_weighted_escape` sums pointwise weighted escape
  over a countable generation with finite total weight, without a probability law.
* `ae_tendsto_truncateMass_of_weighted_escape` proves fixed-generation cut
  approximation for increasing arbitrary optional lines from per-node weighted
  escape under the original law. Simplicity and mean preservation are unnecessary.
* `ae_eq_limits_of_weighted_escape` combines this criterion with Theorem 6.1;
  simplicity and mean preservation are explicit for that final identification.

These are Biggins–Kyprianou, *Measure change in multitype branching* (2004),
Lemma 6.2, p. 557, proof §14.1, p. 579, DOI 10.1239/aap/1086957585, for
admissible local bias. The probability measure in the escape premise is the
original state law, not its biased spinal law. Countable summation uses native
Tannery dominated convergence; no finite-offspring or global UI assumption is
introduced. The fixed generation `n` has its own escape premise only below `n`.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Filter _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S]
set_option backward.isDefEq.respectTransparency false

omit [MeasurableSpace S] in
/-- Countable weighted escape in a fixed generation, by native Tannery's
theorem. No optionality, measurable membership or branching law is needed. -/
theorem tendsto_generationMass_of_weighted_escape
    (B : LocalBias S α) (L : ℕ → (List α → Option S) → Set (Unit × List α))
    (t : List α → Option S) (n : ℕ)
    (hfin : totalWeight B n (State.treeHistory n t) ≠ ∞)
    (hesc : ∀ z : Fin n → α, Tendsto (fun j =>
      if ((), List.ofFn z) ∈ L j t then
        (addressWeight B n z (State.treeHistory n t)).toReal else 0) atTop (𝓝 0)) :
    Tendsto (fun j => (generationMass B (L j) n t).toReal) atTop (𝓝 0) := by
  let w z := addressWeight B n z (State.treeHistory n t)
  have hw : (∑' z, w z) ≠ ∞ := hfin
  have hwi z : w z ≠ ∞ := ne_top_of_tsum_ne_top hw z
  have hi j z : (if ((), List.ofFn z) ∈ L j t then w z else 0) ≠ ∞ := by
    split_ifs <;> simp_all
  have he j : (generationMass B (L j) n t).toReal =
      ∑' z : Fin n → α, if ((), List.ofFn z) ∈ L j t then (w z).toReal else 0 := by
    rw [generationMass, ENNReal.tsum_toReal_eq (hi j)]
    apply tsum_congr
    intro z
    split_ifs <;> simp
  have ht := tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hw) hesc
    (Eventually.of_forall fun j z => by
      split_ifs <;> simp [w, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.toReal_nonneg])
  simpa only [he, tsum_zero] using ht

local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x

omit [MeasurableSpace S] in
private lemma read_history (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) (n : ℕ) :
    State.treeHistory n (readTree x) = frestrictLe n x := by
  funext k p
  exact State.stateAt_ofFn x k.1 p

omit [MeasurableSpace S] in
private lemma generationMass_le (B : LocalBias S α)
    (L : (List α → Option S) → Set (Unit × List α)) (t : List α → Option S) (n : ℕ) :
    generationMass B L n t ≤ totalWeight B n (State.treeHistory n t) := by
  apply tsum_le_tsum
  intro z
  dsimp only
  split_ifs <;> simp

omit [MeasurableSpace S] in
private lemma unexitedMass_le (B : LocalBias S α)
    (L : (List α → Option S) → Set (Unit × List α)) (t : List α → Option S) (n : ℕ) :
    unexitedMass B L n t ≤ totalWeight B n (State.treeHistory n t) := by
  apply tsum_le_tsum
  intro z
  dsimp only
  split_ifs <;> simp

variable [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

/-- Biggins–Kyprianou (2004), Lemma 6.2: weighted node escape below a fixed
generation implies almost-sure convergence of cut mass to generation mass.
All a.s. assertions use the original law. The lines need not be simple, and
need not preserve expected mass. -/
theorem ae_tendsto_truncateMass_of_weighted_escape
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L j (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (n : ℕ)
    (hesc : ∀ a : List α, a.length < n → ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => if ((), a) ∈ L j (readTree x) then
        (addressWeight B a.length a.get (frestrictLe a.length x)).toReal else 0)
        atTop (𝓝 0)) :
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun j => (mass B (fun t => RootIndexed.Line.truncate (L j t) n) (readTree x)).toReal)
      atTop (𝓝 (totalWeight B n (frestrictLe n x)).toReal) := by
  let P := State.pathKernel Q (some s.1)
  let G := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
  let X (k : ℕ) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :=
    totalWeight B k (frestrictLe k x)
  let R (j : ℕ) (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) :=
    ∑ k ∈ range n, (generationMass B (L j) k (readTree x)).toReal
  have hm k : Measurable (X k) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density k).comp
      (measurable_frestrictLe k)
  have hmean k : (∫⁻ x, X k x ∂P) = 1 := by
    have hgen := Tree.IsOptionalLine.const
      (Ω := Π k : ℕ, (Unit × (Fin k → α)) → Option S)
      (Tree.linePast initialInformation reproductionInformation)
      (RootIndexed.isLine_generation (Root := Unit) (α := α) k)
    have hi := lintegral_truncateMass Q B hB s
      (L := fun _ : List α → Option S => {p : Unit × List α | p.2.length = k}) hgen k
    simpa only [RootIndexed.Line.truncate_generation, min_self, mass_generation,
      read_history] using hi
  have hf k : ∀ᵐ x ∂P, X k x < ∞ :=
    ae_lt_top (hm k) ((hmean k).trans_ne ENNReal.one_ne_top)
  have hR : ∀ᵐ x ∂P, Tendsto (fun j => R j x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr (fun a : List α =>
      ae_all_iff.mpr (fun ha : a.length < n => hesc a ha))] with x hfx hes
    have ht k (hk : k ∈ range n) : Tendsto
        (fun j => (generationMass B (L j) k (readTree x)).toReal) atTop (𝓝 0) := by
      apply tendsto_generationMass_of_weighted_escape B L (readTree x) k
      · simpa only [read_history] using (hfx k).ne
      · intro z
        have he := hes (List.ofFn z) (by simpa only [List.length_ofFn] using mem_range.mp hk)
        have hz : (List.equivSigmaTuple (α := α)) (List.ofFn z) = ⟨k, z⟩ :=
          (List.equivSigmaTuple (α := α)).apply_symm_apply ⟨k, z⟩
        have hw := congrArg (fun p : Σ k : ℕ, Fin k → α =>
          addressWeight B p.1 p.2 (frestrictLe p.1 x)) hz
        change addressWeight B (List.ofFn z).length (List.ofFn z).get
          (frestrictLe (List.ofFn z).length x) = addressWeight B k z (frestrictLe k x) at hw
        simpa only [hw, read_history] using he
    simpa only [R, sum_const_zero] using tendsto_finsetSum (range n) ht
  have hbound j : P[(fun x => (X n x).toReal) | G j] ≤ᵐ[P]
      fun x => (X n x).toReal + R j x := by
    filter_upwards [condExp_totalWeight Q B hB s (hL j) n, ae_all_iff.mpr hf] with x hx hfx
    change P[(fun x => (X n x).toReal) | G j] x = _ at hx
    rw [hx, mass_truncate B (L j) (readTree x) ((hL j).isLine x) n]
    have hg k : generationMass B (L j) k (readTree x) ≠ ∞ :=
      ne_top_of_le_ne_top (hfx k).ne (by
        simpa only [read_history] using (generationMass_le B (L j) (readTree x) k))
    have hu : unexitedMass B (L j) n (readTree x) ≠ ∞ :=
      ne_top_of_le_ne_top (hfx n).ne (by
        simpa only [read_history] using (unexitedMass_le B (L j) (readTree x) n))
    rw [ENNReal.toReal_add (by exact ENNReal.sum_ne_top.mpr (fun k _ => hg k)) hu,
      ENNReal.toReal_sum (fun k _ => hg k), add_comm]
    exact add_le_add (ENNReal.toReal_mono (hfx n).ne (by
      simpa only [read_history] using unexitedMass_le B (L j) (readTree x) n)) le_rfl
  have ht := ae_tendsto_condExp_of_vanishing_upper_error G
    (integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable
      ((hmean n).trans_ne ENNReal.one_ne_top)) hR hbound
  filter_upwards [ht, ae_all_iff.mpr (fun j => condExp_totalWeight Q B hB s (hL j) n)]
    with x hx he
  exact hx.congr he

/-- Biggins–Kyprianou (2004), Theorem 6.1 with Lemma 6.2's per-node escape
criterion. Mean preservation and simplicity remain explicit for this limit
identification, although neither is needed for the escape implication itself. -/
theorem ae_eq_limits_of_weighted_escape
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L j (readTree x)))
    (hs : ∀ j (a : Unit × List α),
      MeasurableSet[State.treeFiltration a.2.length] {t | a ∈ L j t})
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hmean : ∀ j, (∫⁻ t, mass B (L j) t ∂State.treeKernel Q (some s.1)) = 1)
    (hesc : ∀ a : List α, ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => if ((), a) ∈ L j (readTree x) then
        (addressWeight B a.length a.get (frestrictLe a.length x)).toReal else 0)
        atTop (𝓝 0))
    {u v : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℝ}
    (hu : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun k => (totalWeight B k (frestrictLe k x)).toReal) atTop (𝓝 (u x)))
    (hv : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun j => (mass B (L j) (readTree x)).toReal) atTop (𝓝 (v x))) :
    u =ᵐ[State.pathKernel Q (some s.1)] v :=
  ae_eq_limits_of_truncateMass_tendsto Q B hB s hL hs hmono hmean
    (fun n => ae_tendsto_truncateMass_of_weighted_escape Q B hB s hL hmono n
      (fun a _ => hesc a)) hu hv

/-- Biggins–Kyprianou (2004), Theorem 6.1 and Lemma 6.2, zero-limit
extension without mean preservation: zero ordinary density implies zero mass
along increasing simple optional
lines under per-node weighted escape. No expected-mass preservation is required;
the escape condition is entirely under the original path measure. -/
theorem ae_tendsto_mass_zero_of_weighted_escape
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ j, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L j (readTree x)))
    (hs : ∀ j (a : Unit × List α),
      MeasurableSet[State.treeFiltration a.2.length] {t | a ∈ L j t})
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hesc : ∀ a : List α, ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => if ((), a) ∈ L j (readTree x) then
        (addressWeight B a.length a.get (frestrictLe a.length x)).toReal else 0)
        atTop (𝓝 0))
    (hzero : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun n => (totalWeight B n (frestrictLe n x)).toReal) atTop (𝓝 0)) :
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun j => (mass B (L j) (readTree x)).toReal) atTop (𝓝 0) :=
  ae_tendsto_mass_zero_of_truncateMass_tendsto Q B hB s hL hs hmono
    (fun n => ae_tendsto_truncateMass_of_weighted_escape Q B hB s hL hmono n
      (fun a _ => hesc a)) hzero

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
