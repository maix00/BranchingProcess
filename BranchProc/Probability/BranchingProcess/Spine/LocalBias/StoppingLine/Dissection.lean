/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Sampling
public import BranchProc.Probability.Process.Tree.Line.Truncation
public import Mathlib.Probability.Martingale.Convergence

namespace BranchProc

/-!
# Weighted dissection and entrance of the distinguished ray

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `IsL1Dissecting B L μ` means that the expected generation weight of nodes
  having no ancestor in `L`, including themselves, tends to zero.
* `lintegral_unexitedMass` computes strict-ancestor avoidance expectation as
  `1 - ∑_(k<n) E[generationMass_k]`.
* `lintegral_avoidingMass_eq_unexited_succ` identifies the source's inclusive
  avoidance convention with the next strict-avoidance expectation.
* `tendsto_lintegral_unexitedMass` gives limit `1-E W_L`.
* `isL1Dissecting_iff_lintegral_mass_eq_one` identifies weighted dissection
  with preservation of expected mass.
* `isL1Dissecting_iff_spineHit` identifies it with almost-sure spine entrance.
* `martingale_mass_of_isL1Dissecting` gives the native martingale along
  increasing weighted-dissecting optional lines; `ae_tendsto_mass_of_isL1Dissecting`
  gives its almost-sure finite limit for a sequence.

These are Kyprianou, *Martingale convergence and the stopped branching random
walk* (2000), Definition 3, pp. 409–410, Theorem 6 and Corollary 7, pp. 411–413,
DOI 10.1007/s004409900036, for arbitrary optional lines in a general state kernel
with admissible local family bias. Expected mass at most one is the existing
`lintegral_optionalMass_le_one`; no second entrance or density proof is used.
Generation observability, almost-sure dissection, coverage, moments and UI are
not assumed. In particular ordinary almost-sure dissection is not silently
identified with weighted dissection.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Filter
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

/-- Kyprianou (2000), Definition 3: expected weighted mass of generation nodes
with no ancestor on the line, including themselves, tends to zero. This
predicate uses the existing generation mass, not another population process. -/
def IsL1Dissecting (B : LocalBias S α)
    (L : (List α → Option S) → Set (Unit × List α))
    (μ : Measure (List α → Option S)) : Prop :=
  Tendsto (fun n => ∫⁻ t, generationMass B
    (fun t => (RootIndexed.Line.descendantClosure (L t))ᶜ) n t ∂μ) atTop (𝓝 0)

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma randomLine_tree
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) : Tree.IsRandomLine L := by
  have hc := hL.toIsRandomLine.comp
    (show Measurable (fun t : List α → Option S => fun n (p : Unit × (Fin n → α)) =>
      t (List.ofFn p.2)) from by fun_prop)
  change Tree.IsRandomLine (fun t : List α → Option S => L (fun u => t (List.ofFn u.get))) at hc
  simpa only [List.ofFn_get] using hc

private lemma lintegral_cut
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) (n : ℕ) :
    (∫⁻ t, mass B (fun t => RootIndexed.Line.truncate (L t) n) t
      ∂State.treeKernel Q (some s.1)) = 1 := by
  have hm := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => ((randomLine_tree hL).truncate n).measurableSet_mem ((), u))
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop), lintegral_map hm (by fun_prop)]
  exact lintegral_truncateMass Q B hB s hL n

private lemma lintegral_remainder
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) (cut n : ℕ) (R : (List α → Option S) → ℝ≥0∞)
    (he : ∀ t, mass B (fun t => RootIndexed.Line.truncate (L t) cut) t =
      (∑ k ∈ range n, generationMass B L k t) + R t) :
    (∫⁻ t, R t ∂State.treeKernel Q (some s.1)) =
      1 - ∑ k ∈ range n, ∫⁻ t, generationMass B L k t ∂State.treeKernel Q (some s.1) := by
  have hm k := measurable_generationMass B hB.measurableSet_domain hB.measurable_density
    (fun u => (randomLine_tree hL).measurableSet_mem ((), u)) k
  have hsum : Measurable (fun t => ∑ k ∈ range n, generationMass B L k t) :=
    Finset.measurable_fun_sum _ (fun k _ => hm k)
  have hi := lintegral_cut Q B hB s hL cut
  simp_rw [he] at hi
  rw [lintegral_add_left hsum, lintegral_finsetSum _ (fun k _ => hm k)] at hi
  have hf : (∑ k ∈ range n, ∫⁻ t, generationMass B L k t
      ∂State.treeKernel Q (some s.1)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hi ▸ le_self_add)
  exact ENNReal.eq_sub_of_add_eq hf ((add_comm _ _).trans hi)

/-- Exact expected mass before any strict ancestor has hit an arbitrary
optional line, without a generation-observability or moment assumption. -/
theorem lintegral_unexitedMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) (n : ℕ) :
    (∫⁻ t, unexitedMass B L n t ∂State.treeKernel Q (some s.1)) =
      1 - ∑ k ∈ range n, ∫⁻ t, generationMass B L k t ∂State.treeKernel Q (some s.1) :=
  lintegral_remainder Q B hB s hL n n _
    (fun t => mass_truncate B L t ((randomLine_tree hL).isLine t) n)

/-- The inclusive avoidance in Kyprianou's Definition 3 at generation `n`
has exactly the expectation of strict avoidance at generation `n+1`.
This is an expectation identity, not a pointwise identity of the two masses. -/
theorem lintegral_avoidingMass_eq_unexited_succ
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) (n : ℕ) :
    (∫⁻ t, generationMass B (fun t => (RootIndexed.Line.descendantClosure (L t))ᶜ) n t
      ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, unexitedMass B L (n+1) t ∂State.treeKernel Q (some s.1) := by
  rw [lintegral_unexitedMass Q B hB s hL (n+1)]
  apply lintegral_remainder Q B hB s hL n (n+1)
  intro t
  rw [mass_truncate B L t ((randomLine_tree hL).isLine t) n,
    unexitedMass_eq_generationMass_add_avoiding B L t ((randomLine_tree hL).isLine t) n,
    sum_range_succ, add_assoc]

/-- The limiting expected strict-avoidance mass is precisely the mass lost
at the optional line. This conclusion does not assume mean preservation. -/
theorem tendsto_lintegral_unexitedMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    Tendsto (fun n => ∫⁻ t, unexitedMass B L n t ∂State.treeKernel Q (some s.1)) atTop
      (𝓝 (1 - ∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1))) := by
  have hm k := measurable_generationMass B hB.measurableSet_domain hB.measurable_density
    (fun u => (randomLine_tree hL).measurableSet_mem ((), u)) k
  have ht := (CompleteLattice.summable (f := fun k => ∫⁻ t, generationMass B L k t
    ∂State.treeKernel Q (some s.1))).hasSum.tendsto_sum_nat
  have he : (∑' k, ∫⁻ t, generationMass B L k t ∂State.treeKernel Q (some s.1)) =
      ∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1) := by
    rw [← lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp only [← mass_eq_tsum_generation]
  rw [he] at ht
  exact ((ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp ht).congr
    (fun n => (lintegral_unexitedMass Q B hB s hL n).symm)

/-- Kyprianou (2000), Theorem 6: weighted dissection is equivalent to expected
mass one, for arbitrary optional lines and general admissible local bias. -/
theorem isL1Dissecting_iff_lintegral_mass_eq_one
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    IsL1Dissecting B L (State.treeKernel Q (some s.1)) ↔
      (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1 := by
  have ht := (tendsto_lintegral_unexitedMass Q B hB s hL).comp
    (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n => ∫⁻ t, generationMass B
      (fun t => (RootIndexed.Line.descendantClosure (L t))ᶜ) n t
      ∂State.treeKernel Q (some s.1)) atTop
      (𝓝 (1 - ∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1))) := by
    exact ht.congr (fun n => (lintegral_avoidingMass_eq_unexited_succ Q B hB s hL n).symm)
  constructor
  · intro h
    have he := tendsto_nhds_unique hi h
    exact le_antisymm (lintegral_optionalMass_le_one Q B hB s hL)
      (tsub_eq_zero_iff_le.mp he)
  · intro h
    change Tendsto _ atTop (𝓝 0)
    simpa only [h, tsub_self] using hi

/-- Kyprianou (2000), Corollary 7: weighted dissection means that the existing
biased tree's distinguished ray meets the line almost surely. -/
theorem isL1Dissecting_iff_spineHit
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    IsL1Dissecting B L (State.treeKernel Q (some s.1)) ↔
      (treeKernel Q B hB (some (Sum.inr s))) (spineHit L) = 1 :=
  (isL1Dissecting_iff_lintegral_mass_eq_one Q B hB s hL).trans
    (lintegral_optionalMass_eq_one_iff Q B hB s hL)

private lemma mean_one_path_of_isL1Dissecting
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hd : IsL1Dissecting B L (State.treeKernel Q (some s.1))) :
    (∫⁻ x, mass B L (readTree x) ∂State.pathKernel Q (some s.1)) = 1 := by
  have hm := measurable_mass B hB.measurableSet_domain hB.measurable_density
    (fun u => (randomLine_tree hL).measurableSet_mem ((), u))
  have hi := (isL1Dissecting_iff_lintegral_mass_eq_one Q B hB s hL).mp hd
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop), lintegral_map hm (by fun_prop)] at hi
  exact hi

/-- The mean-preserving martingale part of Kyprianou (2000), Corollary 8,
for arbitrary optional lines and index preorder. Ordinary a.s. dissection and
escape to infinity are unnecessary for this martingale assertion alone. -/
theorem martingale_mass_of_isL1Dissecting
    {I : Type*} [Preorder I]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : I → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hd : ∀ i, IsL1Dissecting B (L i) (State.treeKernel Q (some s.1))) :
    Martingale (fun i x => (mass B (L i) (readTree x)).toReal)
      (Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x)))
      (State.pathKernel Q (some s.1)) :=
  martingale_optionalMass Q B hB s hL hmono
    (fun i => mean_one_path_of_isL1Dissecting Q B hB s (hL i) (hd i))

/-- Countable increasing weighted-dissecting optional lines have an a.s.
finite mass limit by native nonnegative martingale convergence. Identification
with the ordinary generation limit is a separate assertion. -/
theorem ae_tendsto_mass_of_isL1Dissecting
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hd : ∀ i, IsL1Dissecting B (L i) (State.treeKernel Q (some s.1))) :
    let F := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
    let W := fun i x => (mass B (L i) (readTree x)).toReal
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto (fun i => W i x) atTop
      (𝓝 (F.limitProcess W (State.pathKernel Q (some s.1)) x)) := by
  intro F W
  let P := State.pathKernel Q (some s.1)
  have hm := martingale_mass_of_isL1Dissecting Q B hB s hL hmono hd
  have hmean n : (∫ x, W n x ∂P) = 1 := by
    have hmeas := (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density
      (hL n)).mono (hL n).measurableSpace_le le_rfl
    have hi := mean_one_path_of_isL1Dissecting Q B hB s (hL n) (hd n)
    have hfin := ae_lt_top hmeas (hi.trans_ne ENNReal.one_ne_top)
    rw [integral_toReal hmeas.aemeasurable hfin, hi, ENNReal.toReal_one]
  have hnorm n : (fun x => ‖W n x‖) = W n := by
    funext x
    exact Real.norm_of_nonneg ENNReal.toReal_nonneg
  have heLp n : eLpNorm (W n) 1 P = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable n), hnorm n,
      hmean n, ENNReal.ofReal_one]
  exact hm.submartingale.ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le fun n => (heLp n).le) ENNReal.one_lt_top)


end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
