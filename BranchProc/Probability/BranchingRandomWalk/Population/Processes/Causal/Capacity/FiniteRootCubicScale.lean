/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.CubicScale
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.Concentration
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.WidthPerturbation
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.Series
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli


/-!
# Finite-root overload bounds at the cubic scale

The overload estimate for a finite root set applies to the actual guarded
branching population, including integer capacities and position sublevels.
-/

@[expose] public section
namespace BranchProc
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

open scoped _root_.BigOperators _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)

theorem RootIndexed.measure_finsetRootUnion_and_countOverload_le
    {Root ι X : Type*} [MeasurableSpace X]
    (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (A : Finset Root) (T : ℕ) (bad : Set (BranchProc.Combinatorics.Branching.StepField ι X)) (hbad : MeasurableSet bad)
    (count : ℕ → BranchProc.Combinatorics.Branching.StepField ι X → ℝ≥0∞) (hcount : ∀ k, Measurable (count k))
    (cap : ℕ → ℝ≥0∞) (hcap0 : ∀ k, cap k ≠ 0) (hcapTop : ∀ k, cap k ≠ ⊤) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      ((⋃ r : A, {field | field r.1 ∈ bad}) ∪
        ⋃ k : Fin (T+1), {field | cap k ≤ ∑ r ∈ A, count k (field r)}) ≤
      (A.card : ℝ≥0∞) * (offspringFieldLaw μ) bad +
        ∑ k : Fin (T+1), (A.card : ℝ≥0∞) *
          (∫⁻ field, count k field ∂offspringFieldLaw μ) / cap k := by
  refine (measure_union_le _ _).trans ?_
  apply add_le_add
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    have h (r : A) : (RootIndexed.stepFieldLaw (Root := Root) μ) {field | field r.1 ∈ bad} =
        (offspringFieldLaw μ) bad := by
      rw [← RootIndexed.stepFieldLaw_root_marginal μ r.1, Measure.map_apply (measurable_pi_apply r.1) hbad]
      rfl
    simp_rw [h]
    simp
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    have hm : Measurable (fun field : Root → BranchProc.Combinatorics.Branching.StepField ι X =>
      ∑ r ∈ A, count k (field r)) :=
      Finset.measurable_sum _ (fun r _ => (hcount k).comp (measurable_pi_apply r))
    refine (meas_ge_le_lintegral_div (μ := RootIndexed.stepFieldLaw (Root := Root) μ)
      hm.aemeasurable (hcap0 k) (hcapTop k)).trans ?_
    rw [RootIndexed.lintegral_finset_root_observable μ A (count k) (hcount k)]
    simp

end ProbabilityTheory.BranchingRandomWalk
end BranchProc

namespace BranchProc
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path
open scoped _root_.Topology _root_.ENNReal
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
namespace ProbabilityTheory.BranchingRandomWalk

namespace RootIndexed

theorem eventually_measure_finsetForestCorridorOverload_le_exp_at_cubic_scale
    {Root ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h0 ε η : ℝ) (hη : 0 < η)
    (hbalance : ∀ t : unitInterval, lower t = -h0+ε + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Root, (A.card:ℝ) ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*(h0-2*ε)) →
      let a := (n:ℝ)^(1/3:ℝ)
      let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
      let l := fun j : ℕ => a * lower (t j)
      let u := fun j : ℕ => a * upper (t j)
      let bad := ⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
        (firstDownCrossingHistory l u (k+1))
      let count := fun k : ℕ => pathGeneration φ k
          ({p : Fin (k+1) → ℝ | ∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j}.indicator
          (fun _ => (1 : ℝ≥0∞))) 0
      let cap := fun k : ℕ => ENNReal.ofReal (Real.exp (a*((upper-lower) (t k))))
      (stepFieldLaw (Root:=Root) μ)
        ((⋃ r : A, {field | field r.1 ∈ bad}) ∪
          ⋃ k : Fin (n+1), {field | cap k ≤ ∑ r ∈ A, count k (field r)}) ≤
        ((2*n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(-ε+η))) := by
  filter_upwards [eventually_crossing_and_corridorCount_le_exp_at_cubic_scale
    φ μ hboundary hcenter hvar hEscape lower upper hw (-h0+ε) hbalance hη] with n hn
  intro A hm
  dsimp only
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let l := fun j : ℕ => a * lower (t j)
  let u := fun j : ℕ => a * upper (t j)
  let bad := ⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
        (firstDownCrossingHistory l u (k+1))
  let corridor := fun k : ℕ => {p : Fin (k+1) → ℝ | ∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j}
  let count := fun k : ℕ => pathGeneration (ι:=ι) φ k
    ((corridor k).indicator (fun _ => (1:ℝ≥0∞))) 0
  let cap := fun k : ℕ => ENNReal.ofReal (Real.exp (a*((upper-lower) (t k))))
  let e := ENNReal.ofReal (Real.exp (a*(-ε+η)))
  have hb : MeasurableSet bad := MeasurableSet.iUnion fun k =>
    measurableSet_hasPathHistoryIn φ (k+1) 0 _ (measurableSet_firstDownCrossingHistory l u _)
  have hco (k : ℕ) : MeasurableSet (corridor k) := by
    simpa only [corridor, Set.ofPred_forall, Set.ofPred_and] using
      MeasurableSet.iInter fun j : Fin (k+1) =>
        (measurableSet_le measurable_const (measurable_pi_apply j)).inter
          (measurableSet_le (measurable_pi_apply j) measurable_const)
  have hc (k : ℕ) : Measurable (count k) :=
    pathGeneration_measurable φ k (measurable_const.indicator (hco k)) 0
  have hcap0 (k : ℕ) : cap k ≠ 0 := by dsimp [cap]; positivity
  have hcapTop (k : ℕ) : cap k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm' : (A.card:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a*(h0-2*ε))) := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hm
  have hcross : (offspringFieldLaw μ) bad ≤
      (n:ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(-h0+ε+η))) := hn.1
  have hcount (k : ℕ) (hk : k ≤ n) :
      (∫⁻ f, count k f ∂offspringFieldLaw μ) ≤
        ENNReal.ofReal (Real.exp (a*(-h0+ε+(upper-lower) (t k)+η))) := hn.2 k hk
  change _ ≤ ((2*n+1:ℕ):ℝ≥0∞)*e
  refine (measure_finsetRootUnion_and_countOverload_le μ A n bad hb count hc cap hcap0 hcapTop).trans ?_
  have hcros' : (A.card:ℝ≥0∞)*(offspringFieldLaw μ) bad ≤ (n:ℝ≥0∞)*e := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (a*(h0-2*ε))) *
        ((n:ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(-h0+ε+η)))) := mul_le_mul' hm' hcross
      _ = (n:ℝ≥0∞)*e := by
        rw [← mul_assoc, mul_comm _ (n:ℝ≥0∞), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add]
        congr 3
        ring
  have hck (k : Fin (n+1)) :
      (A.card:ℝ≥0∞)*(∫⁻ f, count k f ∂offspringFieldLaw μ)/cap k ≤ e := by
    apply (ENNReal.div_le_iff (hcap0 k) (hcapTop k)).2
    refine (mul_le_mul' hm' (hcount k (by omega))).trans ?_
    dsimp [e, cap]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact le_rfl
  calc
    _ ≤ (n:ℝ≥0∞)*e + ∑ _k : Fin (n+1), e :=
      add_le_add hcros' (Finset.sum_le_sum fun k _ => hck k)
    _ = ((2*n+1:ℕ):ℝ≥0∞)*e := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring


/-- The forest crossing and terminal sublevel overload bound at cubic scale. -/
theorem eventually_measure_finsetForestTerminalOverload_le_exp_at_cubic_scale
    {Root ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b M η : ℝ) (hη : 0 < η)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset Root), (A.card:ℝ) ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*M) →
      ∀ k ≤ n, ∀ x : ℝ,
      let a := (n:ℝ)^(1/3:ℝ)
      let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
      let l := fun j : ℕ => a * lower (t j)
      let u := fun j : ℕ => a * upper (t j)
      let bad := ⋃ j : Fin n, hasPathHistoryIn (ι:=ι) φ (j+1) 0
        (firstDownCrossingHistory l u (j+1))
      let count := pathGeneration (ι:=ι) φ k
          ({p : Fin (k+1) → ℝ | (∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j) ∧
            p (Fin.last k) ≤ a*x}.indicator (fun _ => (1 : ℝ≥0∞))) 0
      let cap := ENNReal.ofReal (Real.exp (a*(x-lower (t k))))
      (stepFieldLaw (Root:=Root) μ)
        ((⋃ r : A, {field | field r.1 ∈ bad}) ∪
          {field | cap ≤ ∑ r ∈ A, count (field r)}) ≤
        ((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(M+b+η))) := by
  filter_upwards [eventually_crossing_and_corridorCount_le_exp_at_cubic_scale
    φ μ hboundary hcenter hvar hEscape lower upper hw b hbalance hη,
    eventually_corridorTerminalCount_le_exp_at_cubic_scale φ μ hboundary hcenter hvar hEscape
      lower upper hw hη, eventually_gt_atTop (0:ℕ)] with n hn hcnt hn0
  intro A hm k hk x
  dsimp only
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let l := fun j : ℕ => a * lower (t j)
  let u := fun j : ℕ => a * upper (t j)
  let bad := ⋃ j : Fin n, hasPathHistoryIn (ι:=ι) φ (j+1) 0
    (firstDownCrossingHistory l u (j+1))
  let corridor := {p : Fin (k+1) → ℝ | (∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j) ∧
    p (Fin.last k) ≤ a*x}
  let count := pathGeneration (ι:=ι) φ k (corridor.indicator (fun _ => (1:ℝ≥0∞))) 0
  let cap := ENNReal.ofReal (Real.exp (a*(x-lower (t k))))
  let e := ENNReal.ofReal (Real.exp (a*(M+b+η)))
  have hb : MeasurableSet bad := MeasurableSet.iUnion fun j =>
    measurableSet_hasPathHistoryIn φ (j+1) 0 _ (measurableSet_firstDownCrossingHistory l u _)
  have hbase : MeasurableSet {p : Fin (k+1) → ℝ | ∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      MeasurableSet.iInter fun j : Fin (k+1) =>
        (measurableSet_le measurable_const (measurable_pi_apply j)).inter
          (measurableSet_le (measurable_pi_apply j) measurable_const)
  have hc : MeasurableSet corridor :=
    hbase.inter (measurableSet_le (measurable_pi_apply (Fin.last k)) measurable_const)
  have hcount : Measurable count := pathGeneration_measurable φ k
    (measurable_const.indicator hc) 0
  have hcap0 : cap ≠ 0 := by dsimp [cap]; positivity
  have hm' : (A.card:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a*M)) := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hm
  have hcross : (offspringFieldLaw μ) bad ≤ (n:ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(b+η))) := hn.1
  have ht : (t k:ℝ) = (k:ℝ)/n := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨by positivity, (div_le_one (by exact_mod_cast hn0)).2 (by exact_mod_cast hk)⟩)
  have hcount' : (∫⁻ f, count f ∂offspringFieldLaw μ) ≤
      ENNReal.ofReal (Real.exp (a*(x-lower (t k)+b+η))) := by
    refine (hcnt k hk x).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hbalance (t k), ht]
    dsimp [a]
    ring_nf
    exact le_rfl
  have h := measure_finsetRootUnion_and_countOverload_le μ A 0 bad hb
    (fun _ => count) (fun _ => hcount) (fun _ => cap) (fun _ => hcap0)
    (fun _ => ENNReal.ofReal_ne_top)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.reduceAdd, one_nsmul, Set.iUnion_const] at h
  change _ ≤ ((n+1:ℕ):ℝ≥0∞)*e
  refine h.trans ?_
  have hcros' : (A.card:ℝ≥0∞)*(offspringFieldLaw μ) bad ≤ (n:ℝ≥0∞)*e := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (a*M)) * ((n:ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(b+η)))) :=
        mul_le_mul' hm' hcross
      _ = (n:ℝ≥0∞)*e := by
        rw [← mul_assoc, mul_comm _ (n:ℝ≥0∞), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add]
        congr 3
        ring
  have hck : (A.card:ℝ≥0∞)*(∫⁻ f, count f ∂offspringFieldLaw μ)/cap ≤ e := by
    apply (ENNReal.div_le_iff hcap0 ENNReal.ofReal_ne_top).2
    refine (mul_le_mul' hm' hcount').trans ?_
    dsimp [e, cap]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact le_rfl
  calc
    _ ≤ (n:ℝ≥0∞)*e + e := add_le_add hcros' hck
    _ = ((n+1:ℕ):ℝ≥0∞)*e := by push_cast; ring



namespace CausalPopulation
theorem size_le_finsetRootSum_closedCorridorCount_of_no_firstDownCrossing
    {Root ι X : Type*} [Countable ι] [MeasurableSpace X]
    [MeasurableSpace (RootIndexed.TreeNode Root ι)]
    (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root ι X) Root ι X
      (RootIndexed.stepFiltration (Root:=Root) (α:=ι) (X:=X)) id)
    (hfinite : Q.FiniteSlices) (A : Finset Root) (φ : Potential X) (n N : ℕ) (hn : n ≤ N)
    (field : RootIndexed.StepField Root ι X)
    (lower upper : ℕ → ℝ) (hstart : lower 0 < 0)
    (hupper : ∀ k ≤ n, ∀ q ∈ Q k field,
      pathHistory φ k 0 (field q.1) q.2 ⟨k, Nat.lt_succ_self _⟩ ≤ upper k)
    (hroot : ∀ q ∈ Q n field, q.1 ∈ A)
    (hno : ∀ r ∈ A, field r ∉ ⋃ k : Fin N, hasPathHistoryIn (ι:=ι) φ (k+1) 0
      (firstDownCrossingHistory lower upper (k+1))) :
    Q.size n field ≤ ∑ r ∈ A, pathGeneration (ι:=ι) φ n
      ({p : Fin (n+1) → ℝ | ∀ j : Fin (n+1), lower j ≤ p j ∧ p j ≤ upper j}.indicator
      (fun _ => (1:ℝ≥0∞))) 0 (field r) := by
  apply size_le_sum_pathGeneration_of_pathPayoff_ge_one Q hfinite A φ n (fun _ => 0) field
  · exact hroot
  · intro q hq
    have hdepth := Q.depth n field q hq
    have hs := Q.surviveAlong_of_mem hq
    have hup (j : Fin (n+1)) : pathHistory φ n 0 (field q.1) q.2 j ≤ upper j := by
      have hmem := Q.prefix_mem_of_mem hq (k:=j.val) (by omega)
      have h := hupper j (by omega) (q.1, q.2.take j) hmem
      simpa only [pathHistory, List.take_take, Nat.min_self] using h
    have hno' : field q.1 ∉ ⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
        (firstDownCrossingHistory lower upper (k+1)) := by
      intro hm
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
      apply hno q.1 (hroot q hq)
      exact Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hk⟩
    have hpath := pathHistory_mem_openLowerClosedUpper_of_no_firstDownCrossing φ n 0 lower upper
      hstart (field q.1) q.2 hdepth hs hup hno'
    have hm : pathHistory φ n 0 (field q.1) q.2 ∈
        {p : Fin (n + 1) → ℝ | ∀ j : Fin (n + 1), lower j ≤ p j ∧ p j ≤ upper j} :=
      fun j => ⟨(hpath j).1.le, (hpath j).2⟩
    simpa only [Set.indicator_of_mem hm] using (le_rfl : (1 : ℝ≥0∞) ≤ 1)


/-- A selected terminal subfamily with no lower crossing has its count bounded by the corridor payoff. -/
theorem card_le_finsetRootSum_terminalCorridorCount_of_no_firstDownCrossing
    {Root ι X : Type*} [Countable ι] [MeasurableSpace X]
    [MeasurableSpace (RootIndexed.TreeNode Root ι)]
    (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root ι X) Root ι X
      (RootIndexed.stepFiltration (Root:=Root) (α:=ι) (X:=X)) id)
    (A : Finset Root) (φ : Potential X) (n N : ℕ) (hn : n ≤ N)
    (field : RootIndexed.StepField Root ι X)
    (lower upper : ℕ → ℝ) (hstart : lower 0 < 0)
    (hupper : ∀ k ≤ n, ∀ q ∈ Q k field,
      pathHistory φ k 0 (field q.1) q.2 ⟨k, Nat.lt_succ_self _⟩ ≤ upper k)
    (particles : Finset (RootIndexed.TreeNode Root ι))
    (hselected : ∀ q ∈ particles, q ∈ Q n field)
    (hroot : ∀ q ∈ particles, q.1 ∈ A)
    (x : ℝ) (hend : ∀ q ∈ particles,
      pathHistory φ n 0 (field q.1) q.2 (Fin.last n) ≤ x)
    (hno : ∀ r ∈ A, field r ∉ ⋃ k : Fin N, hasPathHistoryIn (ι:=ι) φ (k+1) 0
      (firstDownCrossingHistory lower upper (k+1))) :
    (particles.card : ENNReal) ≤ ∑ r ∈ A, pathGeneration (ι:=ι) φ n
      ({p : Fin (n+1) → ℝ | (∀ j : Fin (n+1), lower j ≤ p j ∧ p j ≤ upper j) ∧
        p (Fin.last n) ≤ x}.indicator
      (fun _ => (1:ℝ≥0∞))) 0 (field r) := by
  apply card_le_sum_pathGeneration_of_pathPayoff_ge_one Q A φ n (fun _ => 0) field particles hselected
  · exact hroot
  · intro q hq
    have hqP := hselected q hq
    have hdepth := Q.depth n field q hqP
    have hs := Q.surviveAlong_of_mem hqP
    have hup (j : Fin (n+1)) : pathHistory φ n 0 (field q.1) q.2 j ≤ upper j := by
      have hmem := Q.prefix_mem_of_mem hqP (k:=j.val) (by omega)
      have h := hupper j (by omega) (q.1, q.2.take j) hmem
      simpa only [pathHistory, List.take_take, Nat.min_self] using h
    have hno' : field q.1 ∉ ⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
        (firstDownCrossingHistory lower upper (k+1)) := by
      intro hm
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
      apply hno q.1 (hroot q hq)
      exact Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hk⟩
    have hpath := pathHistory_mem_openLowerClosedUpper_of_no_firstDownCrossing φ n 0 lower upper
      hstart (field q.1) q.2 hdepth hs hup hno'
    have hm : pathHistory φ n 0 (field q.1) q.2 ∈
        {p : Fin (n + 1) → ℝ | (∀ j : Fin (n + 1), lower j ≤ p j ∧ p j ≤ upper j) ∧
          p (Fin.last n) ≤ x} :=
      ⟨fun j => ⟨(hpath j).1.le, (hpath j).2⟩, hend q hq⟩
    simpa only [Set.indicator_of_mem hm] using (le_rfl : (1 : ℝ≥0∞) ≤ 1)


/-- The actual terminal subfamily of any guarded causal population inherits the forest overload bound. -/
theorem eventually_measure_finsetRootSelectedTerminalOverload_le_exp_at_cubic_scale
    {Root ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b M η : ℝ) (hη : 0 < η) (hstart : lower 0 < 0)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset Root), (A.card:ℝ) ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*M) →
      ∀ k ≤ n, ∀ x : ℝ,
      ∀ [MeasurableSpace (RootIndexed.TreeNode Root ι)]
      (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root ι X) Root ι X
        (RootIndexed.stepFiltration (Root:=Root) (α:=ι) (X:=X)) id)
      (family : RootIndexed.StepField Root ι X → Finset (RootIndexed.TreeNode Root ι)),
      (∀ field j, j ≤ k → ∀ q ∈ Q j field,
        pathHistory φ j 0 (field q.1) q.2 ⟨j,Nat.lt_succ_self _⟩ ≤
          (n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))) →
      (∀ field q, q ∈ family field → q ∈ Q k field ∧ q.1 ∈ A ∧
        pathHistory φ k 0 (field q.1) q.2 (Fin.last k) ≤ (n:ℝ)^(1/3:ℝ)*x) →
      (RootIndexed.stepFieldLaw (Root:=Root) μ)
        {field | ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*
          (x-lower (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))))) ≤ ((family field).card:ENNReal)} ≤
        ((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(M+b+η))) := by
  filter_upwards [eventually_measure_finsetForestTerminalOverload_le_exp_at_cubic_scale
    φ μ hboundary hcenter hvar hEscape lower upper hw b M η hη hbalance,
    eventually_gt_atTop (0:ℕ)] with n hn hn0
  intro A hm k hk x inst Q family hupper hfamily
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let l := fun j : ℕ => a * lower (t j)
  let u := fun j : ℕ => a * upper (t j)
  let bad := ⋃ j : Fin n, hasPathHistoryIn (ι:=ι) φ (j+1) 0
    (firstDownCrossingHistory l u (j+1))
  let count := pathGeneration (ι:=ι) φ k
    ({p : Fin (k+1) → ℝ | (∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j) ∧
      p (Fin.last k) ≤ a*x}.indicator (fun _ => (1 : ℝ≥0∞))) 0
  let cap := ENNReal.ofReal (Real.exp (a*(x-lower (t k))))
  have h := hn A hm k hk x
  refine (measure_mono (t := (⋃ r : A, {field | field r.1 ∈ bad}) ∪
    {field | cap ≤ ∑ r ∈ A, count (field r)}) ?_).trans h
  intro ω hω
  by_cases hbad : ω ∈ ⋃ r : A, {field | field r.1 ∈ bad}
  · exact Or.inl hbad
  · apply Or.inr
    have hno (r : Root) (hr : r ∈ A) : ω r ∉ bad := by
      intro hb
      exact hbad (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,hb⟩)
    have ht0 : t 0 = 0 := by
      apply Subtype.ext
      simp [t,Set.projIcc_of_mem, Set.mem_Icc]
    have hl0 : l 0 < 0 := by
      simp only [l, ht0]
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by exact_mod_cast hn0) _) hstart
    refine hω.trans (card_le_finsetRootSum_terminalCorridorCount_of_no_firstDownCrossing
      Q A φ k n hk ω l u hl0 (hupper ω) (family ω) ?_ ?_ (a*x) ?_ hno)
    · intro q hq; exact (hfamily ω q hq).1
    · intro q hq; exact (hfamily ω q hq).2.1
    · intro q hq; exact (hfamily ω q hq).2.2


theorem eventually_measure_finsetRootSelectedCapacityOverload_le_exp_at_cubic_scale
    {Root ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h0 ε η : ℝ) (hη : 0 < η) (hstart : lower 0 < 0)
    (hbalance : ∀ t : unitInterval, lower t = -h0+ε + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Root, (A.card:ℝ) ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*(h0-2*ε)) →
      ∀ [MeasurableSpace (RootIndexed.TreeNode Root ι)]
      (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root ι X) Root ι X
        (RootIndexed.stepFiltration (Root:=Root) (α:=ι) (X:=X)) id),
      Q.FiniteSlices →
      (∀ field k, ∀ q ∈ Q k field, q.1 ∈ A) →
      (∀ field k, k ≤ n → ∀ q ∈ Q k field,
        pathHistory φ k 0 (field q.1) q.2 ⟨k,Nat.lt_succ_self _⟩ ≤
          (n:ℝ)^(1/3:ℝ)*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))) →
      (RootIndexed.stepFieldLaw (Root:=Root) μ)
        {field | ∃ k ≤ n, (⌊Real.exp ((n:ℝ)^(1/3:ℝ)*
          (upper-lower) (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊ : ℝ≥0∞) < Q.size k field} ≤
        ((2*n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε+η))) := by
  filter_upwards [RootIndexed.eventually_measure_finsetForestCorridorOverload_le_exp_at_cubic_scale
      φ μ hboundary hcenter hvar hEscape lower upper hw h0 ε η hη hbalance,
      eventually_gt_atTop (0:ℕ)] with n hn hnpos
  intro A hm inst Q hf hroot hterminal
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let l := fun j : ℕ => a * lower (t j)
  let u := fun j : ℕ => a * upper (t j)
  let bad := ⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
      (firstDownCrossingHistory l u (k+1))
  let corridor := fun k : ℕ => {p : Fin (k+1) → ℝ | ∀ j : Fin (k+1), l j ≤ p j ∧ p j ≤ u j}
  let count := fun k : ℕ => pathGeneration (ι:=ι) φ k
      ((corridor k).indicator (fun _ => (1:ℝ≥0∞))) 0
  let cap := fun k : ℕ => ENNReal.ofReal (Real.exp (a*((upper-lower) (t k))))
  have h := hn A hm
  refine (measure_mono (t := (⋃ r : A, {field | field r.1 ∈ bad}) ∪
          ⋃ k : Fin (n+1), {field | cap k ≤ ∑ r ∈ A, count k (field r)}) ?_).trans h
  intro field hfield
  obtain ⟨k,hkn,hk⟩ := hfield
  by_cases hb : field ∈ ⋃ r : A, {field | field r.1 ∈ bad}
  · exact Or.inl hb
  · apply Or.inr
    have hno (r : Root) (hrA : r ∈ A) : field r ∉ bad := by
      intro hr
      exact hb (Set.mem_iUnion.mpr ⟨⟨r,hrA⟩,hr⟩)
    have ha : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
    have hl0 : l 0 < 0 := by
      have ht0 : t 0 = 0 := by
        apply Subtype.ext
        simp [t, Set.projIcc_of_mem, Set.mem_Icc]
      simp only [l, ht0]
      exact mul_neg_of_pos_of_neg ha hstart
    have hsize := size_le_finsetRootSum_closedCorridorCount_of_no_firstDownCrossing Q hf A φ k n hkn
      field l u hl0 (fun j hj q hq => hterminal field j (hj.trans hkn) q hq) (hroot field k) hno
    have hcard : Q.size k field = ((hf.toFinset k field).card : ENNReal) := by
      change (Q k field).encard.toENNReal = _
      have he := congrArg ENat.toENNReal (Set.Finite.encard_eq_coe_toFinset_card (hf k field))
      simpa only [FiniteSlices.toFinset, ENat.toENNReal_coe] using he
    rw [hcard] at hk
    have hnat : ⌊Real.exp (a*((upper-lower) (t k)))⌋₊ < (hf.toFinset k field).card := by
      exact_mod_cast hk
    have hreal : Real.exp (a*((upper-lower) (t k))) < ((hf.toFinset k field).card : ℝ) :=
      (Nat.floor_lt (Real.exp_nonneg _)).mp hnat
    have hcap : cap k ≤ Q.size k field := by
      rw [hcard]
      change ENNReal.ofReal (Real.exp (a*((upper-lower) (t k)))) ≤ _
      simpa using ENNReal.ofReal_le_ofReal hreal.le
    exact Set.mem_iUnion.mpr ⟨⟨k,by omega⟩, hcap.trans hsize⟩


attribute [local instance] Classical.propDecidable Classical.decEq

theorem exists_eventually_measure_finsetRootPositionSublevelCapacityOverload_le_exp_at_cubic_scale
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization (⟨id,measurable_id⟩ : Potential ℝ) μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (h : C(unitInterval, ℝ)) (hh : ∀ t, 0 < h t)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < h 0 / 2) :
    ∃ upper : C(unitInterval,ℝ),
      (∀ t : unitInterval, upper t = -h 0 + ε + h t +
        Real.pi^2/2 * (∫ s in (0:ℝ)..(t:ℝ),
          h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) *
          (∫ x, x^2 ∂tiltedPotentialLaw (⟨id,measurable_id⟩ : Potential ℝ) (-1) μ)) ∧
      ∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let m := ⌊Real.exp (a*(h 0-2*ε))⌋₊
        let threshold := fun k : ℕ => a*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))
        let init := RootIndexed.initialPopulation (α:=ℕ) (Finset.range m)
        let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
        let hf := @RootIndexed.locallyFinitePositionSublevel_finite (ℕ) ℕ
          (@instDecidableEqProd (ℕ) (TreeNode ℕ) (Classical.decEq (ℕ))
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold
        (RootIndexed.stepFieldLaw (Root:=ℕ) μ)
          {field | ∃ k ≤ n, ⌊Real.exp (a*h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊ <
            (selectedBy init keep hf k field).card} ≤
        ((2*n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (a*(-ε/2))) := by
  classical
  let φ : Potential ℝ := ⟨id,measurable_id⟩
  let σ₂ := ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ
  let b := -h 0+ε
  let C := Real.pi^2/2 * σ₂
  obtain ⟨lower,upper,hw,hwidth,hl0,hu0,hbal⟩ := exists_integrated_corridorBounds h hh b C
  have hbal' (t : unitInterval) : lower t = -h 0+ε + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) * σ₂ := by
    rw [hbal]
    dsimp [b,C]
    ring
  refine ⟨upper, ?_, ?_⟩
  · intro t
    have hd : (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
         (Set.projIcc 0 1 zero_le_one s)) =
        ∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x _
      change (upper (Set.projIcc 0 1 zero_le_one x) - lower (Set.projIcc 0 1 zero_le_one x))^(-(2:ℝ)) = _
      rw [hwidth]
    have hu := hwidth t
    have hl := hbal' t
    rw [hd] at hl
    linarith
  · have hstart : lower 0 < 0 := by rw [hl0]; dsimp [b]; linarith
    filter_upwards [eventually_measure_finsetRootSelectedCapacityOverload_le_exp_at_cubic_scale
      φ μ hboundary hcenter hvar hEscape lower upper hw (h 0) ε (ε/2) (by positivity)
      hstart hbal', eventually_gt_atTop (0:ℕ)] with n hn hnpos
    dsimp only
    let a := (n:ℝ)^(1/3:ℝ)
    let m := ⌊Real.exp (a*(h 0-2*ε))⌋₊
    let threshold := fun k : ℕ => a*upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))
    let init := RootIndexed.initialPopulation (α:=ℕ) (Finset.range m)
    let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
    let hf := @RootIndexed.locallyFinitePositionSublevel_finite (ℕ) ℕ
          (@instDecidableEqProd (ℕ) (TreeNode ℕ) (Classical.decEq (ℕ))
            (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold
    let hinit : ∀ q ∈ init, q.2.length = 0 := by simp [init,RootIndexed.mem_initialPopulation_iff]
    let hk := RootIndexed.locallyFinitePositionSublevel_adapted (α:=ℕ) (fun _ : ℕ => 0) threshold
    let Q := ofPredicate init hinit keep hf hk
    have hQ := ofPredicate_finiteSlices init hinit keep hf hk
    have hm : (m:ℝ) ≤ Real.exp (a*(h 0-2*ε)) := Nat.floor_le (Real.exp_nonneg _)
    have hterminal (field : RootIndexed.StepField (ℕ) ℕ ℝ) (k : ℕ) (_ : k ≤ n)
        (q : RootIndexed.TreeNode (ℕ) ℕ) (hq : q ∈ Q k field) :
        pathHistory φ k 0 (field q.1) q.2 ⟨k,Nat.lt_succ_self _⟩ ≤ threshold k := by
      cases k with
      | zero =>
        rw [pathHistory_zero]
        have ht0 : Set.projIcc 0 1 zero_le_one ((0:ℝ)/(n:ℝ)) = (0:unitInterval) := by
          apply Subtype.ext
          simp
        simp only [threshold, Nat.cast_zero]
        rw [ht0,hu0]
        have he : b + h 0 = ε := by dsimp [b]; ring
        rw [he]
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hε.le
      | succ k =>
        have hd := Q.depth (k+1) field q hq
        have hq' : q ∈ selectedBy init keep hf (k+1) field := hq
        have hp := (keep_of_mem_selectedBy_succ init keep hf hq').2
        change observedPositionAtGeneration (fun _ : ℕ => 0) id id (k+1) field q ≤ threshold (k+1) at hp
        change pathHistory (⟨id,measurable_id⟩ : Potential ℝ) (k+1)
          ((fun _ : ℕ => (0:ℝ)) q.1) (field q.1) q.2 _ ≤ _
        have he := pathHistory_eq_positionAtGeneration (fun _ : ℕ => (0:ℝ)) id measurable_id
          (k+1) field q hd ⟨k+1,Nat.lt_succ_self _⟩
        rw [he]
        simpa only [RootIndexed.observedPositionAtGeneration, id_eq, Fin.val_mk, ← hd, List.take_length] using hp
    have hroot (field : RootIndexed.StepField ℕ ℕ ℝ) (k : ℕ)
        (q : RootIndexed.TreeNode ℕ ℕ) (hq : q ∈ Q k field) : q.1 ∈ Finset.range m := by
      have hp := Q.prefix_mem_of_mem hq (k := 0) (Nat.zero_le k)
      have hp' : ((q.1, []) : RootIndexed.TreeNode ℕ ℕ) ∈ init := by
        change (q.1, q.2.take 0) ∈ selectedBy init keep hf 0 field at hp
        simpa only [List.take_zero, selectedBy] using hp
      obtain ⟨r, hr, he⟩ := RootIndexed.mem_initialPopulation_iff.mp hp'
      have he' : q.1 = r := congrArg Prod.fst he
      rwa [he']
    have hm' : ((Finset.range m).card : ℝ) ≤ Real.exp (a*(h 0-2*ε)) := by simpa using hm
    have hres := hn (Finset.range m) hm' Q hQ hroot hterminal
    have hcoef : -ε+ε/2 = -ε/2 := by ring
    rw [hcoef] at hres
    refine (measure_mono (t := _) ?_).trans hres
    intro field hfield
    obtain ⟨k,hkn,hk⟩ := hfield
    refine ⟨k,hkn,?_⟩
    have hcw : (upper-lower) (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) =
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) := hwidth _
    rw [hcw]
    have hsize : Q.size k field = ((selectedBy init keep hf k field).card:ENNReal) := by
      change (↑(selectedBy init keep hf k field) : Set (RootIndexed.TreeNode (ℕ) ℕ)).encard.toENNReal = _
      simp
    rw [hsize]
    exact_mod_cast hk


/-- A large-root guarded population cannot contain too many particles below a terminal cutoff. -/
theorem exists_eventually_measure_large_root_guarded_terminal_overload
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      ∃ lower : C(unitInterval, ℝ),
      (∀ t : unitInterval, -h 0-η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) < lower t) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ x : ℝ,
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
          ENNReal.ofReal (Real.exp (a*(x-lower (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))))) ≤
           (((K k field).filter (fun q =>
              (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*x)).card : ENNReal)} ≤
        ((n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp (a*(-ε/2))) := by
  let c := Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
  obtain ⟨ε,hε,hε4,hεh,h4ε,l,u,hw,hl0,hu0,hbal,hupper,hlower⟩ :=
    exists_enclosing_corridor_for_large_roots h hpos (c:=c) (by dsimp [c]; positivity) hη
  refine ⟨ε,hε,hε4,hεh,h4ε,l,hlower,?_⟩
  have hbal' (t : unitInterval) : l t = -h 0-3*ε + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 l u
         (Set.projIcc 0 1 zero_le_one s)) *
      (∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ) := by
    rw [hbal]
    dsimp [c]
    ring
  have hstart : l 0 < 0 := by rw [hl0]; linarith [hpos 0]
  filter_upwards [eventually_measure_finsetRootSelectedTerminalOverload_le_exp_at_cubic_scale
    (Root := ℕ) realPotential μ hb hcenter hvar hEscape l u hw (-h 0-3*ε) (h 0+2*ε) (ε/2)
    (by positivity) hstart hbal'] with n hn
  intro k hk x
  dsimp only
  let a := (n:ℝ)^(1/3:ℝ)
  let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
  let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          c * (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  let init := RootIndexed.initialPopulation (α:=ℕ) A
  let keep := RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold
  let hf := @RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
    (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
      (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold
  let hinit : ∀ q ∈ init, q.2.length = 0 := by simp [init,RootIndexed.mem_initialPopulation_iff]
  let hk' := RootIndexed.locallyFinitePositionSublevel_adapted (α:=ℕ) (fun _ : ℕ => 0) threshold
  let Q := ofPredicate init hinit keep hf hk'
  let T := fun field : RootIndexed.StepField ℕ ℕ ℝ =>
    (selectedBy init keep hf k field).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*x)
  have hA : (A.card:ℝ) ≤ Real.exp (a*(h 0+2*ε)) := by
    simpa [A] using Nat.floor_le (Real.exp_nonneg (a*(h 0+2*ε)))
  have hterm (field : RootIndexed.StepField ℕ ℕ ℝ) (j : ℕ) (_ : j ≤ k)
      (q : RootIndexed.TreeNode ℕ ℕ) (hq : q ∈ Q j field) :
      pathHistory realPotential j 0 (field q.1) q.2 ⟨j,Nat.lt_succ_self _⟩ ≤
        a*u (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) := by
    cases j with
    | zero =>
      rw [pathHistory_zero]
      have ht0 : Set.projIcc 0 1 zero_le_one ((0:ℝ)/(n:ℝ)) = (0:unitInterval) := by
        apply Subtype.ext
        simp
      rw [Nat.cast_zero,ht0,hu0]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hε.le
    | succ j =>
      have hd := Q.depth (j+1) field q hq
      have hq' : q ∈ selectedBy init keep hf (j+1) field := hq
      have hp := (keep_of_mem_selectedBy_succ init keep hf hq').2
      change observedPositionAtGeneration (fun _ : ℕ => 0) id id (j+1) field q ≤ threshold (j+1) at hp
      have hpath : pathHistory realPotential (j+1) 0 (field q.1) q.2 ⟨j+1,Nat.lt_succ_self _⟩ ≤ threshold (j+1) := by
        change pathHistory (⟨id,measurable_id⟩ : Potential ℝ) (j+1)
          ((fun _ : ℕ => (0:ℝ)) q.1) (field q.1) q.2 _ ≤ _
        rw [pathHistory_eq_positionAtGeneration (fun _ : ℕ => (0:ℝ)) id measurable_id
          (j+1) field q hd ⟨j+1,Nat.lt_succ_self _⟩]
        simpa only [RootIndexed.observedPositionAtGeneration, id_eq, Fin.val_mk, ← hd, List.take_length] using hp
      exact hpath.trans (mul_le_mul_of_nonneg_left (hupper _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hfamily (field : RootIndexed.StepField ℕ ℕ ℝ) (q : RootIndexed.TreeNode ℕ ℕ) (hq : q ∈ T field) :
      q ∈ Q k field ∧ q.1 ∈ A ∧ pathHistory realPotential k 0 (field q.1) q.2 (Fin.last k) ≤ a*x := by
    obtain ⟨hq',hx⟩ := Finset.mem_filter.mp hq
    have hqP : q ∈ Q k field := hq'
    refine ⟨hqP,?_,?_⟩
    · have hp := Q.prefix_mem_of_mem hqP (k:=0) (Nat.zero_le k)
      have hp' : ((q.1, []) : RootIndexed.TreeNode ℕ ℕ) ∈ init := by
        change (q.1,q.2.take 0) ∈ selectedBy init keep hf 0 field at hp
        simpa only [List.take_zero,selectedBy] using hp
      obtain ⟨r,hr,he⟩ := RootIndexed.mem_initialPopulation_iff.mp hp'
      have he' : q.1 = r := congrArg Prod.fst he
      rwa [he']
    · change pathHistory realPotential k 0 (field q.1) q.2 ⟨k,Nat.lt_succ_self _⟩ ≤ a*x
      rw [pathHistory_last realPotential k 0 (field q.1) q.2 (Q.depth k field q hqP)]
      simpa [RootIndexed.BranchingWalk.ofStepField,RootIndexed.BranchingWalk.position,
        Spine.pathPotential,RootIndexed.position,RootIndexed.displace,realPotential] using hx
  have hres := hn A hA k hk x Q T hterm hfamily
  have he : h 0+2*ε+(-h 0-3*ε)+ε/2 = -ε/2 := by ring
  rw [he] at hres
  exact hres


/-- Summable terminal overload bounds yield an almost sure guarded count estimate. -/
theorem exists_tsum_measure_large_root_guarded_horizon_overload_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) (H : ℕ → ℕ) (hH : ∀ᶠ n in atTop, H n ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      ∃ lower : C(unitInterval, ℝ),
      (∀ t : unitInterval, -h 0-η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) < lower t) ∧
      ∀ x : ℕ → ℝ, (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        ¬ (((K (H n) field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*x n)).card : ENNReal) <
        ENNReal.ofReal (Real.exp (a*(x n-lower (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n)))))}) ≠ ∞ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,l,hl,hbound⟩ :=
    exists_eventually_measure_large_root_guarded_terminal_overload μ hb hcenter hvar hEscape h hpos η hη
  refine ⟨ε,hε,hε4,hεh,h4ε,l,hl,?_⟩
  intro x
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let A := fun n : ℕ => Finset.range ⌊Real.exp (a n*(h 0+2*ε))⌋₊
  let threshold := fun n j : ℕ => a n * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
  let K := fun n : ℕ => RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) (A n))
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) (threshold n))
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) (threshold n))
  let B := fun n : ℕ => {field : RootIndexed.StepField ℕ ℕ ℝ |
    ENNReal.ofReal (Real.exp (a n*(x n-l (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))))) ≤
    (((K n (H n) field).filter (fun q =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a n*x n)).card : ENNReal)}
  have hsum : Summable (fun n : ℕ => Q.real (B n)) := by
    apply (BranchProc.Asymptotics.summable_linear_mul_exp_neg_cubicRoot (show 0 < ε/2 by positivity)).of_norm_bounded_eventually_nat
    filter_upwards [hbound,hH] with n hn hHn
    have he : Q (B n) ≤ ((n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp (a n*(-ε/2))) :=
      hn (H n) hHn (x n)
    have hf : ((n+1:ℕ):ENNReal)*ENNReal.ofReal (Real.exp (a n*(-ε/2))) =
      ENNReal.ofReal (((n+1:ℕ):ℝ)*Real.exp (-ε/2*a n)) := by
      rw [show a n*(-ε/2) = -ε/2*a n by ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [hf] at he
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hr := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr he
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    refine hr.trans ?_
    push_cast
    dsimp [a]
    rw [show -(ε/2) = -ε/2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (Real.exp_nonneg _)
  have hfinite : (∑' n, Q (B n)) ≠ ∞ := by
    convert hsum.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := B n)).symm
  simpa only [not_lt] using hfinite



theorem exists_tsum_measure_large_root_guarded_terminal_overload_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      ∃ lower : C(unitInterval, ℝ),
      (∀ t : unitInterval, -h 0-η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) < lower t) ∧
      ∀ x : ℝ, (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        ¬ (((K n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*x)).card : ENNReal) <
        ENNReal.ofReal (Real.exp (a*(x-lower (Set.projIcc 0 1 zero_le_one ((n:ℝ)/n)))))}) ≠ ∞ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,l,hl,hbound⟩ :=
    exists_tsum_measure_large_root_guarded_horizon_overload_ne_top μ hb hcenter hvar hEscape h hpos η hη id
      (Eventually.of_forall fun _ => le_rfl)
  refine ⟨ε,hε,hε4,hεh,h4ε,l,hl,?_⟩
  intro x
  exact hbound (fun _ => x)

theorem exists_ae_eventually_large_root_guarded_terminal_underload
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      ∃ lower : C(unitInterval, ℝ),
      (∀ t : unitInterval, -h 0-η +
        (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) < lower t) ∧
      ∀ x : ℝ, ∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        (((K n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*x)).card : ENNReal) <
        ENNReal.ofReal (Real.exp (a*(x-lower (Set.projIcc 0 1 zero_le_one ((n:ℝ)/n))))) := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,l,hl,hbound⟩ :=
    exists_tsum_measure_large_root_guarded_terminal_overload_ne_top μ hb hcenter hvar hEscape h hpos η hη
  refine ⟨ε,hε,hε4,hεh,h4ε,l,hl,?_⟩
  intro x
  filter_upwards [ae_eventually_notMem (hbound x)] with field hf
  filter_upwards [hf] with n hn
  exact not_not.mp hn

theorem exists_tsum_measure_large_root_guarded_horizon_failure_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) (H : ℕ → ℕ) (hH : ∀ᶠ n in atTop, H n ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        let t := Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n)
        let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
        ¬ (((K (H n) field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*(g-η))).card = 0 ∧
        ((K (H n) field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*(g+h t-η))).card <
          ⌊Real.exp (a*h t)⌋₊)}) ≠ ∞ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,l,hl,hbound⟩ :=
    exists_tsum_measure_large_root_guarded_horizon_overload_ne_top μ hb hcenter hvar hEscape h hpos
      (η/2) (by positivity) H hH
  refine ⟨ε,hε,hε4,hεh,by linarith,?_⟩
  let t := fun n : ℕ => Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n)
  let g := fun n : ℕ => -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((t n):ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  have hl1 (n : ℕ) : g n-η/2 < l (t n) := by
    have hl' := hl (t n)
    dsimp only [g]
    linarith only [hl']
  have hbest := hbound (fun n => g n-η)
  have hworst := hbound (fun n => g n+h (t n)-η)
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hlargeη : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*(η/2)) :=
    (Real.tendsto_exp_atTop.comp (ha.atTop_mul_const (show 0 < η/2 by positivity))).eventually_ge_atTop 2
  have hlargeh : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*h (t n)) := by
    filter_upwards [(Real.tendsto_exp_atTop.comp (ha.atTop_mul_const hε)).eventually_ge_atTop 2] with n hn
    exact hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hεh _).le (by positivity)))
  apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union _ _ _ _ hbest hworst
  filter_upwards [hlargeη,hlargeh] with n hηn hhn
  intro field hbad
  by_contra hnot
  have hbn := not_or.mp hnot |>.1
  have hwn := not_or.mp hnot |>.2
  apply hbad
  dsimp only at hbn hwn ⊢
  simp only [Set.mem_ofPred_eq, not_not] at hbn hwn
  let a := (n:ℝ)^(1/3:ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hl := hl1 n
  have hbcap : ENNReal.ofReal (Real.exp (a*((g n-η)-l (t n)))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)
  have hbcount := hbn.trans_le hbcap
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_lt_succ
    exact (Nat.cast_lt (α := ENNReal)).mp (by simpa only [Nat.cast_one, Nat.zero_add] using hbcount)
  · have hwcap : ENNReal.ofReal (Real.exp (a*(g n+h (t n)-η-l (t n)))) ≤
        (⌊Real.exp (a*h (t n))⌋₊ : ENNReal) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have hsmall := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (show g n+h (t n)-η-l (t n) ≤ h (t n)-η/2 by linarith) ha0)
      refine hsmall.trans ?_
      have hprod : Real.exp (a*(h (t n)-η/2))*Real.exp (a*(η/2)) = Real.exp (a*h (t n)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hhalf : Real.exp (a*(h (t n)-η/2)) ≤ Real.exp (a*h (t n))/2 := by
        linarith [mul_le_mul_of_nonneg_left hηn (Real.exp_nonneg (a*(h (t n)-η/2)))]
      have hfloor : Real.exp (a*h (t n))/2 ≤ (⌊Real.exp (a*h (t n))⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.exp (a*h (t n)))]
      exact hhalf.trans hfloor
    exact (Nat.cast_lt (α := ENNReal)).mp (hwn.trans_le hwcap)



theorem exists_tsum_measure_large_root_guarded_endpoint_failure_ne_top
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      (∑' n : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ) {field |
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
        ¬ (((K n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*(g-η))).card = 0 ∧
        ((K n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*(g+h 1-η))).card <
          ⌊Real.exp (a*h 1)⌋₊)}) ≠ ∞ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,l,hl,hbound⟩ :=
    exists_tsum_measure_large_root_guarded_terminal_overload_ne_top μ hb hcenter hvar hEscape h hpos
      (η/2) (by positivity)
  refine ⟨ε,hε,hε4,hεh,by linarith,?_⟩
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  have hl1 : g-η/2 < l 1 := by
    have hl' := hl (1:unitInterval)
    change -h 0-η/2 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
      (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) < l 1 at hl'
    dsimp only [g]
    linarith only [hl']
  have hbest := hbound (g-η)
  have hworst := hbound (g+h 1-η)
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hlargeη : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*(η/2)) :=
    (Real.tendsto_exp_atTop.comp (ha.atTop_mul_const (show 0 < η/2 by positivity))).eventually_ge_atTop 2
  have hlargeh : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n:ℝ)^(1/3:ℝ)*h 1) :=
    (Real.tendsto_exp_atTop.comp (ha.atTop_mul_const (hpos 1))).eventually_ge_atTop 2
  apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union _ _ _ _ hbest hworst
  filter_upwards [hlargeη,hlargeh,eventually_gt_atTop (0:ℕ)] with n hηn hhn hn0
  intro field hbad
  by_contra hnot
  have hbn := not_or.mp hnot |>.1
  have hwn := not_or.mp hnot |>.2
  apply hbad
  dsimp only at hbn hwn ⊢
  simp only [Set.mem_ofPred_eq, not_not] at hbn hwn
  have ht : Set.projIcc 0 1 zero_le_one ((n:ℝ)/n) = (1:unitInterval) := by
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
    rw [div_self hnr]
    simp
  rw [ht] at hbn hwn
  let a := (n:ℝ)^(1/3:ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hbcap : ENNReal.ofReal (Real.exp (a*((g-η)-l 1))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)
  have hbcount := hbn.trans_le hbcap
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_lt_succ
    exact (Nat.cast_lt (α := ENNReal)).mp (by simpa only [Nat.cast_one, Nat.zero_add] using hbcount)
  · have hwcap : ENNReal.ofReal (Real.exp (a*(g+h 1-η-l 1))) ≤
        (⌊Real.exp (a*h 1)⌋₊ : ENNReal) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have hsmall := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (show g+h 1-η-l 1 ≤ h 1-η/2 by linarith) ha0)
      refine hsmall.trans ?_
      have hprod : Real.exp (a*(h 1-η/2))*Real.exp (a*(η/2)) = Real.exp (a*h 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hhalf : Real.exp (a*(h 1-η/2)) ≤ Real.exp (a*h 1)/2 := by
        linarith [mul_le_mul_of_nonneg_left hηn (Real.exp_nonneg (a*(h 1-η/2)))]
      have hfloor : Real.exp (a*h 1)/2 ≤ (⌊Real.exp (a*h 1)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.exp (a*h 1))]
      exact hhalf.trans hfloor
    exact (Nat.cast_lt (α := ENNReal)).mp (hwn.trans_le hwcap)

/-- The larger guarded population excludes premature best and full-capacity worst endpoints. -/
theorem exists_ae_eventually_large_root_guarded_endpoint_control
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      ∀ᵐ field ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ n : ℕ in atTop,
        let a := (n:ℝ)^(1/3:ℝ)
        let A := Finset.range ⌊Real.exp (a*(h 0+2*ε))⌋₊
        let threshold := fun j : ℕ => a * (-h 0 + ε +
          h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) +
          (Real.pi^2/2*(∫ y, y^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval):ℝ),
            h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))))
        let K := RootIndexed.CausalPopulation.selectedBy
          (RootIndexed.initialPopulation (α:=ℕ) A)
          (RootIndexed.locallyFinitePositionSublevel (α:=ℕ) (fun _ : ℕ => 0) threshold)
          (@RootIndexed.locallyFinitePositionSublevel_finite ℕ ℕ
            (@instDecidableEqProd ℕ (TreeNode ℕ) (Classical.decEq ℕ)
              (@instDecidableEqList ℕ (Classical.decEq ℕ))) (fun _ : ℕ => 0) threshold)
        let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
          (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
        ((K n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*(g-η))).card = 0 ∧
        ((K n field).filter (fun q =>
          (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) field).position id q.1 q.2 ≤ a*(g+h 1-η))).card <
          ⌊Real.exp (a*h 1)⌋₊ := by
  obtain ⟨ε,hε,hε4,hεh,h4ε,hfinite⟩ :=
    exists_tsum_measure_large_root_guarded_endpoint_failure_ne_top μ hb hcenter hvar hEscape h hpos η hη
  refine ⟨ε,hε,hε4,hεh,h4ε,?_⟩
  filter_upwards [ae_eventually_notMem hfinite] with field hf
  filter_upwards [hf] with n hn
  exact not_not.mp hn

end CausalPopulation
end RootIndexed
end ProbabilityTheory.BranchingRandomWalk
end BranchProc
