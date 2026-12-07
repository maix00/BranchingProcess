/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.FinitePopulation
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.PathWindow
public import BranchProc.Probability.BranchingRandomWalk.Spine.FirstPassage

/-!
# Actual selected endpoint: ordinary trials and large displacements

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measure_endpoint_excess_le`:
  for 1≤m≤n and v≤R, the actual selected endpoint excess over
  v(n-m)+Rm has probability at most n N [exp(-R)+rho_m(-v)].

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 4.7, pp.16–17, reflected to left
selection. The original failed-window lemma is applied along selected
ancestors. Both the single-generation large-step event and the unrestricted
length-m trial use the same actual selected-population union. The bound is
finite-horizon; it is not yet the source asymptotic with chosen d and eta.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open Spine _root_.MeasureTheory
open scoped _root_.ENNReal
/-- The same unrestricted trial event is tested at each particle of each
selected generation. Empty and non-full initial populations are allowed. -/
private lemma measure_candidate_trials_le
    {Root α Mark Position Value : Type*}
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (N T : ℕ) (roots : Finset Root) (hroots : roots.card ≤ N)
    (initial : Root → Position) (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (A : Set (TreeNode α → Step α Mark)) (hA : MeasurableSet A) :
    RootIndexed.stepFieldLaw (Root := Root) μ
      {ω | ∃ k < T, ∃ p ∈ RootIndexed.selectedPopulationTotalized
        N roots initial d φ k ω, (fun v => ω p.1 (p.2++v)) ∈ A} ≤
      (T : ℝ≥0∞)*(N : ℝ≥0∞)*offspringFieldLaw μ A := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let S := RootIndexed.selectedPopulationTotalized (α := α) N roots initial d φ
  let E := fun k => {ω | ∃ p ∈ S k ω, (fun v => ω p.1 (p.2++v)) ∈ A}
  have hOne (k : ℕ) : P (E k) ≤ (N : ℝ≥0∞)*offspringFieldLaw μ A := by
    have h := RootIndexed.measure_exists_mem_subtree_le_lintegral_card μ k (S k)
      (RootIndexed.selectedPopulationTotalized_adapted N roots initial d hd φ hφ k)
      (Filter.Eventually.of_forall (fun ω p hp =>
        (RootIndexed.selectedPopulationTotalized_depth N roots initial d φ k ω p hp).ge)) A hA
    have hcard : (∫⁻ ω, ((S k ω).card : ℝ≥0∞) ∂P) ≤ N := by
      calc
        _ ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P := lintegral_mono (fun ω => by
          exact_mod_cast RootIndexed.selectedPopulationTotalized_card_le
            N roots initial d φ hroots k ω)
        _ = N := by simp [P]
    exact h.trans ((mul_le_mul_right hcard _).trans_eq (mul_comm _ _))
  have hUnion : {ω | ∃ k < T, ∃ p ∈ S k ω, (fun v => ω p.1 (p.2++v)) ∈ A} =
      ⋃ k ∈ Finset.range T, E k := by
    ext ω
    simp [E]
  rw [hUnion]
  calc
    _ ≤ ∑ k ∈ Finset.range T, P (E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range T, (N : ℝ≥0∞)*offspringFieldLaw μ A :=
      Finset.sum_le_sum (fun k _ => hOne k)
    _ = _ := by simp [mul_assoc]


open scoped _root_.ENNReal

/-- The actual selected endpoint inclusion and probability bound from
Mallein's Lemma 4.7 argument, without assumptions on offspring moments. -/
theorem measure_endpoint_excess_le
    {Root α E : Type*} [Countable α] [MeasurableSpace E]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (φ : Potential E) (μ : Measure (Step α E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (N : ℕ) (roots : Finset Root) (hroots : roots.card ≤ N) (initial : Root → ℝ)
    {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) {v R : ℝ} (hv : v ≤ R) :
    RootIndexed.stepFieldLaw (Root := Root) μ
      {ω | ∃ p ∈ RootIndexed.selectedPopulationTotalized N roots initial φ id n ω,
        v*(n-m : ℕ)+R*m < -pathPotential φ (ω p.1) p.2} ≤
      (n : ℝ≥0∞)*(N : ℝ≥0∞)*
        (ENNReal.ofReal (Real.exp (-R)) + offspringFieldLaw μ
          (hasPathHistoryIn φ m 0 {h | ∀ j : Fin (m+1), h j ≤ -v*j})) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let S := RootIndexed.selectedPopulationTotalized (α := α) N roots initial φ id
  let A := hasPathHistoryIn (ι := α) φ m 0 {h | ∀ j : Fin (m+1), h j ≤ -v*j}
  let B := hasEndpointBelow (ι := α) φ 1 (-R)
  let trials := fun (C : Set (TreeNode α → Step α E)) => {ω | ∃ k < n, ∃ q ∈ S k ω,
    (fun u => ω q.1 (q.2++u)) ∈ C}
  have hsub : {ω | ∃ p ∈ S n ω,
      v*(n-m : ℕ)+R*m < -pathPotential φ (ω p.1) p.2} ⊆ trials B ∪ trials A := by
    rintro ω ⟨p,hp,he⟩
    by_cases hB : ω ∈ trials B
    · exact Or.inl hB
    · apply Or.inr
      have hstep : ∀ k < n, ∀ q ∈ S k ω, ∀ i,
          survive (ω q.1 q.2) i → -R ≤ (ω q.1 q.2).potentialValue' φ i := by
        intro k hk q hq i hi
        by_contra h
        apply hB
        refine ⟨k,hk,q,hq,[i],by simp,?_,?_⟩
        · simpa [surviveAlong] using hi
        · have ht : (ω q.1 q.2).potentialValue' φ i < -R := by linarith
          simpa [Spine.pathPotential_cons,Spine.pathPotential_nil,subtreeStepField] using ht.le
      obtain ⟨k,hk,q,hq,hw⟩ :=
        RootIndexed.selectedPopulationTotalized_subtree_window_of_endpoint
          N roots initial φ ω hv hmn hstep hp he
      exact ⟨k,by omega,q,hq,hw⟩
  have hA : MeasurableSet A := measurableSet_hasPathHistoryIn φ m 0 _ (by
    simpa only [Set.ofPred_forall] using
      (MeasurableSet.iInter (fun j : Fin (m+1) =>
        measurableSet_le (measurable_pi_apply j) (measurable_const (a := -v*j)))))
  have hB : MeasurableSet B := measurableSet_hasEndpointBelow φ 1 (-R)
  have hBA := measure_candidate_trials_le μ N n roots hroots
    initial φ φ.measurable_toFun id measurable_id A hA
  have hBB := measure_candidate_trials_le μ N n roots hroots
    initial φ φ.measurable_toFun id measurable_id B hB
  have hsingle := measure_hasEndpointBelow_le_exp φ μ hb 1 (-R)
  calc
    _ ≤ P (trials B ∪ trials A) := measure_mono hsub
    _ ≤ P (trials B)+P (trials A) := measure_union_le _ _
    _ ≤ (n : ℝ≥0∞)*N*(offspringFieldLaw μ B) +
        (n : ℝ≥0∞)*N*(offspringFieldLaw μ A) := add_le_add hBB hBA
    _ ≤ (n : ℝ≥0∞)*N*ENNReal.ofReal (Real.exp (-R)) +
        (n : ℝ≥0∞)*N*(offspringFieldLaw μ A) := by gcongr
    _ = _ := by rw [mul_add]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
