/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Growth
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.EndpointMoment
import BranchProc.Probability.Sequence.Filtration
import BranchProc.Probability.Sequence.IID.Blocks.Consecutive

/-!
# Diameter bound: Blocks

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measure_repaired_run_diameter_block_le`:
  Uniformly in the initial cloud and elapsed time m, the diameter after m+k steps exceeds 2y
  with probability at most N²(1−p_R/2)^k + (2k²R²+2k²N E[slot0²])/y² + N exp(−y).

Proof support for B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3, pp.13–14, in the reflected left-selection convention.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal
open _root_.BranchProc.Combinatorics.Branching

private lemma repaired_run_eq_of_prefix_eq {N : ℕ} (n : ℕ) (x : Fin N → ℝ)
    (ω η : GenerationEnvironment N) (h : ∀ t < n, ω t = η t) :
    measurableRepairedInfiniteOffspringRun n (x,ω) =
      measurableRepairedInfiniteOffspringRun n (x,η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change totalizedInfiniteOffspringTransition
      (measurableRepairedInfiniteOffspringRun n (x,ω),repairGenerationBatch (ω n)) =
      totalizedInfiniteOffspringTransition
      (measurableRepairedInfiniteOffspringRun n (x,η),repairGenerationBatch (η n))
    rw [ih (fun t ht => h t (by omega)),h n (by omega)]

private lemma measurable_repaired_run_prefix {N : ℕ} (n : ℕ) (x : Fin N → ℝ) :
    Measurable[BranchProc.ProbabilityTheory.sequencePrefixFiltration (E := GenerationBatch N) n]
      (fun ω : GenerationEnvironment N => measurableRepairedInfiniteOffspringRun n (x,ω)) := by
  have hm : Measurable (fun ω : GenerationEnvironment N => measurableRepairedInfiniteOffspringRun n (x,ω)) :=
    (measurable_measurableRepairedInfiniteOffspringRun (N := N) n).comp
      (measurable_const.prodMk measurable_id)
  intro s hs
  apply BranchProc.ProbabilityTheory.measurableSet_sequencePrefixFiltration_of_invariant n (hs.preimage hm)
  intro ω η hωη
  exact congrArg (fun z => z ∈ s) (repaired_run_eq_of_prefix_eq n x ω η hωη) |>.to_iff

private lemma indepFun_repaired_run_future {N : ℕ} (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (m : ℕ) (x : Fin N → ℝ) :
    IndepFun (fun ω : GenerationEnvironment N => measurableRepairedInfiniteOffspringRun m (x,ω))
      (fun ω t => ω (m+t)) (generationEnvironmentLaw μ N) := by
  have hi := BranchProc.ProbabilityTheory.indepFun_blockCoordinates_natAdd (generationBatchLaw μ N) 0 m
  have hbase : Indep (BranchProc.ProbabilityTheory.sequencePrefixFiltration (E := GenerationBatch N) m)
      (MeasurableSpace.comap (fun ω : GenerationEnvironment N => fun t => ω (m+t)) inferInstance)
      (generationEnvironmentLaw μ N) := by
    rw [BranchProc.ProbabilityTheory.sequencePrefixFiltration_eq_comap_blockCoordinates]
    simpa only [Nat.zero_add,generationEnvironmentLaw,BranchProc.ProbabilityTheory.iidSequenceLaw] using
      ((IndepFun_iff_Indep _ _ _).mp hi)
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left hbase (measurable_repaired_run_prefix m x).comap_le)

private lemma repaired_run_split {N : ℕ} (m n : ℕ) (x : Fin N → ℝ) (ω : GenerationEnvironment N) :
    measurableRepairedInfiniteOffspringRun (m+n) (x,ω) =
      measurableRepairedInfiniteOffspringRun n
        (measurableRepairedInfiniteOffspringRun m (x,ω),fun t => ω (m+t)) := by
  rw [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun (m+n),
    infiniteOffspringRun_split]
  rw [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun n,
    measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun m]

private lemma measure_repaired_run_diameter_oneBlock_le {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) (x : Fin N → ℝ) {y : ℝ} (hy : 0 < y) :
    generationEnvironmentLaw μ N {ω | ∃ i j,
      2*y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i -
        measurableRepairedInfiniteOffspringRun n (x,ω) j} ≤
      ENNReal.ofReal ((N : ℝ)^2*(1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^n) +
      ENNReal.ofReal ((2*(n : ℝ)^2*R^2+2*(n : ℝ)^2*N*(∫ ξ, (value' ξ 0)^2 ∂μ))/y^2) +
      ENNReal.ofReal ((N : ℝ)*Real.exp (-y)) := by
  classical
  have hN0 : 0 < N := by omega
  have hnonempty : μ nonemptySupport = 1 := by
    apply (mem_ae_iff_prob_eq_one nonemptySupport_measurable).mp
    filter_upwards [hfirst] with ξ hξ
    exact ⟨0,hξ⟩
  have hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞ := by
    simpa only [totalPotentialWeight_real_neg_one] using
      hboundary.ae_totalPotentialWeight_ne_top realPotential μ
  let a := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN0⟩⟩) x
  have hlo (i : Fin N) : a ≤ x i := Finset.inf'_le _ (Finset.mem_univ i)
  have hstart : ∃ i, x i ≤ a := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0,hN0⟩ : Fin N)⟩) x
    exact ⟨i,hi.ge⟩
  let U : Set (GenerationEnvironment N) := {ω | ∃ i,
    a+y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i}
  let L : Set (GenerationEnvironment N) := {ω | ∃ j,
    measurableRepairedInfiniteOffspringRun n (x,ω) j ≤ a-y}
  have hsub : {ω : GenerationEnvironment N | ∃ i j,
      2*y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i -
        measurableRepairedInfiniteOffspringRun n (x,ω) j} ⊆ U ∪ L := by
    intro ω hω
    obtain ⟨i,j,hij⟩ := hω
    by_cases hu : ω ∈ U
    · exact Or.inl hu
    · right
      refine ⟨j,?_⟩
      have hi : measurableRepairedInfiniteOffspringRun n (x,ω) i < a+y :=
        lt_of_not_ge (fun h => hu ⟨i,h⟩)
      linarith
  have hL : generationEnvironmentLaw μ N L ≤ ENNReal.ofReal ((N : ℝ)*Real.exp (-y)) := by
    apply (measure_mono (show L ⊆ {ω | ∃ j,
      measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) j ≤ -y} from ?_)).trans
      (generationEnvironmentLaw_measure_run_below_le hN0 μ hboundary hnonempty n y)
    intro ω hω
    obtain ⟨j,hj⟩ := hω
    refine ⟨j,?_⟩
    have hcompare :
        measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) j + a ≤
        measurableRepairedInfiniteOffspringRun n (x,ω) j := by
      simp only [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
      let b := fun t => repairGenerationBatch (ω t)
      let hg := fun t => repairGenerationBatch_isGood (ω t)
      have hh := infiniteOffspringRun_mono_initial b hg (fun _ => a) x hlo n j
      have ht := congrFun (infiniteOffspringRun_shift b hg (fun _ => 0) a n) j
      simp only [zero_add] at ht
      rwa [ht] at hh
    linarith
  calc
    _ ≤ generationEnvironmentLaw μ N (U ∪ L) := measure_mono hsub
    _ ≤ generationEnvironmentLaw μ N U + generationEnvironmentLaw μ N L := measure_union_le U L
    _ ≤ _ := add_le_add
      (infiniteOffspringRun_measure_above_initialThreshold_le hN μ hfinite hfirst hs R hR n x a hstart hy) hL

lemma measure_repaired_run_diameter_block_le {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (R : ℝ) (hR : 0 ≤ R) (m k : ℕ) (x : Fin N → ℝ) {y : ℝ} (hy : 0 < y) :
    generationEnvironmentLaw μ N {ω | ∃ i j,
      2*y ≤ measurableRepairedInfiniteOffspringRun (m+k) (x,ω) i -
        measurableRepairedInfiniteOffspringRun (m+k) (x,ω) j} ≤
      ENNReal.ofReal ((N : ℝ)^2*(1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^k) +
      ENNReal.ofReal ((2*(k : ℝ)^2*R^2+2*(k : ℝ)^2*N*(∫ ξ, (value' ξ 0)^2 ∂μ))/y^2) +
      ENNReal.ofReal ((N : ℝ)*Real.exp (-y)) := by
  have := generationEnvironmentLaw_isProbability μ N
  let P := generationEnvironmentLaw μ N
  let state : GenerationEnvironment N → Fin N → ℝ := fun ω =>
    measurableRepairedInfiniteOffspringRun m (x,ω)
  let tail : GenerationEnvironment N → GenerationEnvironment N := fun ω t => ω (m+t)
  let E : Set ((Fin N → ℝ) × GenerationEnvironment N) := {p | ∃ i j,
    2*y ≤ measurableRepairedInfiniteOffspringRun k p i - measurableRepairedInfiniteOffspringRun k p j}
  let B := ENNReal.ofReal ((N : ℝ)^2*(1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^k) +
      ENNReal.ofReal ((2*(k : ℝ)^2*R^2+2*(k : ℝ)^2*N*(∫ ξ, (value' ξ 0)^2 ∂μ))/y^2) +
      ENNReal.ofReal ((N : ℝ)*Real.exp (-y))
  have hE : MeasurableSet E := by
    dsimp only [E]
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro j
    exact measurableSet_le measurable_const
      (((measurable_pi_apply i).comp (measurable_measurableRepairedInfiniteOffspringRun (N := N) k)).sub
        ((measurable_pi_apply j).comp (measurable_measurableRepairedInfiniteOffspringRun (N := N) k)))
  have hstate : Measurable state := (measurable_measurableRepairedInfiniteOffspringRun (N := N) m).comp
    (measurable_const.prodMk measurable_id)
  have htail : Measurable tail := Measurable.of_eval fun _ => measurable_pi_apply _
  have hpair : Measurable (fun ω => (state ω,tail ω)) := hstate.prodMk htail
  have htailLaw : P.map tail = P := by
    simpa only [P,tail,generationEnvironmentLaw,BranchProc.ProbabilityTheory.iidSequenceLaw] using
      BranchProc.ProbabilityTheory.iidSequenceLaw_map_natAdd (generationBatchLaw μ N) m
  have hi : IndepFun state tail P := indepFun_repaired_run_future μ m x
  have hmap : P.map (fun ω => (state ω,tail ω)) = (P.map state).prod P := by
    rw [hi.map_prod_eq_prod_map_map hstate.aemeasurable htail.aemeasurable,htailLaw]
  have hsub (z : Fin N → ℝ) : P (Prod.mk z ⁻¹' E) ≤ B := by
    simpa only [P,E,B,Set.preimage_ofPred_eq] using
      measure_repaired_run_diameter_oneBlock_le hN μ hboundary hfirst hs R hR k z hy
  have heq : {ω : GenerationEnvironment N | ∃ i j,
      2*y ≤ measurableRepairedInfiniteOffspringRun (m+k) (x,ω) i -
        measurableRepairedInfiniteOffspringRun (m+k) (x,ω) j} =
      (fun ω => (state ω,tail ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,E,state,tail,repaired_run_split m k x ω]
  have hm : (P.map state) Set.univ = 1 := by
    rw [Measure.map_apply hstate MeasurableSet.univ]
    simp only [Set.preimage_univ,measure_univ]
  change P _ ≤ B
  calc
    _ = P ((fun ω => (state ω,tail ω)) ⁻¹' E) := by rw [heq]
    _ = (P.map (fun ω => (state ω,tail ω))) E := (Measure.map_apply hpair hE).symm
    _ = ((P.map state).prod P) E := by rw [hmap]
    _ = ∫⁻ z, P (Prod.mk z ⁻¹' E) ∂P.map state := Measure.prod_apply hE
    _ ≤ ∫⁻ _z, B ∂P.map state := lintegral_mono hsub
    _ = B := by simp only [lintegral_const,hm,mul_one]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
