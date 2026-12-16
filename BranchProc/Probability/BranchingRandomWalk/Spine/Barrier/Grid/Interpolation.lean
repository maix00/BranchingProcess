/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.Concentration

/-!
# Uniform short-block interpolation at positive and initial grid points

## Public declarations

* `tendsto_marked_cubic_tail_of_smaller_cutoff`: The marked tail limit at a smaller cutoff transfers to a larger cutoff.
* `measurableSet_markedGridCorridor_endpoint`: Measurability of the marked corridor event with endpoint restriction.
* `ae_eventually_barrier_prefix_family_of_positive_grid`: Actual positive-grid marked counts give all-generation survivors above exp(a(width+ε−δ−τ)).
* `cubicRoot_le_mul_of_le_cube_mul`: k≤nη³ implies k^(1/3)≤n^(1/3)η.
* `exists_uniform_modulus_clipped_boundary`: A continuous boundary on [0,1] admits a uniform modulus after clipping.
* `eventually_interblock_boundary_margin`: A sufficiently fine mesh preserves the upper-boundary margin for all prefixes.
* `exists_mesh_bounds`: Choose η≤η₀, ε/2 with η³≤min(1,ρ/2).
* `exists_uniform_small_mesh_barrier_prefix_family_of_positive_grid`: One mesh bound works for every positive grid time and all short blocks.
* `markedPathCount_root_indicator`: The generation-zero marked count at the origin equals 1.
* `ae_eventually_barrier_prefix_family_of_initial_grid`: Initial floor population yields exp(a(h₀+ε/2)) surviving prefixes a.s.
* `exists_uniform_small_mesh_barrier_prefix_family_of_initial_grid`: One sufficiently small mesh ensures the initial-block survival estimate.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem tendsto_marked_cubic_tail_of_smaller_cutoff
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (d e : ℝ) (hde : d ≤ e)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      ν.real {z | Real.log (1+Real.exp (d*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      ν.real {z | Real.log (1+Real.exp (e*(n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity) _ htail
  intro n
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro z hz
  have hl : Real.log (1+Real.exp (d*(n:ℝ)^(1/3:ℝ))) ≤
      Real.log (1+Real.exp (e*(n:ℝ)^(1/3:ℝ))) := by
    apply Real.log_le_log (by positivity)
    gcongr
  exact lt_of_le_of_lt hl hz

theorem measurableSet_markedGridCorridor_endpoint
    (l u : ℕ → ℝ) (R e : ℝ) (k : ℕ) :
    MeasurableSet {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
      (∀ j : Fin (k+1), l j ≤ p.1 j ∧ p.1 j ≤ u j) ∧
      ((∀ j, p.2 j ≤ R) ∧ p.1 (Fin.last k) ≤ e)} := by
  have H : {p : (Fin (k+1) → ℝ) × (Fin k → ℝ) |
      (∀ j : Fin (k+1), l j ≤ p.1 j ∧ p.1 j ≤ u j) ∧
      ((∀ j, p.2 j ≤ R) ∧ p.1 (Fin.last k) ≤ e)} =
    {p | (∀ j : Fin (k+1), l j ≤ p.1 j ∧ p.1 j ≤ u j) ∧ ∀ j, p.2 j ≤ R} ∩
      {p | p.1 (Fin.last k) ≤ e} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,and_assoc]
  rw [H]
  exact (measurableSet_markedGridCorridor l u R k).inter
    (measurableSet_le ((measurable_pi_apply (Fin.last k)).comp measurable_fst) measurable_const)

theorem tsum_measure_barrier_prefix_family_failure_of_positive_grid_ne_top
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ)))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (v : unitInterval) (hv : 0 < (v:ℝ))
    (s k : ℕ → ℕ) (hs : ∀ᶠ N in atTop, s N ≤ N)
    (ht : Tendsto (fun N => (s N:ℝ)/(N:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ε < upper v-lower v)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    (b : ℕ → ℝ) (δ τ : ℝ) (hτ : 0 < τ)
    (hc : 0 < (upper v-lower v)+ε-δ-τ)
    (hk : ∀ᶠ N in atTop, k N ≤ N)
    (hq : ∀ᶠ N : ℕ in atTop, Real.exp (-((N:ℝ)^(1/3:ℝ))*δ) ≤
      (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0 {y | ∀ r, y r ≤ b N})).toReal)
    (hmargin : ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      (upper v-ε)*(N:ℝ)^(1/3:ℝ)+b N ≤
        upper (Set.projIcc 0 1 zero_le_one (((s N+r:ℕ):ℝ)/N))*(N:ℝ)^(1/3:ℝ)) :
    (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ j : Fin (k N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper v-lower v)+ε-δ-τ)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)}) ≠ ∞ := by
  classical
  let a := fun N : ℕ => (N:ℝ)^(1/3:ℝ)
  let g := fun (N r : ℕ) => upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*a N
  let l := fun (N r : ℕ) => lower (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*a N
  let G : ∀ N, Set ((Fin (s N+1) → ℝ) × (Fin (s N) → ℝ)) := fun N =>
    {p | (∀ j : Fin (s N+1), l N j ≤ p.1 j ∧ p.1 j ≤ g N j) ∧
      ((∀ j, p.2 j ≤ Real.log (1+Real.exp ((ε/4)*a N))) ∧
        p.1 (Fin.last (s N)) ≤ (upper v-ε)*a N)}
  let F := fun N => (G N).indicator (fun _ => (1:ℝ≥0∞))
  have hF : ∀ N, Measurable (F N) := fun N => measurable_const.indicator
    (measurableSet_markedGridCorridor_endpoint (l N) (g N) _ _ _)
  have hunit : ∀ N p, F N p ≤ 1 := by
    intro N p
    by_cases hp : p ∈ G N
    · simp only [F,Set.indicator_of_mem hp,le_refl]
    · simp only [F,Set.indicator_of_notMem hp,zero_le]
  have hsupp : ∀ᶠ N : ℕ in atTop, ∀ p, F N p ≠ 0 →
      (∀ r : Fin (s N+1), p.1 r ≤ g N r) ∧
      (∀ r : Fin (k N+1), p.1 ⟨s N,Nat.lt_succ_self (s N)⟩ + b N ≤ g N (s N+r)) := by
    filter_upwards [hmargin] with N hN
    intro p hp
    have hmem : p ∈ G N := by
      by_contra hh
      exact hp (Set.indicator_of_notMem hh _)
    exact ⟨fun r => (hmem.1 r).2,fun r => (add_le_add_left hmem.2.2 (b N)).trans (hN r)⟩
  have hgood := tsum_measure_sum_grid_markedPathCount_le_floor_ne_top
    (Root := ℕ) φ μ hb hcenter hvar hEscape lower upper hw (-h₀+ε) (ε/4) (by positivity)
    hbalance hl hu hv s hs ht htail ε hε.le hεw (h₀+2*ε) (by linarith) (show 0 < ε/4 by positivity)
    (by linarith) A hA
  have hgood' : (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∑ r ∈ A N, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) (s N) (F N)
          (stateTree (fun y e => y+φ e) 0 (ω r)) <
        ENNReal.ofReal (Real.exp (a N*((upper v-lower v)+ε)))}) ≠ ∞ := by
    apply ne_top_of_le_ne_top hgood
    apply tsum_le_tsum
    intro N
    apply measure_mono
    intro ω hω
    exact hω.le.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by simp only [ContinuousMap.sub_apply]; linarith) (by positivity))))
  exact tsum_measure_barrier_prefix_family_failure_of_marked_grid_ne_top φ μ
    (relativeSpinalWeight (ι := ℕ) realPotential)
    (relativeSpinalWeight_measurable_fixedSlot realPotential) A s k b g F hF hunit hsupp
    ((upper v-lower v)+ε) δ τ (by linarith) hτ hc hk hq hgood'

theorem ae_eventually_barrier_prefix_family_of_positive_grid
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ)))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (v : unitInterval) (hv : 0 < (v:ℝ))
    (s k : ℕ → ℕ) (hs : ∀ᶠ N in atTop, s N ≤ N)
    (ht : Tendsto (fun N => (s N:ℝ)/(N:ℝ)) atTop (𝓝 (v:ℝ)))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ε < upper v-lower v)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    (b : ℕ → ℝ) (δ τ : ℝ) (hτ : 0 < τ)
    (hc : 0 < (upper v-lower v)+ε-δ-τ)
    (hk : ∀ᶠ N in atTop, k N ≤ N)
    (hq : ∀ᶠ N : ℕ in atTop, Real.exp (-((N:ℝ)^(1/3:ℝ))*δ) ≤
      (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0 {y | ∀ r, y r ≤ b N})).toReal)
    (hmargin : ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      (upper v-ε)*(N:ℝ)^(1/3:ℝ)+b N ≤
        upper (Set.projIcc 0 1 zero_le_one (((s N+r:ℕ):ℝ)/N))*(N:ℝ)^(1/3:ℝ)) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ j : Fin (k N+1), ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper v-lower v)+ε-δ-τ)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
  have hfinite := tsum_measure_barrier_prefix_family_failure_of_positive_grid_ne_top φ μ hb hcenter hvar
    hEscape lower upper hw h₀ ε hh₀ hε hbalance hl hu v hv s k hs ht htail hεw A hA b δ τ hτ hc hk hq hmargin
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro j
  by_contra hbad
  exact hn ⟨j,hbad⟩

theorem cubicRoot_le_mul_of_le_cube_mul (n k : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hk : (k:ℝ) ≤ (n:ℝ)*η^3) :
    (k:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(1/3:ℝ)*η := by
  have hr : (k:ℝ)^(1/3:ℝ) ≤ ((n:ℝ)*η^3)^(1/3:ℝ) :=
    Real.rpow_le_rpow (by positivity) hk (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hr
  have he : (η^3)^(1/3:ℝ) = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη]
    norm_num
  rwa [he] at hr

theorem exists_uniform_modulus_clipped_boundary
    (u : C(unitInterval,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x-y| < ρ →
      |u (Set.projIcc 0 1 zero_le_one x) - u (Set.projIcc 0 1 zero_le_one y)| < ε := by
  have hu : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous u.continuous
  have hclip : UniformContinuous (Set.projIcc (0:ℝ) 1 zero_le_one) :=
    (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).uniformContinuous
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuous_iff.mp (hu.comp hclip) ε hε
  refine ⟨ρ,hρ,?_⟩
  intro x y hxy
  exact by simpa only [Real.dist_eq,Function.comp_apply] using h (by simpa only [Real.dist_eq] using hxy)

theorem eventually_interblock_boundary_margin
    (u : C(unitInterval,ℝ)) (v : unitInterval)
    (ε η ρ : ℝ) (_hε : 0 < ε) (hη : 0 ≤ η) (hηε : η ≤ ε/2)
    (hρ : 0 < ρ) (hηρ : η^3 ≤ ρ/2)
    (hmod : ∀ x y : ℝ, |x-y| < ρ →
      |u (Set.projIcc 0 1 zero_le_one x) - u (Set.projIcc 0 1 zero_le_one y)| < ε/2)
    (s k : ℕ → ℕ) (ht : Tendsto (fun N => (s N:ℝ)/(N:ℝ)) atTop (𝓝 (v:ℝ)))
    (hk : ∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η^3) :
    ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      (u v-ε)*(N:ℝ)^(1/3:ℝ)+(k N:ℝ)^(1/3:ℝ) ≤
        u (Set.projIcc 0 1 zero_le_one (((s N+r:ℕ):ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
  have ht' : ∀ᶠ N : ℕ in atTop, |(s N:ℝ)/(N:ℝ)-(v:ℝ)| < ρ/2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp ht) (ρ/2) (by positivity)
  filter_upwards [ht',hk,eventually_ge_atTop (1:ℕ)] with N htn hkn hN
  intro r
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hr : (r:ℕ) ≤ k N := Nat.le_of_lt_succ r.isLt
  have hrr : (r:ℝ)/(N:ℝ) ≤ η^3 := by
    apply (div_le_iff₀ hNR).mpr
    have hh : (r:ℝ) ≤ (k N:ℝ) := by exact_mod_cast hr
    exact hh.trans (by rw [mul_comm]; exact hkn)
  have habs : |(((s N+r:ℕ):ℝ)/N)-(v:ℝ)| < ρ := by
    push_cast
    rw [add_div,show (s N:ℝ)/N+(r:ℝ)/N-(v:ℝ) =
      ((s N:ℝ)/N-(v:ℝ))+(r:ℝ)/N by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/(N:ℝ))]
    linarith
  have hm := hmod _ (v:ℝ) habs
  have hv : Set.projIcc 0 1 zero_le_one (v:ℝ) = v := by simp
  rw [hv] at hm
  have hborder : u v-ε/2 ≤ u (Set.projIcc 0 1 zero_le_one (((s N+r:ℕ):ℝ)/N)) := by
    linarith [(abs_lt.mp hm).1]
  have hroot := cubicRoot_le_mul_of_le_cube_mul N (k N) η hη hkn
  have hnonneg : 0 ≤ (N:ℝ)^(1/3:ℝ) := by positivity
  calc
    _ ≤ (u v-ε)*(N:ℝ)^(1/3:ℝ)+(N:ℝ)^(1/3:ℝ)*η := add_le_add_right hroot _
    _ ≤ (u v-ε/2)*(N:ℝ)^(1/3:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hηε hnonneg]
    _ ≤ _ := mul_le_mul_of_nonneg_right hborder hnonneg

theorem exists_mesh_bounds (η₀ ε ρ : ℝ) (hη₀ : 0 < η₀) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ ε/2 ∧ η^3 ≤ 1 ∧ η^3 ≤ ρ/2 := by
  let η := min η₀ (min (ε/2) (min 1 (ρ/2)))
  have hη : 0 < η := lt_min hη₀ (lt_min (by positivity) (lt_min zero_lt_one (by positivity)))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hη₂ : η ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : η ≤ ρ/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcube : η^3 ≤ η := by
    calc
      η^3 = η * η^2 := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη.le hη₃) hη.le
      _ = η := mul_one _
  exact ⟨η,hη,hη₁,hη₂,hcube.trans hη₃,hcube.trans hη₄⟩

set_option maxHeartbeats 1000000 in
theorem exists_uniform_small_mesh_barrier_prefix_family_failure_of_positive_grid
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ)))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ∀ v, ε < upper v-lower v) (hε4 : ε ≤ 4)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    : ∃ η : ℝ, 0 < η ∧ ∀ (v : unitInterval) (_hv : 0 < (v:ℝ))
    (s : ℕ → ℕ) (_hs : ∀ᶠ N in atTop, s N ≤ N)
    (_ht : Tendsto (fun N => (s N:ℝ)/(N:ℝ)) atTop (𝓝 (v:ℝ))) (k' : ℕ → ℕ), Tendsto k' atTop atTop →
      (∀ᶠ N : ℕ in atTop, (k' N:ℝ) ≤ (N:ℝ)*η^3) →
      (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ j : Fin (k' N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper v-lower v)+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)}) ≠ ∞ := by
  let : IsProbabilityMeasure (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  have ht1 := tendsto_marked_cubic_tail_of_smaller_cutoff
    (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) (ε/4) 1 (by linarith) htail
  have ht1' : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
    (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
    {z | Real.log (1+Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0) := by
    simpa only [one_mul] using ht1
  obtain ⟨η₀,hη₀,hq⟩ := exists_uniform_cubic_survival_ge_of_small_mesh φ μ hb hcenter hvar ht1'
    (ε/4) (by positivity)
  obtain ⟨ρ,hρ,hmod⟩ := exists_uniform_modulus_clipped_boundary upper (ε/2) (by positivity)
  obtain ⟨η,hη,hη₁,hη₂,hη₃,hη₄⟩ := exists_mesh_bounds η₀ ε ρ hη₀ hε hρ
  refine ⟨η,hη,?_⟩
  intro v hv s hs ht k hk hkmesh
  have hk₀ : ∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η₀^3 := by
    filter_upwards [hkmesh] with N hN
    exact hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hη₁ 3) (Nat.cast_nonneg _))
  have hkN : ∀ᶠ N : ℕ in atTop, k N ≤ N := by
    filter_upwards [hkmesh] with N hN
    have hh : (k N:ℝ) ≤ (N:ℝ) := hN.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hη₃ (Nat.cast_nonneg (α := ℝ) N))
    exact_mod_cast hh
  have hc : 0 < (upper v-lower v)+ε-ε/4-ε/4 := by linarith [hw v]
  have hmargin := eventually_interblock_boundary_margin upper v ε η ρ hε hη.le hη₂ hρ
      hη₄ hmod s k ht hkmesh
  have hq' := hq k hk hk₀
  exact tsum_measure_barrier_prefix_family_failure_of_positive_grid_ne_top φ μ hb hcenter hvar hEscape
    lower upper hw h₀ ε hh₀ hε hbalance hl hu v hv s k hs ht htail (hεw v) A hA
    (fun N => (k N:ℝ)^(1/3:ℝ)) (ε/4) (ε/4) (by positivity)
    hc hkN hq' hmargin

theorem exists_uniform_small_mesh_barrier_prefix_family_of_positive_grid
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hbalance : ∀ t : unitInterval, lower t = (-h₀+ε) + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ)))
    (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((ε/4) * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (hεw : ∀ v, ε < upper v-lower v) (hε4 : ε ≤ 4)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    : ∃ η : ℝ, 0 < η ∧ ∀ (v : unitInterval) (_hv : 0 < (v:ℝ))
    (s : ℕ → ℕ) (_hs : ∀ᶠ N in atTop, s N ≤ N)
    (_ht : Tendsto (fun N => (s N:ℝ)/(N:ℝ)) atTop (𝓝 (v:ℝ))) (k' : ℕ → ℕ), Tendsto k' atTop atTop →
      (∀ᶠ N : ℕ in atTop, (k' N:ℝ) ≤ (N:ℝ)*η^3) →
      ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ j : Fin (k' N+1), ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper v-lower v)+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s N+(j:ℕ)+1), pathHistory φ (s N+j) 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
  obtain ⟨η,hη,hbound⟩ := exists_uniform_small_mesh_barrier_prefix_family_failure_of_positive_grid φ μ hb hcenter
    hvar hEscape lower upper hw h₀ ε hh₀ hε hbalance hl hu htail hεw hε4 A hA
  refine ⟨η,hη,?_⟩
  intro v hv s hs ht k hk hkmesh
  have hfinite := hbound v hv s hs ht k hk hkmesh
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro j
  by_contra hbad
  exact hn ⟨j,hbad⟩

theorem markedPathCount_root_indicator {E M : Type*} [MeasurableSpace E] (φ : Potential E)
    (mark : Step ℕ ℝ × ℕ → M) (ω : StepField ℕ E) :
    State.markedPathCount 0 mark 0
      ({p : (Fin 1 → ℝ) × (Fin 0 → M) | p.1 0 = 0}.indicator (fun _ => (1:ℝ≥0∞)))
      (stateTree (fun y e => y+φ e) 0 ω) = 1 := by
  classical
  unfold State.markedPathCount
  rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
  · simp [State.ancestralHistory, stateTree, survive]
  · intro z hz
    exact False.elim (hz (Subsingleton.elim _ _))

theorem tsum_measure_barrier_prefix_family_failure_of_initial_grid_ne_top
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (upper : C(unitInterval,ℝ)) (_hu : 0 < upper ⊥)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, k N ≤ N)
    (hq : ∀ᶠ N : ℕ in atTop, Real.exp (-((N:ℝ)^(1/3:ℝ))*(ε/4)) ≤
      (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0
        {y | ∀ r, y r ≤ (k N:ℝ)^(1/3:ℝ)})).toReal)
    (hmargin : ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      (k N:ℝ)^(1/3:ℝ) ≤ upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)) :
    (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ j : Fin (k N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin ((j:ℕ)+1), pathHistory φ j 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)}) ≠ ∞ := by
  classical
  let F : (Fin 1 → ℝ) × (Fin 0 → ℝ) → ℝ≥0∞ :=
    {p | p.1 0 = 0}.indicator (fun _ => 1)
  let g := fun (N r : ℕ) => upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)
  have hF : Measurable F := measurable_const.indicator
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst) measurable_const)
  have hunit : ∀ p, F p ≤ 1 := by
    intro p
    by_cases hp : p.1 0 = 0 <;> simp [F,hp]
  have hsup : ∀ᶠ N : ℕ in atTop, ∀ p, F p ≠ 0 →
      (∀ r : Fin 1, p.1 r ≤ g N r) ∧
      (∀ r : Fin (k N+1), p.1 0 + (k N:ℝ)^(1/3:ℝ) ≤ g N r) := by
    filter_upwards [hmargin] with N hN
    intro p hp
    have hzero : p.1 0 = 0 := by
      by_contra h
      exact hp (by simp [F,h])
    refine ⟨?_,?_⟩
    · intro r
      have hr : r = 0 := Subsingleton.elim _ _
      rw [hr,hzero]
      exact (by positivity : 0 ≤ (k N:ℝ)^(1/3:ℝ)).trans (hN 0)
    · intro r
      simpa only [hzero,zero_add] using hN r
  have hfloor := eventually_exp_floor_mul_cubic_survival_ge (h₀+2*ε) 0 ε
    (by linarith) hε (fun _ => 1) (by simp)
  have hgood : (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∑ r ∈ A N, State.markedPathCount 0
          (relativeSpinalWeight (ι := ℕ) realPotential) 0 F
          (stateTree (fun y e => y+φ e) 0 (ω r)) <
        ENNReal.ofReal (Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+ε)))}) ≠ ∞ := by
    apply tsum_measure_ne_top_of_eventually_subset_union _ (fun _ => ∅) (fun _ => ∅) _ (by simp) (by simp)
    filter_upwards [hfloor] with N hN
    intro ω hω
    exfalso
    change (∑ r ∈ A N, State.markedPathCount 0
          (relativeSpinalWeight (ι := ℕ) realPotential) 0 F
          (stateTree (fun y e => y+φ e) 0 (ω r))) <
        ENNReal.ofReal (Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+ε))) at hω
    apply not_lt_of_ge _ hω
    simp only [F,markedPathCount_root_indicator,Finset.sum_const, nsmul_eq_mul,mul_one,hA]
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    dsimp only at hN
    rw [show h₀+2*ε-0-ε = h₀+ε by ring] at hN
    linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊]
  have h := tsum_measure_barrier_prefix_family_failure_of_marked_grid_ne_top φ μ
    (relativeSpinalWeight (ι := ℕ) realPotential)
    (relativeSpinalWeight_measurable_fixedSlot realPotential) A (fun _ => 0) k
    (fun N => (k N:ℝ)^(1/3:ℝ)) g (fun _ => F) (fun _ => hF) (fun _ => hunit)
    (by
      filter_upwards [hsup] with N hN
      intro p hp
      refine ⟨(hN p hp).1,?_⟩
      intro r
      simpa only [Nat.zero_add,show (⟨0,Nat.lt_succ_self 0⟩ : Fin 1) = 0 from Subsingleton.elim _ _] using (hN p hp).2 r) (h₀+ε) (ε/4) (ε/4)
    (by linarith) (by positivity) (by linarith) hk hq hgood
  apply ne_top_of_le_ne_top h
  apply tsum_le_tsum
  intro N
  apply measure_mono
  intro ω hω
  obtain ⟨j,hj⟩ := hω
  refine ⟨j,?_⟩
  rintro ⟨T,hT,hpath⟩
  apply hj
  refine ⟨T,hT,?_⟩
  intro p hp
  obtain ⟨hpa,hplen,hps,hph⟩ := hpath p hp
  refine ⟨hpa,by simpa only [Nat.zero_add] using hplen,hps,?_⟩
  intro r
  let r' : Fin (0+(j:ℕ)+1) := ⟨r,by simpa only [Nat.zero_add] using r.isLt⟩
  simpa only [pathHistory,r',g] using hph r'

theorem ae_eventually_barrier_prefix_family_of_initial_grid
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (upper : C(unitInterval,ℝ)) (_hu : 0 < upper ⊥)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, k N ≤ N)
    (hq : ∀ᶠ N : ℕ in atTop, Real.exp (-((N:ℝ)^(1/3:ℝ))*(ε/4)) ≤
      (offspringFieldLaw μ (hasPathHistoryIn φ (k N) 0
        {y | ∀ r, y r ≤ (k N:ℝ)^(1/3:ℝ)})).toReal)
    (hmargin : ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      (k N:ℝ)^(1/3:ℝ) ≤ upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ j : Fin (k N+1), ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin ((j:ℕ)+1), pathHistory φ j 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
  have hfinite := tsum_measure_barrier_prefix_family_failure_of_initial_grid_ne_top φ μ upper _hu h₀ ε hh₀ hε
    A hA k hk hq hmargin
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro j
  by_contra hbad
  exact hn ⟨j,hbad⟩

theorem exists_uniform_small_mesh_barrier_prefix_family_failure_of_initial_grid
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (upper : C(unitInterval,ℝ)) (hu : 0 < upper ⊥)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    : ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      (∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η^3) →
      (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ j : Fin (k N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin ((j:ℕ)+1), pathHistory φ j 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)}) ≠ ∞ := by
  obtain ⟨η₀,hη₀,hq⟩ := exists_uniform_cubic_survival_ge_of_small_mesh φ μ hb hcenter hvar htail
    (ε/4) (by positivity)
  obtain ⟨ρ,hρ,hmod⟩ := exists_uniform_modulus_clipped_boundary upper (upper ⊥/2) (by positivity)
  obtain ⟨η,hη,hη₁,hη₂,hη₃,hη₄⟩ := exists_mesh_bounds η₀ (upper ⊥) ρ hη₀ hu hρ
  refine ⟨η,hη,?_⟩
  intro k hk hkmesh
  have hk₀ : ∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η₀^3 := by
    filter_upwards [hkmesh] with N hN
    exact hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hη₁ 3) (Nat.cast_nonneg _))
  have hkN : ∀ᶠ N : ℕ in atTop, k N ≤ N := by
    filter_upwards [hkmesh] with N hN
    have hh : (k N:ℝ) ≤ (N:ℝ) := hN.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hη₃ (Nat.cast_nonneg (α := ℝ) N))
    exact_mod_cast hh
  have ht : Tendsto (fun N : ℕ => ((0:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 ((⊥ : unitInterval):ℝ)) := by
    simp
  have hmargin := eventually_interblock_boundary_margin upper ⊥ (upper ⊥) η ρ hu hη.le hη₂ hρ
      hη₄ hmod (fun _ => 0) k ht hkmesh
  have hmargin' : ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      (k N:ℝ)^(1/3:ℝ) ≤ upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
    filter_upwards [hmargin] with N hN
    intro r
    simpa only [sub_self,zero_mul,zero_add,Nat.zero_add] using hN r
  exact tsum_measure_barrier_prefix_family_failure_of_initial_grid_ne_top φ μ upper hu h₀ ε hh₀ hε A hA
    k hkN (hq k hk hk₀) hmargin'

theorem exists_uniform_small_mesh_barrier_prefix_family_of_initial_grid
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x^2 ∂(tiltedPotentialLaw φ (-1) μ))
    (htail : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (upper : C(unitInterval,ℝ)) (hu : 0 < upper ⊥)
    (h₀ ε : ℝ) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (A : ℕ → Finset ℕ) (hA : ∀ n, (A n).card = ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(h₀+2*ε))⌋₊)
    : ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      (∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η^3) →
      ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ j : Fin (k N+1), ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*(h₀+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin ((j:ℕ)+1), pathHistory φ j 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
  obtain ⟨η,hη,hbound⟩ := exists_uniform_small_mesh_barrier_prefix_family_failure_of_initial_grid φ μ hb hcenter
    hvar htail upper hu h₀ ε hh₀ hε A hA
  refine ⟨η,hη,?_⟩
  intro k hk hkmesh
  have hfinite := hbound k hk hkmesh
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro j
  by_contra hbad
  exact hn ⟨j,hbad⟩

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
