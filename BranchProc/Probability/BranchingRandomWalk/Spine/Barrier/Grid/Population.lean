/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.Interpolation

/-!
# Finite-mesh covering and simultaneous killed population bounds

## Public declarations

* `coveringMeshLength`: The integer mesh length floor(N/m)+1.
* `coveringMeshLength_covers`: Every t≤N has t=i k+r with i<m and r≤k.
* `tendsto_coveringMeshLength_ratio`: k/N→1/m.
* `tendsto_coveringMeshLength`: The integer mesh length tends to infinity when m>0.
* `coveringMeshPoint`: The normalized mesh time i/m in [0,1].
* `coveringMeshPoint_lt_one`: Each left endpoint i/m is strictly below 1.
* `tendsto_coveringMeshStart_ratio`: The normalized integer start i k/N tends to i/m.
* `eventually_coveringMeshStart_le`: Each mesh start eventually lies at or before N.
* `eventually_mesh_width_close`: A small mesh transfers the uniform continuity bound to all intermediate generations.
* `exists_positive_nat_inv_lt`: For a>0 there is a positive integer m with 1/m<a.
* `ae_eventually_barrier_population_gt_width`: For every t≤N simultaneously, the surviving one-sided population exceeds exp(N^(1/3)width(t/N)) a.s.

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

noncomputable def coveringMeshLength (m N : ℕ) : ℕ := ⌊(N:ℝ)/(m:ℝ)⌋₊+1

theorem coveringMeshLength_covers (m N t : ℕ) (hm : 0 < m) (ht : t ≤ N) :
    ∃ i : Fin m, ∃ r : Fin (coveringMeshLength m N+1),
      t = (i:ℕ)*coveringMeshLength m N+r := by
  let k := coveringMeshLength m N
  have hk : 0 < k := by dsimp [k,coveringMeshLength]; positivity
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hle : (N:ℝ)/(m:ℝ) < (k:ℝ) := by
    dsimp [k,coveringMeshLength]
    push_cast
    exact Nat.lt_floor_add_one _
  have hN : N < m*k := by
    have h := (div_lt_iff₀ hmr).mp hle
    rw [mul_comm] at h
    exact_mod_cast h
  refine ⟨⟨t/k,(Nat.div_lt_iff_lt_mul hk).2 (ht.trans_lt hN)⟩,
    ⟨t%k,Nat.lt_succ_of_lt (Nat.mod_lt _ hk)⟩,?_⟩
  exact (Nat.mod_add_div t k).symm.trans (by ring)

theorem tendsto_coveringMeshLength_ratio (m : ℕ) (hm : 0 < m) :
    Tendsto (fun N : ℕ => (coveringMeshLength m N:ℝ)/(N:ℝ)) atTop (𝓝 (1/(m:ℝ))) := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have harg : Tendsto (fun N : ℕ => (N:ℝ)/(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hmr
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp harg
  have hfloor' : Tendsto (fun N : ℕ => (⌊(N:ℝ)/(m:ℝ)⌋₊:ℝ)/(N:ℝ)) atTop (𝓝 (1/(m:ℝ))) := by
    have h := hfloor.div_const (m:ℝ)
    apply h.congr
    intro N
    simp only [Function.comp_apply]
    rw [div_div,div_mul_cancel₀ _ hmr.ne']
  have hone : Tendsto (fun N : ℕ => (1:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    rw [show (fun N : ℕ => (1:ℝ)/(N:ℝ)) = (fun r : ℝ => r⁻¹) ∘ (fun N : ℕ => (N:ℝ)) by funext N; simp [one_div]]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := hfloor'.add hone
  simpa only [add_zero,coveringMeshLength,Nat.cast_add,Nat.cast_one,add_div] using h

theorem tendsto_coveringMeshLength (m : ℕ) (hm : 0 < m) :
    Tendsto (coveringMeshLength m) atTop atTop := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have harg : Tendsto (fun N : ℕ => (N:ℝ)/(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hmr
  have hfloor := tendsto_nat_floor_atTop.comp harg
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [hfloor.eventually (eventually_ge_atTop k)] with N hN
  exact hN.trans (Nat.le_succ _)

noncomputable def coveringMeshPoint {m : ℕ} (i : Fin m) : unitInterval :=
  ⟨(i:ℕ)/(m:ℝ),by positivity,by
    apply (div_le_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)).mpr
    simpa only [one_mul] using (show ((i:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast i.isLt.le)⟩

theorem coveringMeshPoint_lt_one {m : ℕ} (i : Fin m) :
    (coveringMeshPoint i:ℝ) < 1 := by
  apply (div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)).mpr
  simpa only [one_mul] using (show ((i:ℕ):ℝ) < (m:ℝ) by exact_mod_cast i.isLt)

theorem tendsto_coveringMeshStart_ratio {m : ℕ} (i : Fin m) :
    Tendsto (fun N : ℕ => (((i:ℕ)*coveringMeshLength m N:ℕ):ℝ)/(N:ℝ))
      atTop (𝓝 (coveringMeshPoint i:ℝ)) := by
  have h := (tendsto_coveringMeshLength_ratio m (Nat.zero_lt_of_lt i.isLt)).const_mul ((i:ℕ):ℝ)
  simpa only [coveringMeshPoint,Nat.cast_mul,mul_div_assoc,mul_one_div] using h

theorem eventually_coveringMeshStart_le {m : ℕ} (i : Fin m) :
    ∀ᶠ N : ℕ in atTop, (i:ℕ)*coveringMeshLength m N ≤ N := by
  have h := (tendsto_coveringMeshStart_ratio i).eventually_lt_const (coveringMeshPoint_lt_one i)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with N hN hpos
  have hNR : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hh := (div_lt_iff₀ hNR).mp hN
  rw [one_mul] at hh
  exact_mod_cast hh.le

theorem eventually_mesh_width_close
    (w : C(unitInterval,ℝ)) (v : unitInterval) (c ρ : ℝ) (hρ : 0 < ρ)
    (hmod : ∀ x y : ℝ, |x-y| < ρ →
      |w (Set.projIcc 0 1 zero_le_one x) - w (Set.projIcc 0 1 zero_le_one y)| < c)
    (s k : ℕ → ℕ)
    (ht : Tendsto (fun N => (s N:ℝ)/(N:ℝ)) atTop (𝓝 (v:ℝ)))
    (hk : ∀ᶠ N : ℕ in atTop, (k N:ℝ)/(N:ℝ) ≤ ρ/2) :
    ∀ᶠ N : ℕ in atTop, ∀ r : Fin (k N+1),
      w (Set.projIcc 0 1 zero_le_one (((s N+r:ℕ):ℝ)/N)) < w v+c := by
  have ht' : ∀ᶠ N : ℕ in atTop, |(s N:ℝ)/(N:ℝ)-(v:ℝ)| < ρ/2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp ht) (ρ/2) (by positivity)
  filter_upwards [ht',hk,eventually_ge_atTop (1:ℕ)] with N htn hkn hN
  intro r
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hr : (r:ℕ) ≤ k N := Nat.le_of_lt_succ r.isLt
  have hrr : (r:ℝ)/(N:ℝ) ≤ ρ/2 := by
    refine (div_le_div_of_nonneg_right ?_ hNR.le).trans hkn
    exact_mod_cast hr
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
  linarith [(abs_lt.mp hm).2]

theorem exists_positive_nat_inv_lt (a : ℝ) (ha : 0 < a) :
    ∃ m : ℕ, 0 < m ∧ 1/(m:ℝ) < a := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/a)
  have hm' : 0 < (m:ℝ) := (by positivity : 0 < 1/a).trans hm
  refine ⟨m,by exact_mod_cast hm',?_⟩
  exact (div_lt_iff₀ hm').mpr (by
    have h := (div_lt_iff₀ ha).mp hm
    rwa [mul_comm] at h)

set_option maxHeartbeats 1000000 in
theorem tsum_measure_barrier_population_failure_ne_top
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
    (hwidth₀ : upper ⊥ - lower ⊥ = h₀) :
    (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ t : Fin (N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper-lower) (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)))) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = t ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin ((t:ℕ)+1), pathHistory φ t 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)}) ≠ ∞ := by
  classical
  let : IsProbabilityMeasure (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  have htail₁ := tendsto_marked_cubic_tail_of_smaller_cutoff
    (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) (ε/4) 1 (by linarith) htail
  have htail₁' : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
    (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
    {z | Real.log (1+Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0) := by
    simpa only [one_mul] using htail₁
  obtain ⟨η₀,hη₀,hinit⟩ := exists_uniform_small_mesh_barrier_prefix_family_failure_of_initial_grid
    φ μ hb hcenter hvar htail₁' upper hu h₀ ε hh₀ hε A hA
  obtain ⟨η₁,hη₁,hpos⟩ := exists_uniform_small_mesh_barrier_prefix_family_failure_of_positive_grid
    φ μ hb hcenter hvar hEscape lower upper hw h₀ ε hh₀ hε hbalance hl hu htail hεw hε4 A hA
  obtain ⟨ρ,hρ,hmod⟩ := exists_uniform_modulus_clipped_boundary (upper-lower) (ε/2) (by positivity)
  obtain ⟨m,hm,hms⟩ := exists_positive_nat_inv_lt (min (min (η₀^3) (η₁^3)) (ρ/2))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  let k := coveringMeshLength m
  have hk := tendsto_coveringMeshLength m hm
  have hkr := tendsto_coveringMeshLength_ratio m hm
  have hr₀ : 1/(m:ℝ) < η₀^3 := hms.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr₁ : 1/(m:ℝ) < η₁^3 := hms.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr₂ : 1/(m:ℝ) < ρ/2 := hms.trans_le (min_le_right _ _)
  have hk₀ : ∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η₀^3 := by
    filter_upwards [hkr.eventually_lt_const hr₀,eventually_ge_atTop (1:ℕ)] with N hr hN
    have hNR : 0 < (N:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    exact ((div_lt_iff₀ hNR).mp hr).le.trans_eq (mul_comm _ _)
  have hk₁ : ∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ (N:ℝ)*η₁^3 := by
    filter_upwards [hkr.eventually_lt_const hr₁,eventually_ge_atTop (1:ℕ)] with N hr hN
    have hNR : 0 < (N:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    exact ((div_lt_iff₀ hNR).mp hr).le.trans_eq (mul_comm _ _)
  have hk₂ : ∀ᶠ N : ℕ in atTop, (k N:ℝ)/(N:ℝ) ≤ ρ/2 := by
    filter_upwards [hkr.eventually_lt_const hr₂] with N hN
    exact hN.le
  let s := fun (i : Fin m) N => (i:ℕ)*k N
  let v := fun i : Fin m => coveringMeshPoint i
  have hwidth (i : Fin m) := eventually_mesh_width_close (upper-lower) (v i) (ε/2) ρ hρ hmod
    (s i) k (tendsto_coveringMeshStart_ratio i) hk₂
  have hblocks (i : Fin m) :
      (∑' N : ℕ, (RootIndexed.stepFieldLaw (Root := ℕ) μ)
      {ω | ∃ j : Fin (k N+1), ¬ ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper (v i)-lower (v i))+ε-ε/4-ε/4)) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = s i N+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (s i N+(j:ℕ)+1), pathHistory φ (s i N+j) 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ)}) ≠ ∞ := by
    by_cases hi : (i:ℕ)=0
    · have hv : v i = ⊥ := by
        apply Subtype.ext
        simp [v,coveringMeshPoint,hi]
      have hs : ∀ N, s i N = 0 := by simp [s,hi]
      apply ne_top_of_le_ne_top (hinit k hk hk₀)
      apply tsum_le_tsum
      intro N
      apply measure_mono
      intro ω hω
      obtain ⟨j,hj⟩ := hω
      refine ⟨j,?_⟩
      rintro ⟨T,hT,hpath⟩
      apply hj
      refine ⟨T,by simpa only [hv,hwidth₀] using hT,?_⟩
      intro p hp
      obtain ⟨hpa,hplen,hps,hph⟩ := hpath p hp
      refine ⟨hpa,by simp only [hs,Nat.zero_add,hplen],hps,?_⟩
      intro r
      let r' : Fin ((j:ℕ)+1) := ⟨r,by simpa only [hs,Nat.zero_add] using r.isLt⟩
      simpa only [pathHistory,r'] using hph r'
    · have hv : 0 < (v i:ℝ) := by
        change 0 < ((i:ℕ):ℝ)/(m:ℝ)
        exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (by exact_mod_cast hm)
      exact hpos (v i) hv (s i) (eventually_coveringMeshStart_le i)
        (tendsto_coveringMeshStart_ratio i) k hk hk₁
  apply tsum_measure_ne_top_of_eventually_subset_iUnion (RootIndexed.stepFieldLaw (Root := ℕ) μ) _ _ hblocks
  filter_upwards [Filter.eventually_all.2 hwidth] with N hwN
  intro ω hω
  obtain ⟨t,htbad⟩ := hω
  obtain ⟨i,j,hij⟩ := coveringMeshLength_covers m N t hm (Nat.le_of_lt_succ t.isLt)
  have ht : (t:ℕ) = s i N+j := hij
  apply Set.mem_iUnion.mpr
  refine ⟨i,j,?_⟩
  rintro ⟨T,hT,hpath⟩
  apply htbad
  have hwt := hwN i j
  rw [← ht] at hwt
  refine ⟨T,lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hT,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    change upper (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)) -
      lower (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)) ≤ (upper (v i)-lower (v i))+ε-ε/4-ε/4
    change upper (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)) -
      lower (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)) < upper (v i)-lower (v i)+ε/2 at hwt
    linarith
  · intro p hp
    obtain ⟨hpa,hplen,hps,hph⟩ := hpath p hp
    refine ⟨hpa,hplen.trans ht.symm,hps,?_⟩
    intro r
    let r' : Fin (s i N+(j:ℕ)+1) := ⟨r,by rw [← ht]; exact r.isLt⟩
    simpa only [pathHistory,r'] using hph r'

theorem ae_eventually_barrier_population_gt_width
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
    (hwidth₀ : upper ⊥ - lower ⊥ = h₀) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root := ℕ) μ), ∀ᶠ N : ℕ in atTop,
      ∀ t : Fin (N+1), ∃ T : Finset (ℕ × TreeNode ℕ),
        Real.exp ((N:ℝ)^(1/3:ℝ)*((upper-lower) (Set.projIcc 0 1 zero_le_one ((t:ℝ)/N)))) < T.card ∧
        ∀ p ∈ T, p.1 ∈ A N ∧ p.2.length = t ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin ((t:ℕ)+1), pathHistory φ t 0 (ω p.1) p.2 r ≤
            upper (Set.projIcc 0 1 zero_le_one ((r:ℝ)/N))*(N:ℝ)^(1/3:ℝ) := by
  have hfinite := tsum_measure_barrier_population_failure_ne_top φ μ hb hcenter hvar hEscape lower upper hw
    h₀ ε hh₀ hε hbalance hl hu htail hεw hε4 A hA hwidth₀
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro j
  by_contra hbad
  exact hn ⟨j,hbad⟩

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
