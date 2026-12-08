/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.FirstMoment.MarkedEntrance
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.CubicScale
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.IntervalSections
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths

/-!
# First moment of a marked count in a moving corridor at the cubic scale

## Public declarations

* `movingCorridor_endpoint_firstMoment_lower`: The actual count retaining its endpoint window satisfies E[C] ≥ exp(terminalLower) times the tilted moving-corridor probability.
* `eventually_movingCorridor_endpoint_firstMoment_lower_at_cubic_scale`: Under finite variance and negligible marks, E[C] ≥ exp(a(terminal−radius−π²σ²tE/2−η)), where E is the reciprocal-width energy.
* `eventually_outer_movingCorridor_firstMoment_lower_at_cubic_scale`: Transfer the inner corridor first moment to a containing integer grid, retaining the upper endpoint constraint.
* `eventually_outer_grid_firstMoment_lower_at_cubic_scale`: Use continuous inner sections to obtain the original integrated-energy exponent for the outer grid with endpoint constraint.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, Corollary 3.5 and proof of Lemma 4.5, in the
reflected potential convention.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.MeasureTheory
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped ENNReal NNReal Topology BigOperators

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

/-- First moment restricted to the actual terminal window of a moving marked
corridor. The terminal lower and upper sections are intersected with the
endpoint restriction, not replaced by an unconstrained marked count. -/
theorem movingCorridor_endpoint_firstMoment_lower
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (hn : 0 < n)
    (lower upper : ℕ → ℝ) (R targetLower targetUpper : ℝ)
    (hinit : 0 ∈ Set.Icc (lower 0) (upper 0)) :
    let L : Fin (n+1) → ℝ := fun j =>
      if j.val = n then max (lower j) targetLower else lower j
    let U : Fin (n+1) → ℝ := fun j =>
      if j.val = n then min (upper j) targetUpper else upper j
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, L j ≤ p.1 j ∧ p.1 j ≤ U j) ∧
        ∀ j, p.2 j ≤ Real.log (1+Real.exp R)}
    ENNReal.ofReal (Real.exp targetLower) *
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (movingCorridorEndpointEvent (fun k => Set.Icc (lower k) (upper k))
           0 (Real.log (1+Real.exp R)) 0 n 0 (Set.Icc targetLower targetUpper)) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro L U G
  have hmean := markedCount_firstMoment_lower φ μ hb n L U R targetLower
  apply le_trans (mul_le_mul' le_rfl (measure_mono ?_)) hmean
  intro s hs
  have hpos (j : Fin (n+1)) :
      AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1) j =
        AdditivePath.displacement j (fun j => (s j).1) := by
    simpa only [AdditivePath.finitePrefix, zero_add] using
      AdditivePath.partialSum_eq_displacement (fun k : ℕ => (s k).1) j
  have hend : AdditivePath.displacement n (fun k => (s k).1) ∈
      Set.Icc targetLower targetUpper := by
    simpa only [zero_add, sub_zero] using hs.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    dsimp only
    rw [hpos]
    have hp : AdditivePath.displacement j (fun k => (s k).1) ∈ Set.Icc (lower j) (upper j) := by
      by_cases hj : j.val = 0
      · simpa only [hj, AdditivePath.displacement_zero] using hinit
      · have hx := hs.1.1 (j.val-1) (by omega)
        have he : j.val-1+1 = j.val := by omega
        simpa only [he, zero_add, sub_zero] using hx
    by_cases hj : j.val = n
    · have ht : AdditivePath.displacement j (fun k => (s k).1) ∈
          Set.Icc targetLower targetUpper := by simpa only [hj] using hend
      simpa only [L, U, hj, ite_eq_left, max_le_iff, le_min_iff] using
        And.intro (And.intro hp.1 ht.1) (And.intro hp.2 ht.2)
    · simpa only [L, U, ite_eq_right hj] using And.intro hp.1 hp.2
  · intro j
    exact hs.1.2 j j.isLt
  · have hsum : AdditivePath.displacement n (fun j => (s j).1) =
        ∑ j : Fin n, (s j).1 := by
      exact (_root_.Fin.sum_univ_eq_sum_range (fun j : ℕ => (s j).1) n).symm
    rw [← hsum]
    exact hend.1


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

/-- Finite-variance moving-corridor first moment at a cubic time scale,
with the genuine endpoint-constrained marked path count. -/
theorem eventually_movingCorridor_endpoint_firstMoment_lower_at_cubic_scale
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ))
    (lower upper : C(unitInterval, ℝ)) (terminal radius : ℝ)
    (hw : ∀ t, lower t < upper t) (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (htl : lower ⊤ < terminal) (htu : terminal < upper ⊤) (hradius : 0 < radius)
    (reference horizon : ℕ → ℕ) (href : Tendsto reference atTop atTop) {t : ℝ}
    (htpos : 0 < t) (ht : Tendsto (fun n => (horizon n : ℝ) / (reference n : ℝ)) atTop (𝓝 t))
    (R : ℕ → ℝ)
    (htail : Tendsto (fun n => ((reference n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1 + Real.exp (R n)) < z.2}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let a := (reference n : ℝ) ^ (1/3 : ℝ)
      let l : ℕ → ℝ := fun k => lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) * a
      let u : ℕ → ℝ := fun k => upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) * a
      let L : Fin (horizon n+1) → ℝ := fun j =>
        if j.val = horizon n then max (l j) ((terminal-radius)*a) else l j
      let U : Fin (horizon n+1) → ℝ := fun j =>
        if j.val = horizon n then min (u j) ((terminal+radius)*a) else u j
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j, L j ≤ p.1 j ∧ p.1 j ≤ U j) ∧
          ∀ j, p.2 j ≤ Real.log (1+Real.exp (R n))}
      ENNReal.ofReal (Real.exp ((terminal-radius - (Real.pi ^ 2) / 2 *
        continuousBoundaryRealEnergy 2 lower upper * t * (∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ)) - η) * a)) ≤
        ∫⁻ T, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
          (horizon n) (G.indicator (fun _ => 1)) T
          ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let : IsProbabilityMeasure ν :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  have hfst : ν.map Prod.fst = tiltedPotentialLaw φ (-1) μ :=
    tiltedMarkedPotentialLaw_fst φ (-1) μ (relativeSpinalWeight_measurable φ)
  have hcenter' : ∫ x, x ∂(ν.map Prod.fst) = 0 := by rw [hfst]; exact hcenter
  have hvar' : 0 < ∫ x, x ^ 2 ∂(ν.map Prod.fst) := by rw [hfst]; exact hvar
  have hp := eventually_continuousCorridorEndpointLowerRate_at_cubic_scale ν hcenter' hvar'
    lower upper 0 0 terminal radius hw hl le_rfl hu htl htu hradius reference horizon href htpos ht
    (fun n => Real.log (1 + Real.exp (R n))) htail hη
  have hh : ∀ᶠ n in atTop, 0 < horizon n := by
    filter_upwards [ht.eventually (lt_mem_nhds htpos)] with n hn
    by_contra h
    have hz : horizon n = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hn
  filter_upwards [hp, hh] with n hpn hn
  dsimp only
  let a := (reference n : ℝ) ^ (1/3 : ℝ)
  let l : ℕ → ℝ := fun k => lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) * a
  let u : ℕ → ℝ := fun k => upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) * a
  have hproj : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (⊥ : unitInterval) := by ext; simp
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hinit : 0 ∈ Set.Icc (l 0) (u 0) := by
    change lower (Set.projIcc 0 1 zero_le_one (((0:ℕ):ℝ) / horizon n)) * a ≤ 0 ∧
      0 ≤ upper (Set.projIcc 0 1 zero_le_one (((0:ℕ):ℝ) / horizon n)) * a
    simp only [Nat.cast_zero, zero_div, hproj]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hl.le ha, mul_nonneg hu.le ha⟩
  have hm := movingCorridor_endpoint_firstMoment_lower φ μ hb (horizon n) hn l u
      (R n) ((terminal-radius)*a) ((terminal+radius)*a) hinit
  have hp0 := hpn 0 (by simp)
  rw [hfst] at hp0
  simp only [zero_mul] at hp0
  refine le_trans ?_ hm
  rw [show (terminal - radius - Real.pi ^ 2 / 2 * continuousBoundaryRealEnergy 2 lower upper * t *
    (∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ)) - η) * a =
      (terminal-radius)*a + (-(Real.pi ^ 2)/2 * continuousBoundaryRealEnergy 2 lower upper * t *
      (∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ)) - η)*a by ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul' le_rfl hp0


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance
open BranchProc.ProbabilityTheory.BranchingProcess

/-- The marked count in the reference-grid corridor dominates the count
estimated in any uniformly included rescaled continuous inner corridor. -/
theorem eventually_outer_movingCorridor_firstMoment_lower_at_cubic_scale
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ))
    (lower upper l u : C(unitInterval, ℝ)) (terminal radius : ℝ)
    (hw : ∀ t, l t < u t) (hl : l ⊥ < 0) (hu : 0 < u ⊥)
    (htl : l ⊤ < terminal) (htu : terminal < u ⊤) (hradius : 0 < radius)
    (reference horizon : ℕ → ℕ) (href : Tendsto reference atTop atTop) {t : ℝ}
    (htpos : 0 < t) (ht : Tendsto (fun n => (horizon n : ℝ) / (reference n : ℝ)) atTop (𝓝 t))
    (R : ℕ → ℝ)
    (htail : Tendsto (fun n => ((reference n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1 + Real.exp (R n)) < z.2}) atTop (𝓝 0))
    (hin : ∀ᶠ n in atTop, ∀ k ≤ horizon n,
      Set.Icc (l (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)))
        (u (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n))) ⊆
      Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / reference n)))
        (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / reference n))))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let a := (reference n : ℝ) ^ (1/3 : ℝ)
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1), lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / reference n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / reference n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (R n))) ∧
           p.1 (Fin.last (horizon n)) ≤ (terminal+radius)*a)}
      ENNReal.ofReal (Real.exp ((terminal-radius - (Real.pi ^ 2) / 2 *
        continuousBoundaryRealEnergy 2 l u * t * (∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ)) - η) * a)) ≤
        ∫⁻ T, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
          (horizon n) (G.indicator (fun _ => 1)) T
          ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  filter_upwards [eventually_movingCorridor_endpoint_firstMoment_lower_at_cubic_scale φ μ hb hcenter hvar
    l u terminal radius hw hl hu htl htu hradius reference horizon href htpos ht R htail hη, hin] with n hfirst hi
  refine hfirst.trans (lintegral_mono ?_)
  intro T
  apply State.markedPathCount_mono_set
  rintro p ⟨hp, hm⟩
  refine ⟨fun j => ?_, hm, ?_⟩
  swap
  · have hj := hp (Fin.last (horizon n))
    exact (by simpa only [Fin.val_last, ite_true] using hj.2 :
      p.1 (Fin.last (horizon n)) ≤ min _ ((terminal+radius)*(reference n:ℝ)^(1/3:ℝ))).trans (min_le_right _ _)
  have hj := hp j
  have hl' : l (Set.projIcc 0 1 zero_le_one ((j : ℝ) / horizon n)) *
      (reference n : ℝ) ^ (1/3 : ℝ) ≤ p.1 j := by
    by_cases he : j.val = horizon n
    · exact (le_max_left _ _).trans (by simpa only [he, ite_true] using hj.1)
    · simpa only [he, ite_false] using hj.1
  have hu' : p.1 j ≤ u (Set.projIcc 0 1 zero_le_one ((j : ℝ) / horizon n)) *
      (reference n : ℝ) ^ (1/3 : ℝ) := by
    by_cases he : j.val = horizon n
    · exact (show p.1 j ≤ min (u (Set.projIcc 0 1 zero_le_one ((j : ℝ) / horizon n)) *
        (reference n : ℝ) ^ (1/3 : ℝ)) ((terminal+radius) * (reference n : ℝ) ^ (1/3 : ℝ)) from
        by simpa only [he, ite_true] using hj.2).trans (min_le_left _ _)
    · simpa only [he, ite_false] using hj.2
  let a := (reference n : ℝ) ^ (1/3 : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  by_cases hz : a = 0
  · change _ * a ≤ p.1 j ∧ p.1 j ≤ _ * a
    change _ * a ≤ p.1 j at hl'
    change p.1 j ≤ _ * a at hu'
    simpa only [hz, mul_zero] using And.intro hl' hu'
  have hap := lt_of_le_of_ne ha (Ne.symm hz)
  have hh := hi j (Nat.le_of_lt_succ j.isLt)
    (show p.1 j / a ∈ Set.Icc (l _) (u _) from
      ⟨(le_div_iff₀ hap).mpr hl', (div_le_iff₀ hap).mpr hu'⟩)
  exact ⟨(le_div_iff₀ hap).mp hh.1, (div_le_iff₀ hap).mp hh.2⟩


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance

/-- The outer grid count has the original section energy rate, with the
interior approximation error absorbed into an arbitrary positive exponent slack. -/
theorem eventually_outer_grid_firstMoment_lower_at_cubic_scale
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ))
    (lower upper : C(unitInterval, ℝ)) (terminal radius : ℝ)
    (hw : ∀ t, lower t < upper t) (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    {v : unitInterval} (hv : 0 < (v : ℝ))
    (htl : lower v < terminal) (htu : terminal < upper v) (hradius : 0 < radius)
    (reference horizon : ℕ → ℕ) (href : Tendsto reference atTop atTop)
    (hh : ∀ᶠ n in atTop, horizon n ≤ reference n)
    (ht : Tendsto (fun n => (horizon n : ℝ) / (reference n : ℝ)) atTop (𝓝 (v : ℝ)))
    (R : ℕ → ℝ)
    (htail : Tendsto (fun n => ((reference n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1 + Real.exp (R n)) < z.2}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let a := (reference n : ℝ) ^ (1/3 : ℝ)
      let G : Set ((Fin (horizon n+1) → ℝ) × (Fin (horizon n) → ℝ)) :=
        {p | (∀ j : Fin (horizon n+1),
          lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / reference n)) * a ≤ p.1 j ∧
          p.1 j ≤ upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / reference n)) * a) ∧
          ((∀ j, p.2 j ≤ Real.log (1+Real.exp (R n))) ∧
           p.1 (Fin.last (horizon n)) ≤ (terminal+radius)*a)}
      ENNReal.ofReal (Real.exp ((terminal-radius - (Real.pi ^ 2) / 2 *
        (∫ s in (0:ℝ)..(v:ℝ), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one s)) *
          (∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ)) - η) * a)) ≤
        ∫⁻ T, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
          (horizon n) (G.indicator (fun _ => 1)) T
          ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  let q := fun n => Set.projIcc 0 1 zero_le_one ((horizon n : ℝ) / reference n)
  have hq : Tendsto q atTop (𝓝 v) := by
    have h := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp ht
    simpa [q, Function.comp_def, Set.projIcc_of_mem zero_le_one v.property] using h
  let C : ℝ := Real.pi^2 / 2 * (v : ℝ) * ∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨ε,hε,hW,hL,hU,hTl,hTu,hE,hIn⟩ := exists_inner_corridorSection
    2 lower upper hw q hq hl hu htl htu (show 0 < η / (2*C) by positivity)
  let l := corridorSection lower ⊥ v + ContinuousMap.const unitInterval ε
  let u := corridorSection upper ⊥ v + ContinuousMap.const unitInterval (-ε)
  have hgrid := eventually_inner_corridor_grid_subset lower upper l u reference horizon href hh hIn
  have hfirst := eventually_outer_movingCorridor_firstMoment_lower_at_cubic_scale
    φ μ hb hcenter hvar lower upper l u terminal radius hW hL hU hTl hTu hradius
    reference horizon href hv ht R htail hgrid (show 0 < η/2 by positivity)
  have henergy := corridorSectionEnergy_mul_length_eq_intervalIntegral 2 lower upper ⊥ v
  change ((v : ℝ) - 0) * _ = ∫ x in (0:ℝ)..(v:ℝ),
    continuousBoundaryDensity 2 lower upper (Set.projIcc 0 1 zero_le_one x) at henergy
  rw [sub_zero] at henergy
  have hdiff := (abs_lt.mp hE).2
  have hmul := (mul_lt_mul_of_pos_left hdiff hC)
  have hcancel : C * (η / (2*C)) = η / 2 := by field_simp [ne_of_gt hC]
  rw [hcancel] at hmul
  have hmul' : C * continuousBoundaryRealEnergy 2 l u <
      C * continuousBoundaryRealEnergy 2 (corridorSection lower ⊥ v)
        (corridorSection upper ⊥ v) + η/2 := by
    change C * (_ - _) < η/2 at hmul
    linarith [mul_sub C (continuousBoundaryRealEnergy 2 l u)
      (continuousBoundaryRealEnergy 2 (corridorSection lower ⊥ v) (corridorSection upper ⊥ v))]
  filter_upwards [hfirst] with n hn
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hn
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← henergy]
  dsimp [C] at hmul'
  nlinarith


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance
