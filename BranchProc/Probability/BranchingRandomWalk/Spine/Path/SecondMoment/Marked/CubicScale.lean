/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked.Corridor
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.CubicScale
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.IntervalSections

/-!
# Second moment of marked counts on an integer corridor grid

## Public declarations

* `markedCount_secondMoment_le_of_suffix_exponentialEnvelope`: An exponential envelope on the MRCA suffix probabilities bounds the second moment by the finite sum of envelope terms.
* `eventually_markedCount_secondMoment_le_at_cubic_scale`: Under integrated boundary balance, E[C_k²] ≤ exp(a(b+2width(k/n)+δ+2η)+log(k+1)), uniformly k≤n.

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
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped ENNReal NNReal Topology BigOperators

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor

/-- The finite MRCA suffix sum has an exponential envelope even for
non-affine barriers. This uses the existing marked-count second moment
and no second moment of the offspring family itself. -/
theorem markedCount_secondMoment_le_of_suffix_exponentialEnvelope
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R))
    (b : ℕ → ℝ)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ history (n-k) y increment j ∧
        history (n-k) y increment j ≤ V (k+j)} ≤ ENNReal.ofReal (Real.exp (b k)))
    (q τ : ℝ) (hq : 0 ≤ q)
    (hsuffix : ∀ k < n, V n-L (k+1)+R+b (k+1) ≤ q)
    (hfactor : (n : ℝ≥0∞)+1 ≤ ENNReal.ofReal (Real.exp τ)) :
    (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t)^2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp (V n+b 0+q+τ)) := by
  have hm := (markedCount_probability_ratio_of_exponentialTubeBounds
    φ μ hb n L V R hF hunit hpath hmark b hprob).2.2.1
  let Q := ENNReal.ofReal (Real.exp q)
  have hQ : 1 ≤ Q := by
    simpa [Q] using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hq)
  have hsum : (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) *
      ENNReal.ofReal (Real.exp (b (k+1)))) ≤ (n : ℝ≥0∞)*Q := by
    calc
      _ ≤ ∑ _k ∈ Finset.range n, Q := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hsuffix k (Finset.mem_range.mp hk)))
      _ = _ := by simp
  have hbracket : 1 + (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) *
      ENNReal.ofReal (Real.exp (b (k+1)))) ≤ ENNReal.ofReal (Real.exp τ)*Q := by
    calc
      _ ≤ Q + (n : ℝ≥0∞)*Q := add_le_add hQ hsum
      _ = ((n : ℝ≥0∞)+1)*Q := by rw [add_mul,one_mul,add_comm]
      _ ≤ _ := mul_le_mul' hfactor le_rfl
  refine hm.trans ?_
  calc
    _ ≤ ENNReal.ofReal (Real.exp (V n)) *
        ((ENNReal.ofReal (Real.exp τ)*Q)* ENNReal.ofReal (Real.exp (b 0))) :=
      mul_le_mul' le_rfl (mul_le_mul' hbracket le_rfl)
    _ = _ := by
      dsimp [Q]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 1
      congr 1
      ring


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor

/-- Second moment on the original discrete grid, at every terminal generation
k ≤ n, for the integrated reflected boundary L = b + energy. The logarithmic
factor is left explicit, so the estimate is uniform including k = 0. -/
theorem eventually_markedCount_secondMoment_le_at_cubic_scale
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (F : (n k : ℕ) → (Fin (k+1) → ℝ) × (Fin k → ℝ) → ℝ≥0∞)
    (hF : ∀ n k, Measurable (F n k)) (hunit : ∀ n k p, F n k p ≤ 1)
    (hpath : ∀ n k p, F n k p ≠ 0 → ∀ j : Fin (k+1),
      (n:ℝ)^(1/3:ℝ)* lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) ≤ p.1 j ∧
      p.1 j ≤ (n:ℝ)^(1/3:ℝ)* upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)))
    (hmark : ∀ n k p, F n k p ≠ 0 → ∀ j : Fin k,
      p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) k (F n k) t)^2
        ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ) *
        (b+2*(upper-lower) (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))+δ+2*η) +
        Real.log ((k:ℝ)+1))) := by
  filter_upwards [eventually_spineIntervalProbability_le_exp_at_cubic_scale
    φ μ hb hcenter hvar hEscape lower upper hw hη, eventually_gt_atTop (0:ℕ)] with n hn hnpos
  intro k hk
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let L := fun j : ℕ => a * lower (t j)
  let V := fun j : ℕ => a * upper (t j)
  let D := fun s : ℝ => continuousBoundaryDensity 2 lower upper (Set.projIcc 0 1 zero_le_one s)
  let c := Real.pi^2/2 * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
  let I := fun j : ℕ => c * (∫ s in (0:ℝ)..((j:ℝ)/n), D s)
  let B := fun i : ℕ => a * (I i - I k + η)
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht (j : ℕ) (hj : j ≤ n) : (t j:ℝ) = (j:ℝ)/n :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one (by exact_mod_cast hnpos)).2 (by exact_mod_cast hj)⟩)
  have hL (j : ℕ) (hj : j ≤ n) : lower (t j) = b + I j := by
    rw [hbalance, ht j hj]
    dsimp [I,c,D]
    ring
  have hI0 : I 0 = 0 := by simp [I]
  have hD : Continuous D :=
    (continuous_continuousBoundaryDensity 2 lower upper (fun t => sub_pos.mpr (hw t))).comp continuous_projIcc
  have hprob : ∀ i ≤ k, ∀ y : ℝ, tiltedIncrementFieldLaw φ μ {increment |
      ∀ j : Fin (k-i+1), L (i+j) ≤ history (k-i) y increment j ∧
        history (k-i) y increment j ≤ V (i+j)} ≤ ENNReal.ofReal (Real.exp (B i)) := by
    intro i hi y
    have h := hn i k hi hk y
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hD.intervalIntegrable (μ := volume) 0 ((i:ℝ)/n))
      (hD.intervalIntegrable (μ := volume) ((i:ℝ)/n) ((k:ℝ)/n))
    have hdiff : I i - I k = -c * (∫ s in ((i:ℝ)/n)..((k:ℝ)/n), D s) := by
      dsimp [I]
      rw [← hsplit]
      ring
    convert h using 2
    congr 1
    dsimp [B]
    rw [hdiff]
    dsimp [D,a,c]
    ring
  let w := (upper-lower) (t k)
  have hw' : 0 < w := sub_pos.mpr (hw (t k))
  let q := a*(w+δ+η)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsuffix : ∀ j < k, V k - L (j+1) + δ*a + B (j+1) ≤ q := by
    intro j hj
    dsimp [V,L,B,q,w]
    simp only [ContinuousMap.sub_apply]
    rw [hL (j+1) (by omega), hL k hk]
    nlinarith
  have hfactor : (k : ℝ≥0∞)+1 ≤ ENNReal.ofReal (Real.exp (Real.log ((k:ℝ)+1))) := by
    rw [Real.exp_log (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)]
    simp
  have h := markedCount_secondMoment_le_of_suffix_exponentialEnvelope φ μ hb k L V (δ*a)
    (hF n k) (hunit n k) (hpath n k) (hmark n k) B hprob q (Real.log ((k:ℝ)+1))
    hq hsuffix hfactor
  refine h.trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp [V,B,q,w]
  simp only [hI0]
  simp only [ContinuousMap.sub_apply]
  have hl := hL k hk
  dsimp only [a, t] at hl ⊢
  rw [hl]
  nlinarith


/-- The terminal restriction sharpens the second moment without changing the
intermediate corridor, by tightening only the final upper bound. -/
theorem eventually_markedCount_secondMoment_le_at_cubic_scale_terminal_gap
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw φ (-1) μ = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂tiltedPotentialLaw φ (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hbalance : ∀ t : unitInterval, lower t = b + Real.pi^2/2 *
      (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one s)) * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ))
    (F : (n k : ℕ) → (Fin (k+1) → ℝ) × (Fin k → ℝ) → ℝ≥0∞)
    (hF : ∀ n k, Measurable (F n k)) (hunit : ∀ n k p, F n k p ≤ 1)
    (hpath : ∀ n k p, F n k p ≠ 0 → ∀ j : Fin (k+1),
      (n:ℝ)^(1/3:ℝ)* lower (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)) ≤ p.1 j ∧
      p.1 j ≤ (n:ℝ)^(1/3:ℝ)* upper (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)))
    (hmark : ∀ n k p, F n k p ≠ 0 → ∀ j : Fin k,
      p.2 j ≤ Real.log (1+Real.exp (δ*(n:ℝ)^(1/3:ℝ))))
    (gap : ℕ → ℕ → ℝ) (hγ : ∀ n k, 0 ≤ gap n k)
    (hterminal : ∀ n k p, F n k p ≠ 0 →
      p.1 (Fin.last k) ≤ (n:ℝ)^(1/3:ℝ)*(upper (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))-gap n k))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, gap n k ≤ (upper-lower) (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)) →
      (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) k (F n k) t)^2
        ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ) *
        (b+2*((upper-lower) (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n))-gap n k)+δ+2*η) +
        Real.log ((k:ℝ)+1))) := by
  filter_upwards [eventually_spineIntervalProbability_le_exp_at_cubic_scale
    φ μ hb hcenter hvar hEscape lower upper hw hη, eventually_gt_atTop (0:ℕ)] with n hn hnpos
  intro k hk hγw
  let a := (n:ℝ)^(1/3:ℝ)
  let t := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  let L := fun j : ℕ => a * lower (t j)
  let V := fun j : ℕ => a * upper (t j)
  let V' := fun j : ℕ => if j=k then a*(upper (t j)-gap n k) else V j
  let D := fun s : ℝ => continuousBoundaryDensity 2 lower upper (Set.projIcc 0 1 zero_le_one s)
  let c := Real.pi^2/2 * (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ)
  let I := fun j : ℕ => c * (∫ s in (0:ℝ)..((j:ℝ)/n), D s)
  let B := fun i : ℕ => a * (I i - I k + η)
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht (j : ℕ) (hj : j ≤ n) : (t j:ℝ) = (j:ℝ)/n :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one (by exact_mod_cast hnpos)).2 (by exact_mod_cast hj)⟩)
  have hL (j : ℕ) (hj : j ≤ n) : lower (t j) = b + I j := by
    rw [hbalance, ht j hj]
    dsimp [I,c,D]
    ring
  have hI0 : I 0 = 0 := by simp [I]
  have hD : Continuous D :=
    (continuous_continuousBoundaryDensity 2 lower upper (fun t => sub_pos.mpr (hw t))).comp continuous_projIcc
  have hprob : ∀ i ≤ k, ∀ y : ℝ, tiltedIncrementFieldLaw φ μ {increment |
      ∀ j : Fin (k-i+1), L (i+j) ≤ history (k-i) y increment j ∧
        history (k-i) y increment j ≤ V (i+j)} ≤ ENNReal.ofReal (Real.exp (B i)) := by
    intro i hi y
    have h := hn i k hi hk y
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hD.intervalIntegrable (μ := volume) 0 ((i:ℝ)/n))
      (hD.intervalIntegrable (μ := volume) ((i:ℝ)/n) ((k:ℝ)/n))
    have hdiff : I i - I k = -c * (∫ s in ((i:ℝ)/n)..((k:ℝ)/n), D s) := by
      dsimp [I]
      rw [← hsplit]
      ring
    convert h using 2
    congr 1
    dsimp [B]
    rw [hdiff]
    dsimp [D,a,c]
    ring
  have hV (j : ℕ) : V' j ≤ V j := by
    dsimp [V',V]
    split
    · exact mul_le_mul_of_nonneg_left (by linarith [hγ n k]) ha
    · rfl
  have hVlast : V' k = a*(upper (t k)-gap n k) := by simp [V']
  have hpath' : ∀ p, F n k p ≠ 0 → ∀ j : Fin (k+1), L j ≤ p.1 j ∧ p.1 j ≤ V' j := by
    intro p hp j
    refine ⟨(hpath n k p hp j).1,?_⟩
    by_cases hj : (j:ℕ)=k
    · have hj' : j=Fin.last k := Fin.ext hj
      subst j
      simpa [V',a,t] using hterminal n k p hp
    · simpa [V',hj,V,L,a,t] using (hpath n k p hp j).2
  have hprob' : ∀ i ≤ k, ∀ y : ℝ, tiltedIncrementFieldLaw φ μ {increment |
      ∀ j : Fin (k-i+1), L (i+j) ≤ history (k-i) y increment j ∧
        history (k-i) y increment j ≤ V' (i+j)} ≤ ENNReal.ofReal (Real.exp (B i)) := by
    intro i hi y
    refine (measure_mono ?_).trans (hprob i hi y)
    intro increment hinc j
    exact ⟨(hinc j).1, (hinc j).2.trans (hV _)⟩
  let w := (upper-lower) (t k)-gap n k
  have hw' : 0 ≤ w := sub_nonneg.mpr hγw
  let q := a*(w+δ+η)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsuffix : ∀ j < k, V' k - L (j+1) + δ*a + B (j+1) ≤ q := by
    intro j hj
    rw [hVlast]
    dsimp [L,B,q,w]
    simp only [ContinuousMap.sub_apply]
    rw [hL (j+1) (by omega), hL k hk]
    nlinarith
  have hfactor : (k : ℝ≥0∞)+1 ≤ ENNReal.ofReal (Real.exp (Real.log ((k:ℝ)+1))) := by
    rw [Real.exp_log (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)]
    simp
  have h := markedCount_secondMoment_le_of_suffix_exponentialEnvelope φ μ hb k L V' (δ*a)
    (hF n k) (hunit n k) hpath' (hmark n k) B hprob' q (Real.log ((k:ℝ)+1))
    hq hsuffix hfactor
  refine h.trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [hVlast]
  dsimp [B,q,w]
  simp only [hI0]
  simp only [ContinuousMap.sub_apply]
  have hl := hL k hk
  dsimp only [a, t] at hl ⊢
  rw [hl]
  nlinarith

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor
