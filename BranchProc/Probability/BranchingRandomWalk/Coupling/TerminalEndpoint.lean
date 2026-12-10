/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.TerminalShortfall
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.Growth
/-!
# Terminal endpoint bound under a capacity regularity condition

The raw nonempty supercritical offspring law supplies a bounded growth
selector. A one-sided local little-o modulus of order one third at time one
suffices for the final capacity envelope. This yields a one-sided endpoint
estimate in probability, not the full theorem of Mallein.
-/
@[expose] public section
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
open scoped _root_.Classical _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- A linear endpoint modulus is sufficient for every positive backward slope. -/
theorem eventually_terminal_backward_slope_of_linear_bound (h : C(unitInterval, ℝ))
    (L c : ℝ) (hc : 0 < c)
    (hbound : ∀ t : unitInterval, h 1-h t ≤ L*(1-(t:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c := by
  have ht : Tendsto (fun n : ℕ => L*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=L)).mul ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_lt_const hc, eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro i hi
  have hp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  have hratio : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hp).2 hi'⟩
  have hproj : ((Set.projIcc 0 1 zero_le_one ((i:ℝ)/n):unitInterval):ℝ) = (i:ℝ)/n := by
    simp [Set.projIcc, hratio.1, hratio.2]
  have hh := hbound (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))
  rw [hproj] at hh
  have hr : (n:ℝ)^(1/3:ℝ) / n = (n:ℝ)^(-(2/3:ℝ)) := by
    nth_rw 2 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_sub hp]
    norm_num
  calc
    _ ≤ (n:ℝ)^(1/3:ℝ)*(L*(1-(i:ℝ)/n)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (n-i:ℕ)*(L*(n:ℝ)^(-(2/3:ℝ))) := by
      rw [← hr, Nat.cast_sub hi.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.le (by positivity)
/-- A local one-third Hölder upper increment bounds the discrete backward capacity slope. -/
theorem eventually_terminal_backward_slope_of_cubic_bound (h : C(unitInterval, ℝ))
    (L c r ζ : ℝ) (hL : 0 ≤ L) (hLc : L ≤ c) (hr : 0 < r) (hζ : 0 < ζ)
    (hbound : ∀ t : unitInterval, 1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c := by
  have ht := (BranchProc.Asymptotics.tendsto_cubic_terminal_window_ratio ζ hζ).eventually (lt_mem_nhds
    (show 1-r < (1:ℝ) by linarith))
  filter_upwards [ht] with n hn
  intro i hsmall hi
  have hp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  have hratio : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hp).2 hi'⟩
  have hproj : ((Set.projIcc 0 1 zero_le_one ((i:ℝ)/n):unitInterval):ℝ) = (i:ℝ)/n := by
    simp [Set.projIcc, hratio.1, hratio.2]
  have hnear : 1-r < (i:ℝ)/n := hn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hsmall) hp.le)
  have hh := hbound (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)) (by rwa [hproj])
  rw [hproj] at hh
  have hj : (1:ℝ) ≤ (n-i:ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hi)
  have hpow : (n:ℝ)^(1/3:ℝ)*(1-(i:ℝ)/n)^(1/3:ℝ) = ((n-i:ℕ):ℝ)^(1/3:ℝ) := by
    rw [← Real.mul_rpow hp.le (sub_nonneg.mpr hratio.2), Nat.cast_sub hi.le]
    congr 1
    field_simp
  calc
    _ ≤ (n:ℝ)^(1/3:ℝ)*(L*(1-(i:ℝ)/n)^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = L*((n-i:ℕ):ℝ)^(1/3:ℝ) := by rw [← mul_assoc, mul_comm ((n:ℝ)^(1/3:ℝ)) L, mul_assoc, hpow]
    _ ≤ L*((n-i:ℕ):ℝ) := mul_le_mul_of_nonneg_left
      (by simpa using Real.rpow_le_rpow_of_exponent_le hj (by norm_num : (1/3:ℝ) ≤ 1)) hL
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hLc (by positivity)

/-- Nonempty supercritical offspring yield a bounded binary selector and a positive growth margin. -/
theorem exists_bounded_terminal_growth (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ (S : Step.FiniteSelection ℕ ℝ) (M c d : ℝ), Measurable S.select ∧
      S.IsBoundedBy 2 ∧ (∀ ξ i, i ∈ S ξ → value' ξ i ≤ M) ∧
      0 < c ∧ c < d ∧ Real.exp d < ∫ ξ, ((S ξ).card : ℝ) ∂μ := by
  obtain ⟨M,S,hS,hcap,hedge,_,hm,_⟩ :=
    Selection.Stepwise.exists_bounded_supercritical_growth realPotential μ hne hsuper
  let d := Real.log (∫ ξ, ((S ξ).card : ℝ) ∂μ)/2
  have hd : 0 < d := div_pos (Real.log_pos hm) (by norm_num)
  refine ⟨S,M,d/2,d,hS,hcap,?_,by positivity,by linarith,?_⟩
  · intro ξ i hi
    simpa [Step.potentialValue',Step.potentialAt?,realPotential,value'_eq_getD] using hedge ξ i hi
  · rw [← Real.exp_log (zero_lt_one.trans hm)]
    apply Real.exp_lt_exp.mpr
    dsimp [d]
    linarith [Real.log_pos hm]
noncomputable local instance : LinearOrder (RootIndexed.TreeNode ℕ ℕ) := RootIndexed.addressLinearOrder ℕ ℕ
/-- The normalized endpoint estimate under a one-sided linear endpoint modulus. -/
theorem tendsto_terminal_endpoint_failure_of_linear_bound
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (L : ℝ) (hbound : ∀ t : unitInterval, h 1-h t ≤ L*(1-(t:ℝ)))
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card < capacity n n ∨
          ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) <
            RootIndexed.position (fun _ => 0) id ω q.1 q.2}) atTop (𝓝 0) := by
  obtain ⟨S,M,c,d,hS,hcap,hedge,hc,hcd,hrate⟩ := exists_bounded_terminal_growth μ hne hsuper
  refine tendsto_terminal_endpoint_failure_of_backward_slope μ hb hcenter hvar hEscape h hpos
    hlf S hS hcap M c d hedge hc hcd hrate ?_ δ hδ htail
  intro ζ hζ
  exact (eventually_terminal_backward_slope_of_linear_bound h L c hc hbound).mono
    (fun n hn i _ hi => hn i hi)
/-- The normalized endpoint estimate under a one-sided local little-o one-third modulus. -/
theorem tendsto_terminal_endpoint_failure_of_cubic_little_o
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    Tendsto (fun n : ℕ => (RootIndexed.stepFieldLaw (Root := ℕ) μ)
        {ω | (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card < capacity n n ∨
          ∃ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) <
            RootIndexed.position (fun _ => 0) id ω q.1 q.2}) atTop (𝓝 0) := by
  obtain ⟨S,M,c,d,hS,hcap,hedge,hc,hcd,hrate⟩ := exists_bounded_terminal_growth μ hne hsuper
  refine tendsto_terminal_endpoint_failure_of_backward_slope μ hb hcenter hvar hEscape h hpos
    hlf S hS hcap M c d hedge hc hcd hrate ?_ δ hδ htail
  intro ζ hζ
  obtain ⟨r,hr,hh⟩ := hbound c hc
  exact eventually_terminal_backward_slope_of_cubic_bound h c c r ζ hc.le le_rfl hr hζ hh
/-- The local one-third little-o endpoint modulus suffices for almost-sure one-sided control. -/
theorem ae_eventually_terminal_endpoint_control_of_cubic_little_o
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let capacity := fun n k : ℕ => ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h 0)⌋₊
    ∀ᵐ ω ∂RootIndexed.stepFieldLaw (Root := ℕ) μ, ∀ᶠ n : ℕ in atTop,
        capacity n n ≤ (RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
          (fun _ => 0) id id n ω).card ∧
        ∀ q ∈ RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
            (fun _ => 0) id id n ω,
          RootIndexed.position (fun _ => 0) id ω q.1 q.2 ≤
          (n:ℝ)^(1/3:ℝ) * (-h 0 + h 1 +
            (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
            (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) + δ) := by
  obtain ⟨S,M,c,d,hS,hcap,hedge,hc,hcd,hrate⟩ := exists_bounded_terminal_growth μ hne hsuper
  refine ae_eventually_terminal_endpoint_control_of_backward_slope μ hb hcenter hvar hEscape h hpos
    hlf S hS hcap M c d hedge hc hcd hrate ?_ δ hδ htail
  intro ζ hζ
  obtain ⟨r,hr,hh⟩ := hbound c hc
  exact eventually_terminal_backward_slope_of_cubic_bound h c c r ζ hc.le le_rfl hr hζ hh

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
