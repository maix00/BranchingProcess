/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.TerminalShortfall
public import BranchProc.Probability.BranchingRandomWalk.Coupling.CubicScaleBarrier
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.SpinalWeightTail
public import BranchProc.Probability.BranchingRandomWalk.Spine.Variance
public import BranchProc.Probability.Process.Brownian.Construction.Existence
public import BranchProc.Probability.Process.Brownian.SmallDeviation.Range.EscapeConstant
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.Growth
/-!
# Terminal endpoint bound under a capacity regularity condition

The raw nonempty supercritical offspring law supplies a bounded growth
selector. A one-sided local little-o modulus of order one third at time one
suffices for the final capacity envelope, eventual filling and the almost-sure
joint endpoint limits in the original field.

The source is Bastien Mallein, “Branching random walk with selection at critical rate,”
arXiv:1502.07390v3, Theorem 4.2.
`ae_tendsto_selected_extrema_of_cubic_little_o_of_weightedMarkMoment` retains
(1.1)–(1.3) and adds the one-sided terminal modulus; unrestricted continuity
is not asserted. Research provenance:
`LiteratureProofTest/Mallein2019CriticalRate/Profile/formalization.yaml`
in BranchingProcessResearch. Human-directed OpenAI Dot assisted the terminal
capacity repair, proof derivation, formalization and mechanical verification
under WANG Yiyang’s direction. No original-author review is asserted.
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

/-- Under the terminal capacity regularity condition, all four endpoint bounds and
terminal filling hold with probability tending to one in the actual field law. -/
theorem tendsto_measure_selected_endpoint_control_failure_zero_of_cubic_little_o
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
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    Tendsto (fun n : ℕ => Q {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let count := fun x : ℝ => (S.filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
      (0 < count (g-δ) ∨ capacity n n ≤ count (g+h 1-δ)) ∨
        (count (g+δ) < 1 ∨ S.card < capacity n n ∨ count (g+h 1+δ) < S.card)}) atTop (𝓝 0) := by
  dsimp only
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let capacity := fun n k : ℕ => ⌊Real.exp (a n * h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
      (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let S := fun (n : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n) (fun _ => 0) id id n ω
  let count := fun (n : ℕ) (x : ℝ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    ((S n ω).filter (fun p =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
  let lowerBad := fun n : ℕ => {ω | 0 < count n (g-δ) ω ∨ capacity n n ≤ count n (g+h 1-δ) ω}
  let upperBad := fun n : ℕ => {ω | count n (g+δ) ω < 1 ∨
    (S n ω).card < capacity n n ∨ count n (g+h 1+δ) ω < (S n ω).card}
  have hroots (n : ℕ) : Finset.range (capacity n 0) = roots n := by
    dsimp [roots,capacity]
    have hq : Set.projIcc 0 1 zero_le_one ((0:ℝ)/n) = (0:unitInterval) := by
      apply Subtype.ext
      simp
    rw [Nat.cast_zero,hq]
  have hlow : Tendsto (fun n => Q (lowerBad n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_selected_endpoint_lower_failure_zero μ hb hcenter hvar hEscape h hpos δ hδ htail
    convert ht using 1
    funext n
    congr 1
    ext ω
    simp only [lowerBad,count,S,a,g,capacity,roots]
    have he := hroots n
    dsimp [capacity,roots,a] at he
    rw [he]
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 (1:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact (div_self hn').symm
  have he := RootIndexed.CausalPopulation.ae_eventually_selected_best_endpoint_upper μ hb hcenter hvar hEscape
    h hpos δ hδ (v:=1) (by norm_num) id (Eventually.of_forall fun _ => le_rfl) (by simpa using hratio) htail
  have hw := RootIndexed.CausalPopulation.ae_eventually_terminal_endpoint_control_of_cubic_little_o
    μ hb hcenter hvar hEscape h hpos hlf hne hsuper hbound δ hδ htail
  have hSm (n : ℕ) : Measurable (S n) :=
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted (capacity n) (roots n) (fun _ => 0)
        id measurable_id id measurable_id n).mono (RootIndexed.stepFiltration.le n) le_rfl
  have hcount (n : ℕ) (x : ℝ) : Measurable (count n x) := by
    apply (measurable_of_countable Finset.card).comp
    apply BranchProc.MeasureTheory.Measurable.finset_filter (hSm n)
    intro p
    apply measurableSet_setOfPred.mp
    exact measurableSet_le ((RootIndexed.position_measurable (fun _ : ℕ => 0) id measurable_id p.1 p.2).mono
      (RootIndexed.stepFiltration.le p.2.length) le_rfl) measurable_const
  have hcard (n : ℕ) : Measurable (fun ω => (S n ω).card) :=
    (measurable_of_countable Finset.card).comp (hSm n)
  have hmeas (n : ℕ) : MeasurableSet (upperBad n) :=
    (measurableSet_lt (hcount n _) measurable_const).union
      ((measurableSet_lt (hcard n) measurable_const).union (measurableSet_lt (hcount n _) (hcard n)))
  have hupper : Tendsto (fun n => Q (upperBad n)) atTop (𝓝 0) := by
    apply BranchProc.MeasureTheory.tendsto_measure_zero_of_ae_eventually_notMem Q upperBad hmeas
    filter_upwards [he,hw] with ω hbest hworst
    filter_upwards [hbest,hworst] with n hn hn'
    have hnonempty : ((S n ω).filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*(g+δ))).Nonempty := by
      obtain ⟨p,hp,hpos⟩ := hn
      refine ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩⟩
      convert hpos using 1
      dsimp only [a,g]
      ring_nf
      rfl
    have hall : ((S n ω).filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*(g+h 1+δ))) = S n ω := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      have hpos := hn'.2 p hp
      convert hpos using 1
      · rfl
      · dsimp only [a,g]
        ring_nf
    simp only [upperBad, Set.mem_ofPred_eq, not_or, not_lt]
    refine ⟨Finset.card_pos.mpr hnonempty,hn'.1,?_⟩
    change (S n ω).card ≤ (((S n ω).filter _).card)
    rw [hall]
  have hsum := hlow.add hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hsum)
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro n
  exact measure_union_le (lowerBad n) (upperBad n)

theorem tendsto_horizon_corridor_coefficients (h : C(unitInterval,ℝ)) (hpos : ∀ t, 0 < h t)
    (K : ℝ) (H : ℕ → ℕ) (v : unitInterval)
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ))) :
    let q := fun n : ℕ => Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n)
    let g := fun t : unitInterval => -h 0 + K * (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    Tendsto (fun n => g (q n)) atTop (𝓝 (g v)) ∧
    Tendsto (fun n => g (q n)+h (q n)) atTop (𝓝 (g v+h v)) := by
  dsimp only
  let density : ℝ → ℝ := fun s => h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))
  have hd : Continuous density := (h.continuous.comp continuous_projIcc).rpow_const (fun s => Or.inl (hpos _).ne')
  let F : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, density s
  have hF : Continuous F := intervalIntegral.continuous_primitive (fun a b => hd.intervalIntegrable a b) 0
  let G : unitInterval → ℝ := fun t => -h 0 + K * F t
  have hG : Continuous G := continuous_const.add (continuous_const.mul (hF.comp continuous_subtype_val))
  have hq := (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).continuousAt.tendsto.comp ht
  have hv : Set.projIcc 0 1 zero_le_one (v:ℝ) = v := by ext; simp
  rw [hv] at hq
  have hg := hG.continuousAt.tendsto.comp hq
  have hh := h.continuous.continuousAt.tendsto.comp hq
  exact ⟨hg,hg.add hh⟩


set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem tsum_measure_selected_proportional_endpoint_control_failure_ne_top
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
    (H : ℕ → ℕ) (v : unitInterval) (hv : 0 < (v:ℝ))
    (hH : ∀ n, H n ≤ n)
    (horizonLimit : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ)))
    (hbound : ∀ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i < H n,
      (n:ℝ)^(1/3:ℝ)*(h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-
        h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c)
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    (∑' n : ℕ, Q {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id (H n) ω
      let count := fun x : ℝ => (S.filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
      (0 < count (g-δ) ∨ capacity n (H n) ≤ count (g+h v-δ)) ∨
        (count (g+δ) < 1 ∨ S.card < capacity n (H n) ∨ count (g+h v+δ) < S.card)}) ≠ ∞ := by
  dsimp only
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let capacity := fun n k : ℕ => ⌊Real.exp (a n * h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
      (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let S := fun (n : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n) (fun _ => 0) id id (H n) ω
  let count := fun (n : ℕ) (x : ℝ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    ((S n ω).filter (fun p =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
  let lowerBad := fun n : ℕ => {ω | 0 < count n (g-δ) ω ∨ capacity n (H n) ≤ count n (g+h v-δ) ω}
  let upperBad := fun n : ℕ => {ω | count n (g+δ) ω < 1 ∨
    (S n ω).card < capacity n (H n) ∨ count n (g+h v+δ) ω < (S n ω).card}
  have hroots (n : ℕ) : Finset.range (capacity n 0) = roots n := by
    dsimp [roots,capacity]
    have hq : Set.projIcc 0 1 zero_le_one ((0:ℝ)/n) = (0:unitInterval) := by
      apply Subtype.ext
      simp
    rw [Nat.cast_zero,hq]
  let t := fun n : ℕ => Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n)
  let gm := fun n : ℕ => -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..((t n):ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let movingBad := fun n : ℕ => {ω | 0 < count n (gm n-δ/2) ω ∨
        capacity n (H n) ≤ count n (gm n+h (t n)-δ/2) ω}
  have movingFinite : (∑' n : ℕ, Q (movingBad n)) ≠ ∞ := by
    have ht := Coupling.tsum_measure_selected_horizon_lower_failure_ne_top μ hb hcenter hvar hEscape h hpos (δ/2) (by positivity) H hH htail
    convert ht using 1
    congr 1
    funext n
    congr 1
    ext ω
    simp only [movingBad,count,S,a,gm,t,capacity,roots]
    have he := hroots n
    dsimp [capacity,roots,a] at he
    rw [he]
  have hcoeff := tendsto_horizon_corridor_coefficients h hpos
    (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) H v horizonLimit
  have hgm : Tendsto gm atTop (𝓝 g) := hcoeff.1
  have hgwm : Tendsto (fun n => gm n+h (t n)) atTop (𝓝 (g+h v)) := hcoeff.2
  have countMono (n : ℕ) (ω) (x y : ℝ) (hxy : x ≤ y) : count n x ω ≤ count n y ω := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,hp'.trans (mul_le_mul_of_nonneg_left hxy (by dsimp [a]; positivity))⟩
  have hsum : (∑' n : ℕ, Q (lowerBad n)) ≠ ∞ := by
    apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union Q movingBad (fun _ => ∅) lowerBad movingFinite (by simp)
    filter_upwards [(tendsto_order.1 hgm).1 (g-δ/2) (by linarith),
      (tendsto_order.1 hgwm).1 (g+h v-δ/2) (by linarith)] with n hn hn'
    intro ω hω
    apply Set.mem_union_left
    rcases hω with hb | hb
    · exact Or.inl (hb.trans_le (countMono n ω _ _ (by linarith)))
    · exact Or.inr (hb.trans (countMono n ω _ _ (by linarith)))
  let bestBad := fun n : ℕ => {ω | count n (g+δ) ω < 1}
  let worstBad := fun n : ℕ => {ω | (S n ω).card < capacity n (H n) ∨
    ∃ p ∈ S n ω, a n*(g+h v+δ) < RootIndexed.position (fun _ => 0) id ω p.1 p.2}
  obtain ⟨ε,hε,hε0,hεη,hbest⟩ := exists_summable_selected_best_endpoint_shortfall μ hb hcenter hvar hEscape
    h hpos δ hδ (v:=v) hv H (Eventually.of_forall hH) horizonLimit htail
  dsimp only at hbest
  have hbest' : Summable (fun n => Q.real (bestBad n)) := by
    convert hbest using 1
    ext n
    congr 1
    ext ω
    simp only [bestBad,count,S,g,a,roots,capacity]
    ring_nf
  have hbestFinite : (∑' n, Q (bestBad n)) ≠ ∞ := by
    convert hbest'.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := bestBad n)).symm
  obtain ⟨Sel,M,c,d,hSel,hcap,hedge,hc,hcd,hrate⟩ := exists_bounded_terminal_growth μ hne hsuper
  have hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < H n →
      (n:ℝ)^(1/3:ℝ)*(h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c := by
    intro ζ hζ
    filter_upwards [hbound c hc] with n hn i hi hlt
    exact hn i hlt
  have hw := tsum_measure_proportional_terminal_endpoint_failure_ne_top_of_backward_slope μ hb hcenter hvar hEscape h hpos
    hlf Sel hSel hcap M c d hedge hc hcd hrate H v hv hH horizonLimit hslope δ hδ htail
  have hworst : (∑' n, Q (worstBad n)) ≠ ∞ := by
    convert hw using 1
    congr 1
    ext n
    congr 1
    ext ω
    simp only [worstBad,S,g,a,roots,capacity]
    ring_nf
  have upperFinite : (∑' n, Q (upperBad n)) ≠ ∞ := by
    apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union Q bestBad worstBad upperBad hbestFinite hworst
    apply Eventually.of_forall
    intro n ω hω
    rcases hω with hbest | hfill | hworst
    · exact Set.mem_union_left _ hbest
    · exact Set.mem_union_right _ (Or.inl hfill)
    · apply Set.mem_union_right
      apply Or.inr
      by_contra! hnone
      have hall : (S n ω).filter (fun p => (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*(g+h v+δ)) = S n ω :=
        Finset.filter_eq_self.mpr fun p hp => hnone p hp
      change _ < _ at hworst
      dsimp only [count] at hworst
      rw [hall] at hworst
      exact (lt_irrefl _) hworst
  exact Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union Q lowerBad upperBad _ hsum upperFinite
    (Eventually.of_forall fun _ _ hω => hω)




private theorem tsum_measure_selected_endpoint_control_failure_ne_top_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (Sel : Step.FiniteSelection ℕ ℝ) (hSel : Measurable Sel.select)
    {K : ℕ} (hcap : Sel.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ Sel ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((Sel ξ).card : ℝ) ∂μ)
    (hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (δ : ℝ) (hδ : 0 < δ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    (∑' n : ℕ, Q {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let count := fun x : ℝ => (S.filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
      (0 < count (g-δ) ∨ capacity n n ≤ count (g+h 1-δ)) ∨
        (count (g+δ) < 1 ∨ S.card < capacity n n ∨ count (g+h 1+δ) < S.card)}) ≠ ∞ := by
  dsimp only
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let capacity := fun n k : ℕ => ⌊Real.exp (a n * h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
      (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let S := fun (n : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n) (fun _ => 0) id id n ω
  let count := fun (n : ℕ) (x : ℝ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    ((S n ω).filter (fun p =>
      (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
  let lowerBad := fun n : ℕ => {ω | 0 < count n (g-δ) ω ∨ capacity n n ≤ count n (g+h 1-δ) ω}
  let upperBad := fun n : ℕ => {ω | count n (g+δ) ω < 1 ∨
    (S n ω).card < capacity n n ∨ count n (g+h 1+δ) ω < (S n ω).card}
  have hroots (n : ℕ) : Finset.range (capacity n 0) = roots n := by
    dsimp [roots,capacity]
    have hq : Set.projIcc 0 1 zero_le_one ((0:ℝ)/n) = (0:unitInterval) := by
      apply Subtype.ext
      simp
    rw [Nat.cast_zero,hq]
  have hsum : (∑' n : ℕ, Q (lowerBad n)) ≠ ∞ := by
    have ht := tsum_measure_selected_endpoint_lower_failure_ne_top μ hb hcenter hvar hEscape h hpos δ hδ htail
    convert ht using 1
    congr 1
    funext n
    congr 1
    ext ω
    simp only [lowerBad,count,S,a,g,capacity,roots]
    have he := hroots n
    dsimp [capacity,roots,a] at he
    rw [he]
  let bestBad := fun n : ℕ => {ω | count n (g+δ) ω < 1}
  let worstBad := fun n : ℕ => {ω | (S n ω).card < capacity n n ∨
    ∃ p ∈ S n ω, a n*(g+h 1+δ) < RootIndexed.position (fun _ => 0) id ω p.1 p.2}
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 (1:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact (div_self hn').symm
  obtain ⟨ε,hε,hε0,hεη,hbest⟩ := exists_summable_selected_best_endpoint_shortfall μ hb hcenter hvar hEscape
    h hpos δ hδ (v:=1) (by norm_num) id (Eventually.of_forall fun _ => le_rfl) (by simpa using hratio) htail
  dsimp only at hbest
  have hbest' : Summable (fun n => Q.real (bestBad n)) := by
    convert hbest using 1
    ext n
    congr 1
    ext ω
    simp only [bestBad,count,S,g,a,roots,capacity,id_eq]
    ring_nf
    rfl
  have hbestFinite : (∑' n, Q (bestBad n)) ≠ ∞ := by
    convert hbest'.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := Q) (s := bestBad n)).symm
  have hw := tsum_measure_terminal_endpoint_failure_ne_top_of_backward_slope μ hb hcenter hvar hEscape h hpos
    hlf Sel hSel hcap M c d hedge hc hcd hrate hslope δ hδ htail
  have hworst : (∑' n, Q (worstBad n)) ≠ ∞ := by
    convert hw using 1
    congr 1
    ext n
    congr 1
    ext ω
    simp only [worstBad,S,g,a,roots,capacity]
    ring_nf
  have upperFinite : (∑' n, Q (upperBad n)) ≠ ∞ := by
    apply Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union Q bestBad worstBad upperBad hbestFinite hworst
    apply Eventually.of_forall
    intro n ω hω
    rcases hω with hbest | hfill | hworst
    · exact Set.mem_union_left _ hbest
    · exact Set.mem_union_right _ (Or.inl hfill)
    · apply Set.mem_union_right
      apply Or.inr
      by_contra! hnone
      have hall : (S n ω).filter (fun p => (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*(g+h 1+δ)) = S n ω :=
        Finset.filter_eq_self.mpr fun p hp => hnone p hp
      change _ < _ at hworst
      dsimp only [count] at hworst
      rw [hall] at hworst
      exact (lt_irrefl _) hworst
  exact Spine.Barrier.tsum_measure_ne_top_of_eventually_subset_union Q lowerBad upperBad _ hsum upperFinite
    (Eventually.of_forall fun _ _ hω => hω)


theorem tsum_measure_selected_endpoint_control_failure_ne_top_of_cubic_little_o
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
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    (∑' n : ℕ, Q {ω |
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let count := fun x : ℝ => (S.filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
      (0 < count (g-δ) ∨ capacity n n ≤ count (g+h 1-δ)) ∨
        (count (g+δ) < 1 ∨ S.card < capacity n n ∨ count (g+h 1+δ) < S.card)}) ≠ ∞ := by
  obtain ⟨Sel,M,c,d,hSel,hcap,hedge,hc,hcd,hrate⟩ := exists_bounded_terminal_growth μ hne hsuper
  have hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c := by
    intro ζ hζ
    obtain ⟨r,hr,hh⟩ := hbound c hc
    exact eventually_terminal_backward_slope_of_cubic_bound h c c r ζ hc.le le_rfl hr hζ hh
  exact tsum_measure_selected_endpoint_control_failure_ne_top_of_backward_slope μ hb hcenter hvar hEscape h hpos hlf
    Sel hSel hcap M c d hedge hc hcd hrate hslope δ hδ htail


theorem ae_eventually_selected_endpoint_control_of_cubic_little_o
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
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q, ∀ᶠ n : ℕ in atTop,
      let S := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let count := fun x : ℝ => (S.filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
      ¬ ((0 < count (g-δ) ∨ capacity n n ≤ count (g+h 1-δ)) ∨
        (count (g+δ) < 1 ∨ S.card < capacity n n ∨ count (g+h 1+δ) < S.card)) := by
  have hfinite := tsum_measure_selected_endpoint_control_failure_ne_top_of_cubic_little_o
    μ hb hcenter hvar hEscape h hpos hlf hne hsuper hbound δ hδ htail
  dsimp only at hfinite ⊢
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  exact hn

/-- A count sandwich controls both extrema of a nonempty finite population. -/
theorem extrema_bounds_of_sublevel_counts {α : Type*} [DecidableEq α] (S : Finset α)
    (v : α → ℝ) (a g w δ : ℝ) (ha : 0 < a)
    (hlo : (S.filter fun p => v p ≤ a*(g-δ)).card = 0)
    (hhi : 0 < (S.filter fun p => v p ≤ a*(g+δ)).card)
    (hlo' : (S.filter fun p => v p ≤ a*(g+w-δ)).card < S.card)
    (hhi' : S.card ≤ (S.filter fun p => v p ≤ a*(g+w+δ)).card) :
    ∃ hs : S.Nonempty,
      g-δ ≤ S.inf' hs v/a ∧ S.inf' hs v/a ≤ g+δ ∧
      g+w-δ ≤ S.sup' hs v/a ∧ S.sup' hs v/a ≤ g+w+δ := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hhi
  obtain ⟨hpS,hpv⟩ := Finset.mem_filter.mp hp
  refine ⟨⟨p,hpS⟩,?_,?_,?_,?_⟩
  · apply (le_div_iff₀ ha).2
    rw [mul_comm]
    apply Finset.le_inf'
    intro q hq
    by_contra! hbad
    have hqf : q ∈ S.filter (fun p => v p ≤ a*(g-δ)) := Finset.mem_filter.mpr ⟨hq,hbad.le⟩
    have hh := Finset.card_pos.mpr ⟨q,hqf⟩
    omega
  · apply (div_le_iff₀ ha).2
    rw [mul_comm]
    exact (Finset.inf'_le _ hpS).trans hpv
  · apply (le_div_iff₀ ha).2
    rw [mul_comm]
    have h': ¬ ∀ q ∈ S, v q ≤ a*(g+w-δ) := by
      intro h
      have heq : S.filter (fun p => v p ≤ a*(g+w-δ)) = S := Finset.filter_eq_self.mpr h
      rw [heq] at hlo'
      exact (lt_irrefl _) hlo'
    push Not at h'
    obtain ⟨q,hq,hv⟩ := h'
    exact hv.le.trans (Finset.le_sup' _ hq)
  · apply (div_le_iff₀ ha).2
    rw [mul_comm]
    apply Finset.sup'_le
    exact Finset.card_filter_eq_iff.mp (le_antisymm (Finset.card_filter_le _ _) hhi')

private theorem ae_tendsto_selected_extrema_of_backward_slope
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (Sel : Step.FiniteSelection ℕ ℝ) (hSel : Measurable Sel.select)
    {K : ℕ} (hcap : Sel.IsBoundedBy K)
    (M c d : ℝ) (hedge : ∀ ξ i, i ∈ Sel ξ → value' ξ i ≤ M)
    (hc : 0 < c) (hcd : c < d) (hrate : Real.exp d < ∫ ξ, ((Sel ξ).card : ℝ) ∂μ)
    (hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  dsimp only
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let capacity := fun n k : ℕ => ⌊Real.exp (a n * h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
  let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
      (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
  let S := fun (n : ℕ) (ω : RootIndexed.StepField ℕ ℕ ℝ) =>
    RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n) (fun _ => 0) id id n ω
  let v := fun (ω : RootIndexed.StepField ℕ ℕ ℝ) (p : RootIndexed.TreeNode ℕ ℕ) =>
    (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
  let tol := fun k : ℕ => (1:ℝ)/(k+1)
  have hd (k : ℕ) : 0 < tol k := by dsimp [tol]; positivity
  have hgood (k : ℕ) : ∀ᵐ ω ∂Q, ∀ᶠ n : ℕ in atTop,
      let pop := RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let count := fun x : ℝ => (pop.filter (fun p =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2 ≤ a n*x)).card
      ¬ ((0 < count (g-tol k) ∨ capacity n n ≤ count (g+h 1-tol k)) ∨
        (count (g+tol k) < 1 ∨ pop.card < capacity n n ∨ count (g+h 1+tol k) < pop.card)) := by
    have hfinite := tsum_measure_selected_endpoint_control_failure_ne_top_of_backward_slope μ hb hcenter hvar
      hEscape h hpos hlf Sel hSel hcap M c d hedge hc hcd hrate hslope (tol k) (hd k) htail
    exact ae_eventually_notMem hfinite
  have hroots (n : ℕ) : (roots n).card ≤ capacity n 0 := by
    dsimp [roots,capacity]
    have hq : Set.projIcc 0 1 zero_le_one ((0:ℝ)/n) = (0:unitInterval) := by
      apply Subtype.ext
      simp
    rw [Nat.cast_zero,hq,Finset.card_range]
  filter_upwards [ae_all_iff.mpr hgood] with ω hω
  have hbounds (k : ℕ) : ∀ᶠ n : ℕ in atTop,
      (S n ω).card = capacity n n ∧ ∃ H : (S n ω).Nonempty,
        g-tol k ≤ (S n ω).inf' H (v ω)/a n ∧ (S n ω).inf' H (v ω)/a n ≤ g+tol k ∧
        g+h 1-tol k ≤ (S n ω).sup' H (v ω)/a n ∧ (S n ω).sup' H (v ω)/a n ≤ g+h 1+tol k := by
    filter_upwards [hω k,eventually_gt_atTop (0:ℕ)] with n hn hn0
    dsimp only at hn
    have hlo := not_or.mp (not_or.mp hn).1
    have hhi := not_or.mp (not_or.mp hn).2
    have hhi' := not_or.mp hhi.2
    have hcard : (S n ω).card = capacity n n := by
      apply le_antisymm
      · exact RootIndexed.selectedPopulationTotalizedWithCapacity_card_le (capacity n) (roots n)
          (fun _ => 0) id id (hroots n) n ω
      · exact Nat.le_of_not_gt hhi'.1
    refine ⟨hcard,?_⟩
    refine extrema_bounds_of_sublevel_counts (S n ω) (v ω) (a n) g (h 1) (tol k)
      (Real.rpow_pos_of_pos (by exact_mod_cast hn0) _) ?_ ?_ ?_ ?_
    · exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hlo.1)
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_not_gt hhi.1)
    · rw [hcard]
      exact Nat.lt_of_not_ge hlo.2
    · exact Nat.le_of_not_gt hhi'.2
  refine ⟨(hbounds 0).mono (fun n hn => hn.1),?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hbounds k] with n hn
    obtain ⟨_,H,hlo,hhi,_,_⟩ := hn
    change dist ((if H : (S n ω).Nonempty then (S n ω).inf' H (v ω) else 0)/a n) g < ε
    rw [dite_eq_left H,Real.dist_eq,abs_lt]
    exact ⟨by dsimp [tol] at hlo; linarith,by dsimp [tol] at hhi; linarith⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hbounds k] with n hn
    obtain ⟨_,H,_,_,hlo,hhi⟩ := hn
    change dist ((if H : (S n ω).Nonempty then (S n ω).sup' H (v ω) else 0)/a n) (g+h 1) < ε
    rw [dite_eq_left H,Real.dist_eq,abs_lt]
    exact ⟨by dsimp [tol] at hlo; linarith,by dsimp [tol] at hhi; linarith⟩

theorem ae_tendsto_selected_extrema_of_cubic_little_o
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
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  obtain ⟨Sel,M,c,d,hSel,hcap,hedge,hc,hcd,hrate⟩ := exists_bounded_terminal_growth μ hne hsuper
  have hslope : ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ i → i < n →
      (n:ℝ)^(1/3:ℝ)*(h 1-h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (n-i:ℕ)*c := by
    intro ζ hζ
    obtain ⟨r,hr,hh⟩ := hbound c hc
    exact eventually_terminal_backward_slope_of_cubic_bound h c c r ζ hc.le le_rfl hr hζ hh
  exact ae_tendsto_selected_extrema_of_backward_slope μ hb hcenter hvar hEscape h hpos hlf
    Sel hSel hcap M c d hedge hc hcd hrate hslope htail

/-- The terminal Hölder constant may be positive: it suffices that its
exponential is strictly below the expected offspring count. -/
theorem ae_tendsto_selected_extrema_of_cubic_bound
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hmean : ENNReal.ofReal (Real.exp L) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ t : unitInterval, 1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  obtain ⟨K,Sel,hSel,hcap,hedge,hM⟩ :=
    Selection.Stepwise.exists_bounded_selector_mean_gt realPotential μ (Real.exp L)
      (Real.exp_pos L).le hmean
  let m := ∫ ξ, ((Sel ξ).card : ℝ) ∂μ
  have hm : 0 < m := (Real.exp_pos L).trans hM
  have hlog : L < Real.log m := (Real.lt_log_iff_exp_lt hm).mpr hM
  let c := (L + Real.log m)/2
  let d := (c + Real.log m)/2
  have hLc : L < c := by dsimp [c]; linarith
  have hc : 0 < c := hL.trans_lt hLc
  have hclog : c < Real.log m := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [d]; linarith
  have hrate : Real.exp d < m := (Real.lt_log_iff_exp_lt hm).mp (by dsimp [d]; linarith)
  have hslope (ζ : ℝ) (hζ : 0 < ζ) :=
    eventually_terminal_backward_slope_of_cubic_bound h L c r ζ hL hLc.le hr hζ hbound
  have hedge' (ξ : Step ℕ ℝ) (i : ℕ) (hi : i ∈ Sel ξ) : value' ξ i ≤ (K : ℝ) := by
    simpa [Step.potentialValue', Step.potentialAt?, realPotential, value'_eq_getD] using hedge ξ i hi
  exact ae_tendsto_selected_extrema_of_backward_slope μ hb hcenter hvar hEscape h hpos hlf
    Sel hSel hcap (K : ℝ) c d hedge' hc hcd hrate hslope htail

theorem ae_tendsto_selected_extrema_of_cubic_little_o_gaussian
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  obtain ⟨Q,B,hB,_,_⟩ := BranchProc.ProbabilityTheory.exists_brownianReal
  let : IsProbabilityMeasure (Q : Measure (ℕ → CadlagPath unitInterval ℝ)) := Q.property
  obtain ⟨c,hEscape,hc,_⟩ :=
    BranchProc.ProbabilityTheory.Process.Brownian.SmallDeviation.Range.exists_brownian_pathLaw_escapeRate_eq_neg_pi_sq_div_eight hB
  rw [hc] at hEscape
  exact ae_tendsto_selected_extrema_of_cubic_little_o μ hb hcenter hvar hEscape h hpos
    hb.ae_isLeftLocallyFinite hne hsuper hbound htail

theorem ae_tendsto_selected_extrema_of_cubic_little_o_of_mark_secondMoment
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (hmark : Integrable (fun z : ℝ × ℝ => z.2^2)
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential))) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  let : IsProbabilityMeasure (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)) :=
    tiltedMarkedPotentialLaw_isProbability realPotential μ hb (relativeSpinalWeight_measurable realPotential)
  exact ae_tendsto_selected_extrema_of_cubic_little_o_gaussian μ hb hcenter hvar h hpos hne hsuper hbound
    (fun δ hδ => Spine.tendsto_cubic_mark_tail_of_secondMoment _ hmark δ hδ)

theorem ae_tendsto_selected_extrema_of_cubic_little_o_of_spinalWeightTail
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (htail : HasSpinalWeightTail realPotential μ) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  let L : BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ℕ ℝ := ⟨μ,inferInstance⟩
  have hsuper' : L.IsSupercritical := by
    change 1 < L.expectedChildCount
    rw [BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.expectedChildCount,
      BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.childCountLaw_toMeasure,
      lintegral_map (by fun_prop) Step.childCount_measurable]
    exact hsuper
  have hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ :=
    spine_secondMoment_pos_of_normalized_supercritical L hb hsuper'  ⟨hcenter,rfl⟩ hsq
  exact ae_tendsto_selected_extrema_of_cubic_little_o_gaussian μ hb hcenter hvar h hpos hne hsuper hbound
    (fun δ hδ => htail.tendsto_cubic_marked_tail realPotential μ hb δ hδ)

/-- Mallein, arXiv:1502.07390v3, Theorem 4.2 with terminal capacity repair.
The reproductive assumption is exactly the weighted relative-log square in (1.3),
in the reflected sign convention; (1.1) and finite centered spine second moment
from (1.2) imply nondegeneracy, so no separate Gaussian witness is required. -/
theorem ae_tendsto_selected_extrema_of_cubic_little_o_of_weightedMarkMoment
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (hmark : (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
       ENNReal.ofReal ((relativeSpinalWeight realPotential (ξ,i))^2) ∂μ) < ∞) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  let L : BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ℕ ℝ := ⟨μ,inferInstance⟩
  have hsuper' : L.IsSupercritical := by
    change 1 < L.expectedChildCount
    rw [BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.expectedChildCount,
      BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.childCountLaw_toMeasure,
      lintegral_map (by fun_prop) Step.childCount_measurable]
    exact hsuper
  have hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ :=
    spine_secondMoment_pos_of_normalized_supercritical L hb hsuper'  ⟨hcenter,rfl⟩ hsq
  exact ae_tendsto_selected_extrema_of_cubic_little_o_of_mark_secondMoment μ hb hcenter hvar h hpos
    hne hsuper hbound ((integrable_relative_mark_sq_iff_weighted_family_integral realPotential μ).2 hmark)


/-- Under the source weighted log moment, a local one-sided terminal Hölder
bound suffices when its exponential is below the offspring mean. -/
theorem ae_tendsto_selected_extrema_of_cubic_bound_of_weightedMarkMoment
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (h : C(unitInterval, ℝ)) (hpos : ∀ t, 0 < h t)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hmean : ENNReal.ofReal (Real.exp L) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hbound : ∀ t : unitInterval, 1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ))
    (hmark : (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
       ENNReal.ofReal ((relativeSpinalWeight realPotential (ξ,i))^2) ∂μ) < ∞) :
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let capacity := fun n k : ℕ => ⌊Real.exp (a n *
        h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := -h 0 + (Real.pi^2/2*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)) *
        (∫ s in (0:ℝ)..(1:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    let Q := RootIndexed.stepFieldLaw (Root := ℕ) μ
    ∀ᵐ ω ∂Q,
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (capacity n) (roots n)
        (fun _ => 0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ =>
        (RootIndexed.BranchingWalk.ofStepField (fun _ => 0) ω).position id p.1 p.2
      (∀ᶠ n : ℕ in atTop, (S n).card = capacity n n) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).inf' H v else 0) / a n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if H : (S n).Nonempty then (S n).sup' H v else 0) / a n) atTop (𝓝 (g+h 1)) := by
  let L : BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ℕ ℝ := ⟨μ,inferInstance⟩
  have hsuper' : L.IsSupercritical := by
    change 1 < L.expectedChildCount
    rw [BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.expectedChildCount,
      BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.childCountLaw_toMeasure,
      lintegral_map (by fun_prop) Step.childCount_measurable]
    change (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ
    simpa using (ENNReal.ofReal_le_ofReal (Real.one_le_exp hL)).trans_lt hmean
  have hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ :=
    spine_secondMoment_pos_of_normalized_supercritical L hb hsuper'  ⟨hcenter,rfl⟩ hsq
  let : IsProbabilityMeasure
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)) :=
    tiltedMarkedPotentialLaw_isProbability realPotential μ hb (relativeSpinalWeight_measurable realPotential)
  have hmoment := (integrable_relative_mark_sq_iff_weighted_family_integral realPotential μ).2 hmark
  obtain ⟨Q,B,hB,_,_⟩ := BranchProc.ProbabilityTheory.exists_brownianReal
  let : IsProbabilityMeasure (Q : Measure (ℕ → CadlagPath unitInterval ℝ)) := Q.property
  obtain ⟨c,hEscape,hc,_⟩ :=
    BranchProc.ProbabilityTheory.Process.Brownian.SmallDeviation.Range.exists_brownian_pathLaw_escapeRate_eq_neg_pi_sq_div_eight hB
  rw [hc] at hEscape
  exact ae_tendsto_selected_extrema_of_cubic_bound μ hb hcenter hvar hEscape h hpos
    hb.ae_isLeftLocallyFinite hL hr hmean hbound
    (fun δ hδ => Spine.tendsto_cubic_mark_tail_of_secondMoment _ hmoment δ hδ)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation
