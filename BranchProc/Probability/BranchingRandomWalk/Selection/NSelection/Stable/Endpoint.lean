/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableClock
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Capacity
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.BarrierWindow
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Scales

/-!
# Actual selected endpoints at polynomial time

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_polynomial_selected_endpoint_bound`:
  at the original increment clock, a derived K>0 admits independent slope
  slack d∈(0,1/2) and time exponent η>0 such that the actual selected
  endpoint at n=floor(N^η) is below (1-2d)Kn/κ_X(log N) with probability
  at most 2N^(-η), for all large N. K=-b C 2^α is explicitly
  certified by the stable path escape rate C and original-clock ratio b.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 Lemma 4.7, pp.16–17, corrected independent slacks,
reflected to left selection. This retains original-clock K; it does not
assert the separately audited printed clock calibration. No original
increment variance, family bound or cross moment is added.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingProcess
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_polynomial_selected_endpoint_bound
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ,i) then 1 else 0) ∂μ).toReal) atTop (𝓝 0))
    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ K : ℝ, 0 < K ∧ (∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K = -b*C*2^α) ∧ ∀ d : ℝ, 0 < d → d < 1/2 →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
        letI := horder N
        let κ := stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (Real.log (N : ℝ))
        let n := ⌊(N : ℝ)^η⌋₊
        RootIndexed.stepFieldLaw (Root := Fin N) μ
          {ω | ∃ p ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
            (fun _ : Fin N => (0 : ℝ)) φ id n ω,
            pathPotential φ (ω p.1) p.2 ≤ (1-2*d)*K/κ*n} ≤
          ENNReal.ofReal (2*(N : ℝ)^(-η)) := by
  let := tiltedPotentialLaw_isProbability φ μ hb
  obtain ⟨b,hbpos,hclock,P,hP,C,hEscape,hBound⟩ :=
    BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.exists_eventually_capacityClock_survival_bounds φ μ hb hDOA hStable hcdf htail
  let K := -b*C*2^α
  have hK : 0 < K := by
    have ht := mul_pos (mul_pos hbpos (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α)
    simpa [K,neg_mul,mul_neg] using ht
  let κ := fun N : ℕ => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (Real.log (N : ℝ))
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
      hStable.alpha_le_two hslow).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨C₀,hC₀,hκbound⟩ := StableScaleTime.exists_eventually_le_square
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hκ
  refine ⟨K,hK,⟨b,hbpos,hclock,P,hP,C,hEscape,rfl⟩,?_⟩
  intro d hd hdhalf
  let s := (1-d)*K
  have hs : 0 < s := mul_pos (by linarith) hK
  let r := (K/s)^(1/α)
  have hr : 1 < r := by
    apply Real.one_lt_rpow
    · apply (one_lt_div hs).mpr
      dsimp [s]
      nlinarith
    · exact one_div_pos.mpr hStable.alpha_pos
  let η := (r-1)/4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨h₀,hh₀,hTrial⟩ := hBound s hs (2*η) (by positivity)
  let h := h₀+1
  have hh : h₀ < h := by dsimp [h]; linarith
  have hhpos : 0 < h := hh₀.trans hh
  have hmargin := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.eventually_selected_window_margin hκ hC₀ hhpos hs hη hd
    (show d<1 by linarith) hκbound
  have hprob := hTrial h hh
  refine ⟨η,hη,?_⟩
  filter_upwards [hmargin,hprob,hκ.eventually_gt_atTop 0,
    eventually_ge_atTop (1 : ℕ)] with N hm hp hk hN
  let _ : LinearOrder (RootIndexed.TreeNode (Fin N) ℕ) := horder N
  let n := ⌊(N : ℝ)^η⌋₊
  let m := ⌊h*(Real.log (N : ℝ)*κ N)⌋₊
  let R := (1+2*η)*Real.log (N : ℝ)
  let ν := s/κ N
  have hNR : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  change 0<m ∧ m≤n ∧ -ν≤R ∧ (m : ℝ)*(R+ν)<d*ν*n at hm
  have hfinite := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measure_endpoint_excess_le φ μ hb N Finset.univ
    (by simp) (fun _ : Fin N => (0 : ℝ)) hm.1 hm.2.1 hm.2.2.1
  have hρ : offspringFieldLaw μ
      (hasPathHistoryIn φ m 0 {p | ∀ j : Fin (m+1), p j ≤ ν*j}) ≤
      ENNReal.ofReal ((N : ℝ)^(-1-2*η)) := by
    have he : -r+2*η = -1-2*η := by dsimp [η]; ring
    simpa only [κ,m,ν,r,K,he] using hp.2
  have hsub : {ω : RootIndexed.StepField (Fin N) ℕ E | ∃ p ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
      (fun _ : Fin N => (0 : ℝ)) φ id n ω,
      pathPotential φ (ω p.1) p.2 ≤ (1-2*d)*K/κ N*n} ⊆
      {ω | ∃ p ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
        (fun _ : Fin N => (0 : ℝ)) φ id n ω,
        (-ν)*(n-m : ℕ)+R*m < -pathPotential φ (ω p.1) p.2} := by
    rintro ω ⟨p,hp,hbelow⟩
    refine ⟨p,hp,?_⟩
    have hνeq : ν=(1-d)*(K/κ N) := by dsimp [ν,s]; ring
    have hc : (1-2*d)*K/κ N*n ≤ (1-d)*ν*n := by
      rw [hνeq]
      have ha : 0 ≤ d^2*(K/κ N*(n : ℝ)) := by positivity
      apply sub_nonneg.mp
      convert ha using 1; ring
    have ht : (-ν)*(n-m : ℕ)+R*m < -(1-d)*ν*n := by
      rw [Nat.cast_sub hm.2.1]
      nlinarith [hm.2.2.2]
    linarith
  have hraw := (measure_mono hsub).trans hfinite
  have heR : Real.exp (-R)=(N : ℝ)^(-1-2*η) := by
    rw [Real.rpow_def_of_pos hNR]
    congr 1
    dsimp [R]
    ring
  have hpow : (N : ℝ)^η*N*(N : ℝ)^(-1-2*η)=(N : ℝ)^(-η) := by
    calc
      _ = ((N : ℝ)^η*(N : ℝ)^1)*(N : ℝ)^(-1-2*η) := by simp
      _ = (N : ℝ)^(η+1+(-1-2*η)) := by rw [Real.rpow_add hNR,Real.rpow_add hNR]; simp only [pow_one,Real.rpow_one]
      _ = _ := by congr 1; ring
  have hnum : (n : ℝ)*N*(2*(N : ℝ)^(-1-2*η)) ≤ 2*(N : ℝ)^(-η) := by
    calc
      _ ≤ (N : ℝ)^η*N*(2*(N : ℝ)^(-1-2*η)) := by
        gcongr
        exact Nat.floor_le (Real.rpow_nonneg hNR.le _)
      _ = 2*((N : ℝ)^η*N*(N : ℝ)^(-1-2*η)) := by ring
      _ = _ := by rw [hpow]
  calc
    _ ≤ (n : ℝ≥0∞)*N*(ENNReal.ofReal (Real.exp (-R)) + offspringFieldLaw μ
        (hasPathHistoryIn φ m 0 {p | ∀ j : Fin (m+1), p j ≤ ν*j})) := by
      simpa only [neg_neg] using hraw
    _ ≤ (n : ℝ≥0∞)*N*(ENNReal.ofReal ((N : ℝ)^(-1-2*η))+
        ENNReal.ofReal ((N : ℝ)^(-1-2*η))) := by rw [heR]; gcongr
    _ = ENNReal.ofReal ((n : ℝ)*N*(2*(N : ℝ)^(-1-2*η))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_natCast]
      have hadd : ENNReal.ofReal (2*(N : ℝ)^(-1-2*η)) =
          ENNReal.ofReal ((N : ℝ)^(-1-2*η))+ENNReal.ofReal ((N : ℝ)^(-1-2*η)) := by
        rw [show 2*(N : ℝ)^(-1-2*η)=(N : ℝ)^(-1-2*η)+(N : ℝ)^(-1-2*η) by ring]
        exact ENNReal.ofReal_add (by positivity) (by positivity)
      rw [hadd]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnum

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
