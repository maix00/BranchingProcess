/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableClock

/-!
# Ordinary BRW barrier probabilities at the logarithm of the capacity

## Internal proof declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.exists_eventually_capacityClock_survival_bounds`:
  for every s>0 and error ε>0, every sufficiently large fixed h gives the
  actual single-root BRW survival probability between N^(-r-ε) and
  N^(-r+ε), r=(K/s)^(1/α), at the exact integer horizon
  floor(h log N κ_X(log N)) and slope s/κ_X(log N).

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4, pp.12,16–18. This instantiates the original-clock
Remark 3.2 probability theorem at the capacity logarithm. It does not
assert the N-selection coupling or selected-process speed theorem.
-/
section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingProcess
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The raw-clock polynomial survival input for the selected-speed proof,
with the exact global capacity logarithm and floor horizon. -/
lemma exists_eventually_capacityClock_survival_bounds
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ,i) then 1 else 0) ∂μ).toReal) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧
          ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, h₀ < h →
            ∀ᶠ N : ℕ in atTop,
              let κ := stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
              let m := ⌊h*(Real.log (N : ℝ)*κ (Real.log (N : ℝ)))⌋₊
              ENNReal.ofReal ((N : ℝ)^(-(((-d*C*2^α)/s)^(1/α))-ε)) ≤
                offspringFieldLaw μ (hasPathHistoryIn φ m 0
                  {p | ∀ j : Fin (m+1), p j ≤ (s/κ (Real.log (N : ℝ)))*j}) ∧
              offspringFieldLaw μ (hasPathHistoryIn φ m 0
                  {p | ∀ j : Fin (m+1), p j ≤ (s/κ (Real.log (N : ℝ)))*j}) ≤
                ENNReal.ofReal ((N : ℝ)^(-(((-d*C*2^α)/s)^(1/α))+ε)) := by
  let := tiltedPotentialLaw_isProbability φ μ hb
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hBound⟩ :=
    Spine.Barrier.exists_eventually_largeTime_survival_bounds φ μ hb hDOA hStable hcdf htail
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  let κ := stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
  let L := fun N : ℕ => Real.log (N : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hStable.alpha_pos hStable.alpha_le_two hslow).comp hL
  have hT : Tendsto (fun N => L N*κ (L N)) atTop atTop := hL.atTop_mul_atTop₀ hκ
  refine ⟨d,hd,hclock,P,hP,C,hEscape,?_⟩
  intro s hs ε hε
  obtain ⟨h₀,hh₀,hLarge⟩ := hBound s hs ε hε
  refine ⟨h₀,hh₀,?_⟩
  intro h hh
  have hhpos : 0 < h := hh₀.trans hh
  let H := fun N => Asymptotics.floorBlockLength (fun N => h*(L N*κ (L N))) N
  let speed := fun N => s/κ (L N)
  have hSpeed : Tendsto (fun N => speed N*κ (L N)) atTop (𝓝 s) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hκ.eventually_gt_atTop 0] with N hn
    change s=s/κ (L N)*κ (L N)
    exact (div_mul_cancel₀ _ hn.ne').symm
  have hH : Tendsto (fun N => (H N : ℝ)/(L N*κ (L N))) atTop (𝓝 h) := by
    have hf := (Asymptotics.tendsto_floorBlockLength_div_argument
      (hT.const_mul_atTop hhpos)).mul_const h
    simp only [one_mul] at hf
    apply hf.congr'
    filter_upwards [hT.eventually_gt_atTop 0] with N hn
    change ((H N : ℝ)/(h*(L N*κ (L N))))*h=(H N : ℝ)/(L N*κ (L N))
    field_simp
  have h := hLarge h hh L hL speed hSpeed H hH
  filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with N hn hN
  have hNR : (0 : ℝ)<N := by exact_mod_cast hN
  have hexp (a : ℝ) : Real.exp (a*Real.log (N : ℝ))=(N : ℝ)^a := by
    rw [Real.rpow_def_of_pos hNR]
    congr 1
    ring
  simpa only [L,speed,H,κ,Asymptotics.floorBlockLength,hexp] using hn

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas
