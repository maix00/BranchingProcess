/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.RealTime
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Tightness
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Gaussian.Tightness
public import BranchProc.Probability.Process.Levy.PathLaw.Convergence
public import BranchProc.Probability.Process.Stable.Levy

namespace BranchProc

/-!
# Stable Lévy path limits

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_normalizedPathLaw_of_stable_attraction`:
  for `0<α≤2`, scalar attraction, with the original sine centering at index
  one, gives the actual path-law limit without a tightness premise.

- `BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_normalizedPathLaw_of_stable_attraction_of_tight`:
  from the uncentered scalar attraction `Sₙ/Bₙ ⇒ μ` of the time-one law of
  a Lévy process, and J₁ tightness of the actual laws
  `Law((X(nt)/Bₙ)_{0≤t≤1})`, obtains their weak convergence to the path law of
  a specified stable Lévy process with reference law `μ`.

Real-time marginal convergence, the stable scaling law, and the independent-
increment finite-grid assembly are derived through the existing APIs. For the tightness-supplied entry, only path tightness remains an input beyond
the process and scalar attraction data.
The tightness-supplied entry remains available without the original
sine-centering premise; the source entry derives its premise from scalar
attraction. The latter includes the Gaussian endpoint of the functional limit in
Jacod--Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed. (2003),
Chapter VII, Corollary 3.6, p. 415, DOI:10.1007/978-3-662-05265-5.
It is used for Mogul'skii, *Small deviations in the sample function space*,
Theorem 4, §5 (1974), DOI:10.1137/1119081. In particular, no finite-dimensional
limit is presented as a substitute for J₁ tightness.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Scalar stable attraction implies the normalized path-law limit once J₁
tightness of those very path laws has been established separately. -/
theorem tendsto_normalizedPathLaw_of_stable_attraction_of_tight
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (htight : IsTightMeasureSet (Set.range (fun n : ℕ =>
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹)) :
          Measure (CadlagPath unitInterval ℝ))))) :
    Tendsto (fun n : ℕ => (h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹)) atTop
      (nhds (hY.toIsLevyProcess.unitIntervalPathLaw 1)) := by
  let scaled (n : ℕ) : IsLevyProcess
      (fun t ω => (normalization n)⁻¹ * X t ω) P :=
    h.map (AddMonoidHom.mulLeft (normalization n)⁻¹)
      (by change Measurable (fun x : ℝ => (normalization n)⁻¹ * x); fun_prop)
      (by change Continuous (fun x : ℝ => (normalization n)⁻¹ * x); fun_prop)
  have hlaw (n : ℕ) : (scaled n).unitIntervalPathLaw (n : ℝ≥0) =
      (h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹) := by
    apply Subtype.ext
    exact h.unitIntervalPathLaw_smul (n : ℝ≥0) (normalization n)⁻¹
  have htight' : IsTightMeasureSet
      {((scaled n).unitIntervalPathLaw (n : ℝ≥0) :
        Measure (CadlagPath unitInterval ℝ)) | n} := by
    simpa only [hlaw, Set.range] using htight
  have hmarginals : ∀ t : ℝ≥0, TendstoInDistribution
      (fun n ω => (normalization n)⁻¹ * X ((n : ℝ≥0) * t) ω)
      atTop (fun ω => Y t ω) (fun _ : ℕ => P) P' := by
    intro t
    have hmarginal := h.tendstoInDistribution_normalized_eval_mul_nat_of_stable_attraction
      ν μ hν hY.increments.strictlyStable.isAlphaStable hDOA t
    have htarget : HasLaw (fun ω => Y t ω)
        ((μ : Measure ℝ).map (fun z : ℝ => (t : ℝ) ^ α⁻¹ * z)) P' := by
      have hi := hY.increments.increment_hasLaw 0 t bot_le
      have heq : (fun ω => Y t ω) =ᵐ[P'] (fun ω => Y t ω - Y 0 ω) := by
        filter_upwards [hY.increments.ae_start_eq_zero] with ω hω
        change Y 0 ω = 0 at hω
        rw [hω, sub_zero]
      simpa only [NNReal.coe_zero, sub_zero, one_div] using hi.congr heq
    have hresult := BranchProc.MeasureTheory.TendstoInDistribution.congr_limit (h := hmarginal)
      (hY.toIsLevyProcess.aemeasurable_eval t) htarget.map_eq.symm
    simpa only [div_eq_mul_inv, mul_comm] using hresult
  have hpath := tendsto_unitIntervalPathLaw_of_tight_of_time_marginal_convergence
    scaled hY.toIsLevyProcess (fun n : ℕ => (n : ℝ≥0)) htight' hmarginals
  simpa only [hlaw] using hpath

/-- The actual stable functional limit, including index two, follows from scalar
attraction: continuous-time J₁ tightness is proved, not assumed. Mogul'skii's
original sine-centering condition remains explicit at index one. -/
theorem tendsto_normalizedPathLaw_of_stable_attraction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization) :
    Tendsto (fun n : ℕ => (h.unitIntervalPathLaw (n : ℝ≥0)).map
        (Skorokhod.scalePath (normalization n)⁻¹)) atTop
      (nhds (hY.toIsLevyProcess.unitIntervalPathLaw 1)) := by
  have hindex := hY.increments.strictlyStable.isAlphaStable.alpha_le_two
  rcases lt_or_eq_of_le hindex with hlt | heq
  · exact h.tendsto_normalizedPathLaw_of_stable_attraction_of_tight ν μ hν hY hDOA
      (h.isTightMeasureSet_normalizedPathLaws_of_attraction ν μ hν
        hY.increments.strictlyStable.isAlphaStable hDOA hlt hcenter)
  · subst α
    obtain ⟨v, hv, hμ⟩ := hY.increments.strictlyStable.exists_gaussianReal_zero
    have hgaussian : IsInDomainOfAttractionAlong (ν : Measure ℝ) (gaussianReal 0 v)
        normalization (fun _ => 0) := by simpa only [hμ] using hDOA
    exact h.tendsto_normalizedPathLaw_of_stable_attraction_of_tight ν μ hν hY hDOA
      (h.isTightMeasureSet_normalizedPathLaws_of_gaussian_attraction ν hν hv hgaussian)

end ProbabilityTheory.IsLevyProcess

end
