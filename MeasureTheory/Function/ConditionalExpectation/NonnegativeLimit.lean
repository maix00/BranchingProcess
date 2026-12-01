/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# Monotone convergence and Fatou for nonnegative conditional expectations

## Public declarations

In `MeasureTheory`:

* `condLExp_iSup_of_monotone` commutes conditional nonnegative expectation
  with an almost-surely increasing countable supremum.
* `condLExp_liminf_le` proves conditional Fatou's inequality without moments or UI.
* `condExp_le_of_nonneg_tendsto` gives its real-integrable form when both the
  functions and their conditional expectations have a.s. limits.

Only the native sub-sigma-algebra and sigma-finiteness of its trimmed measure
are required. These reuse native conditional-expectation uniqueness, monotone
Lebesgue convergence and order preservation. They supply the conditional Fatou
step used by Biggins–Kyprianou, *Measure change in multitype branching* (2004),
Theorem 6.1, proof in §14.2, p. 579, DOI 10.1239/aap/1086957585.
-/

@[expose] public section
namespace MeasureTheory
open Filter
open scoped ENNReal Topology
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
set_option backward.isDefEq.respectTransparency false

/-- Conditional monotone convergence, with monotonicity only almost surely.
No integrability or probability normalization is required. -/
theorem condLExp_iSup_of_monotone (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n => f n ω)) :
    μ⁻[(fun ω => ⨆ n, f n ω) | m] =ᵐ[μ] fun ω => ⨆ n, μ⁻[f n | m] ω := by
  have hpair (n k : ℕ) : ∀ᵐ ω ∂μ, n ≤ k → μ⁻[f n | m] ω ≤ μ⁻[f k | m] ω := by
    by_cases hnk : n ≤ k
    · exact (condLExp_mono (hmono.mono fun ω h => h hnk)).mono fun ω h _ => h
    · exact ae_of_all _ (fun _ h => (hnk h).elim)
  have hcm : ∀ᵐ ω ∂μ, Monotone (fun n => μ⁻[f n | m] ω) := by
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hpair n))] with ω hω
    exact fun n k hnk => hω n k hnk
  apply EventuallyEq.symm
  apply ae_eq_condLExp hm μ _ (Measurable.iSup (fun n => measurable_condLExp m μ (f n)))
  intro E hE
  rw [lintegral_iSup' (fun n => (measurable_condLExp' m μ (f n)).aemeasurable.restrict)
      (ae_restrict_of_ae hcm),
    lintegral_iSup' (fun n => (hf n).restrict) (ae_restrict_of_ae hmono)]
  exact congrArg iSup (funext fun n => setLIntegral_condLExp hm μ (f n) hE)

/-- Conditional Fatou for nonnegative functions, without uniform integrability
or a finite expectation hypothesis. -/
theorem condLExp_liminf_le (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    μ⁻[(fun ω => liminf (fun n => f n ω) atTop) | m] ≤ᵐ[μ]
      fun ω => liminf (fun n => μ⁻[f n | m] ω) atTop := by
  let g n ω := ⨅ i ≥ n, f i ω
  have hg n : AEMeasurable (g n) μ :=
    AEMeasurable.biInf {i | n ≤ i} (Set.to_countable _) (fun i _ => hf i)
  have hmono (ω : Ω) : Monotone (fun n => g n ω) := by
    intro n k hnk
    exact le_iInf₂ (fun i hki => iInf₂_le_of_le i (hnk.trans hki) le_rfl)
  have hi := condLExp_iSup_of_monotone hm hg (ae_of_all _ hmono)
  have hb n : ∀ᵐ ω ∂μ, μ⁻[g n | m] ω ≤ ⨅ i ≥ n, μ⁻[f i | m] ω := by
    have hbi (i : ℕ) : ∀ᵐ ω ∂μ, n ≤ i → μ⁻[g n | m] ω ≤ μ⁻[f i | m] ω := by
      by_cases hni : n ≤ i
      · exact (condLExp_mono (ae_of_all _ (fun ω => iInf₂_le i hni))).mono fun ω h _ => h
      · exact ae_of_all _ (fun _ h => (hni h).elim)
    filter_upwards [ae_all_iff.mpr hbi] with ω hω
    exact le_iInf₂ fun i hi => hω i hi
  have he : (fun ω => liminf (fun n => f n ω) atTop) = (fun ω => ⨆ n, g n ω) := by
    funext ω
    exact liminf_eq_iSup_iInf_of_nat
  rw [he]
  filter_upwards [hi, ae_all_iff.mpr hb] with ω hω hbω
  rw [hω, liminf_eq_iSup_iInf_of_nat]
  exact iSup_mono fun n => hbω n

/-- Conditional Fatou in the finite real setting. Both the functions and
conditional expectations may converge only almost surely; no UI is required.
Positivity of the limits is derived from that of the approximating functions. -/
theorem condExp_le_of_nonneg_tendsto (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f : ℕ → Ω → ℝ} {u v : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hu : Integrable u μ)
    (hpos : ∀ n, 0 ≤ᵐ[μ] f n)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (u ω)))
    (hcond : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f n | m] ω) atTop (𝓝 (v ω))) :
    μ[u | m] ≤ᵐ[μ] v := by
  have hup : 0 ≤ᵐ[μ] u := by
    filter_upwards [hlim, ae_all_iff.mpr hpos] with ω ht hp
    exact ge_of_tendsto ht (Eventually.of_forall hp)
  have hcp n : 0 ≤ᵐ[μ] μ[f n | m] := condExp_nonneg (hpos n)
  have hvp : 0 ≤ᵐ[μ] v := by
    filter_upwards [hcond, ae_all_iff.mpr hcp] with ω ht hp
    exact ge_of_tendsto ht (Eventually.of_forall hp)
  have hfi := condLExp_liminf_le hm (fun n => (hf n).aemeasurable.ennreal_ofReal)
  have hleft : (fun ω => liminf (fun n => ENNReal.ofReal (f n ω)) atTop) =ᵐ[μ]
      fun ω => ENNReal.ofReal (u ω) :=
    hlim.mono fun ω ht => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).liminf_eq
  filter_upwards [hfi, condLExp_congr_ae (mΩ := m) hleft,
    condLExp_ofReal m hu hup, ae_all_iff.mpr (fun n => condLExp_ofReal m (hf n) (hpos n)),
    hcond, hvp] with ω hFatou he huω hn ht hp
  have hr : liminf (fun n => μ⁻[(fun ω => ENNReal.ofReal (f n ω)) | m] ω) atTop =
      ENNReal.ofReal (v ω) := by
    simp_rw [hn]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).liminf_eq
  rw [he, huω, hr] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hp).mp hFatou


end MeasureTheory
