/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Process.Martingale.RadonNikodym.Basic
public import BranchProc.MeasureTheory.Measure.Decomposition.DensityRatio

namespace BranchProc

/-!
# Limits of finite-stage Radon–Nikodym derivatives

## Public declarations

In `MeasureTheory`, for finite measures on a generating discrete filtration:

* `ae_tendsto_rnDeriv_trim_of_iSup_eq` recovers the global RN derivative under
  the base measure, without any local or global absolute-continuity assumption.
* `ae_tendsto_rnDeriv_trim_add` gives the extended limit under `ν+μ`, assuming
  only finite-stage absolute continuity. The limit is `(dν/d(ν+μ))/(dμ/d(ν+μ))`.
* `tendsto_rnDeriv_trim_of_absolutelyContinuous` derives the former
  globally-AC a.e. and L¹ assertion from the unrestricted pointwise theorem
  and native conditional-expectation L¹ convergence.
* `withDensity_limsup_rnDeriv_trim_add_restrict` gives
  `ν = μ.withDensity D∞ + ν.restrict {D∞=∞}`, where `D∞=limsup Dₙ`.
* `singularPart_eq_restrict_limsup_rnDeriv_trim` identifies that restriction
  with Mathlib's singular part.
* `absolutelyContinuous_iff_limsup_rnDeriv_trim_ne_top` characterizes global
  absolute continuity by finiteness of the limit under the changed measure.
* `mutuallySingular_iff_limsup_rnDeriv_trim_eq_zero` detects singularity by a
  zero limit under the base measure; it needs no local AC.
* `mutuallySingular_iff_limsup_rnDeriv_trim_eq_top` detects it by an infinite
  limit under the changed measure, retaining the finite-stage AC hypothesis.
* `lintegral_limsup_rnDeriv_trim_add_measure_top` gives the mass balance
  `∫ D∞ dμ + ν(D∞=∞) = ν(univ)`.
* `absolutelyContinuous_iff_lintegral_limsup_rnDeriv_trim_eq` characterizes
  global AC by preservation of total mass by the limit (expectation one
  in the probability case).

No martingale, branching or uniform-integrability assumption is imposed on
these RN limit statements beyond the hypotheses explicitly listed. On the
base-measure side the RN derivative represents only the absolutely continuous
part, so its identification does not assert a global density of all of `ν`.

The dominating measure `μ+ν` separates absolute continuity from singular
mass without any probability normalization. The argument follows the common
mixture proof in *Branching random walk*, Fudan University lecture notes
(Fall 2023), p. 14 (author unidentified in the supplied copy).
-/

@[expose] public section

namespace MeasureTheory
open _root_.MeasureTheory

open _root_.Filter
open scoped _root_.ENNReal _root_.Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ℱ : Filtration ℕ mΩ}

private lemma ae_tendsto_rnDeriv_trim_ac
    (hgenerate : ⨆ n, ℱ n = mΩ) (hac : ν ≪ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) atTop
        (𝓝 ((ν.rnDeriv μ ω).toReal)) := by
  have heq (n : ℕ) := ae_eq_of_ae_eq_trim (toReal_rnDeriv_trim (ℱ.le n) hac)
  have hi : Integrable (fun ω => (ν.rnDeriv μ ω).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  have hm : StronglyMeasurable[⨆ n, ℱ n] (fun ω => (ν.rnDeriv μ ω).toReal) := by
    rw [hgenerate]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  filter_upwards [hi.tendsto_ae_condExp (ℱ := ℱ) hm, ae_all_iff.2 heq] with ω ht heqω
  simpa only [heqω] using ht

private lemma ae_tendsto_ennreal_rnDeriv_trim_ac
    (hgenerate : ⨆ n, ℱ n = mΩ) (hac : ν ≪ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop (𝓝 (ν.rnDeriv μ ω)) := by
  have hf (n : ℕ) : ∀ᵐ ω ∂μ,
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω ≠ ∞ :=
    ae_of_ae_trim (ℱ.le n) (Measure.rnDeriv_ne_top _ _)
  filter_upwards [ae_tendsto_rnDeriv_trim_ac hgenerate hac,
    ae_all_iff.2 hf, Measure.rnDeriv_ne_top ν μ] with ω ht hfω hω
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  change Tendsto (fun n => ENNReal.ofReal
    (((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal)) atTop
    (𝓝 (ENNReal.ofReal ((ν.rnDeriv μ ω).toReal))) at h
  simpa only [ENNReal.ofReal_toReal (hfω _), ENNReal.ofReal_toReal hω] using h

/-- On a generating filtration, the local RN derivatives recover the global
RN derivative under the base measure, without local or global AC. -/
theorem ae_tendsto_rnDeriv_trim_of_iSup_eq
    (hgenerate : ⨆ n, ℱ n = mΩ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop (𝓝 (ν.rnDeriv μ ω)) := by
  let ρ := ν + μ
  have hν : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hμ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have heq (n : ℕ) := ae_eq_of_ae_eq_trim
    (Measure.rnDeriv_eq_div (hν.trim (ℱ.le n)) (hμ.trim (ℱ.le n)))
  filter_upwards [hμ (ae_tendsto_ennreal_rnDeriv_trim_ac hgenerate hν),
    hμ (ae_tendsto_ennreal_rnDeriv_trim_ac hgenerate hμ), ae_all_iff.2 heq,
    Measure.rnDeriv_eq_div hν hμ, Measure.rnDeriv_pos hμ,
    hμ (Measure.rnDeriv_ne_top μ ρ)] with ω hνt hμt heqω hg hp ht
  have h := ENNReal.Tendsto.div hνt (Or.inr hp.ne') hμt (Or.inl ht)
  simpa only [← heqω, ← hg] using h

/-- Local AC identifies the extended density limit also under the changed
measure, where it can be infinite. -/
theorem ae_tendsto_rnDeriv_trim_add
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    ∀ᵐ ω ∂(ν + μ), Tendsto (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop
        (𝓝 (ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω)) := by
  let ρ := ν + μ
  have hν : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hμ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have heq (n : ℕ) : (fun ω =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) =ᵐ[ρ]
      (fun ω => (ν.trim (ℱ.le n)).rnDeriv (ρ.trim (ℱ.le n)) ω /
        (μ.trim (ℱ.le n)).rnDeriv (ρ.trim (ℱ.le n)) ω) := by
    apply ae_eq_of_ae_eq_trim
    have hρ : ρ.trim (ℱ.le n) ≪ μ.trim (ℱ.le n) := by
      dsimp [ρ]
      rw [trim_add]
      exact (hac n).add_left Measure.AbsolutelyContinuous.rfl
    exact hρ (Measure.rnDeriv_eq_div (hν.trim (ℱ.le n)) (hμ.trim (ℱ.le n)))
  have hpos : ∀ᵐ ω ∂ρ, ν.rnDeriv ρ ω ≠ 0 ∨ μ.rnDeriv ρ ω ≠ 0 := by
    rw [ae_add_measure_iff]
    exact ⟨(Measure.rnDeriv_pos hν).mono (fun _ h => Or.inl h.ne'),
      (Measure.rnDeriv_pos hμ).mono (fun _ h => Or.inr h.ne')⟩
  filter_upwards [ae_tendsto_ennreal_rnDeriv_trim_ac hgenerate hν,
    ae_tendsto_ennreal_rnDeriv_trim_ac hgenerate hμ,
    ae_all_iff.2 heq, hpos, Measure.rnDeriv_ne_top μ ρ] with ω hνt hμt heqω hp ht
  have h := ENNReal.Tendsto.div hνt hp hμt (Or.inl ht)
  exact h.congr' (Filter.Eventually.of_forall fun n => (heqω n).symm)

/-- Almost-everywhere and L¹ convergence in the globally AC case. The
pointwise assertion is a specialization of the unrestricted RN limit theorem. -/
theorem tendsto_rnDeriv_trim_of_absolutelyContinuous
    (hgenerate : ⨆ n, ℱ n = mΩ) (hac : ν ≪ μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) atTop
        (𝓝 ((ν.rnDeriv μ ω).toReal))) ∧
    Tendsto (fun n => eLpNorm (fun ω =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal -
        (ν.rnDeriv μ ω).toReal) 1 μ) atTop (𝓝 0) := by
  constructor
  · filter_upwards [ae_tendsto_rnDeriv_trim_of_iSup_eq (μ := μ) (ν := ν) hgenerate,
      Measure.rnDeriv_ne_top ν μ] with ω ht hf
    exact (ENNReal.tendsto_toReal hf).comp ht
  · have heq (n : ℕ) := ae_eq_of_ae_eq_trim (toReal_rnDeriv_trim (ℱ.le n) hac)
    have hi : Integrable (fun ω => (ν.rnDeriv μ ω).toReal) μ :=
      Measure.integrable_toReal_rnDeriv
    have hm : StronglyMeasurable[⨆ n, ℱ n] (fun ω => (ν.rnDeriv μ ω).toReal) := by
      rw [hgenerate]
      exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
    refine (hi.tendsto_eLpNorm_condExp (ℱ := ℱ) hm).congr' ?_
    apply Filter.Eventually.of_forall
    intro n
    exact (eLpNorm_congr_ae ((heq n).sub (Filter.EventuallyEq.rfl))).symm

private lemma ae_limsup_rnDeriv_trim_eq_densityRatio
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    (fun ω => limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop) =ᵐ[ν + μ]
      (fun ω => ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω) :=
  (ae_tendsto_rnDeriv_trim_add hgenerate hac).mono fun _ h => h.limsup_eq

/-- The actual extended density limit gives the full Lebesgue decomposition,
including the singular mass carried by its infinite-value set. -/
theorem withDensity_limsup_rnDeriv_trim_add_restrict
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    let D := fun ω => limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop
    μ.withDensity D + ν.restrict {ω | D ω = ∞} = ν := by
  have heq := ae_limsup_rnDeriv_trim_eq_densityRatio hgenerate hac
  have heqμ := (ae_add_measure_iff.mp heq).2
  have heqν := (ae_add_measure_iff.mp heq).1
  have hsets : {ω | limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop = ∞} =ᵐ[ν]
      {ω | ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω = ∞} :=
    heqν.mono fun _ h => by simp only [Set.mem_ofPred_eq, h]
  dsimp only
  rw [withDensity_congr_ae heqμ, Measure.restrict_congr_set hsets]
  exact Measure.withDensity_add_restrict_densityRatio
    (Measure.AbsolutelyContinuous.rfl.add_right' _) (Measure.AbsolutelyContinuous.rfl.add_right _)

/-- The singular part is exactly the mass where the local density diverges
in the extended nonnegative reals. -/
theorem singularPart_eq_restrict_limsup_rnDeriv_trim
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    ν.singularPart μ = ν.restrict {ω | limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop = ∞} := by
  have heq := (ae_add_measure_iff.mp
    (ae_limsup_rnDeriv_trim_eq_densityRatio hgenerate hac)).1
  have hsets : {ω | limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop = ∞} =ᵐ[ν]
      {ω | ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω = ∞} :=
    heq.mono fun _ h => by simp only [Set.mem_ofPred_eq, h]
  rw [Measure.restrict_congr_set hsets]
  exact Measure.singularPart_eq_restrict_densityRatio
    (Measure.AbsolutelyContinuous.rfl.add_right' _) (Measure.AbsolutelyContinuous.rfl.add_right _)

/-- No singular mass is lost exactly when the extended density limit is
finite almost everywhere under the changed measure. -/
theorem absolutelyContinuous_iff_limsup_rnDeriv_trim_ne_top
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    ν ≪ μ ↔ ∀ᵐ ω ∂ν, limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop ≠ ∞ := by
  rw [← Measure.singularPart_eq_zero, singularPart_eq_restrict_limsup_rnDeriv_trim hgenerate hac,
    Measure.restrict_eq_zero]
  simp only [ae_iff, not_not]

/-- Singularity is detected by a zero density limit under the base measure.
Unlike changed-measure limit assertions, this needs no local AC. -/
theorem mutuallySingular_iff_limsup_rnDeriv_trim_eq_zero
    (hgenerate : ⨆ n, ℱ n = mΩ) :
    ν ⟂ₘ μ ↔ (fun ω => limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop) =ᵐ[μ] 0 := by
  have heq := (ae_tendsto_rnDeriv_trim_of_iSup_eq (μ := μ) (ν := ν) hgenerate).mono
    (fun _ h => h.limsup_eq)
  rw [← Measure.rnDeriv_eq_zero]
  exact ⟨fun h => Filter.EventuallyEq.trans heq h,
    fun h => Filter.EventuallyEq.trans (Filter.EventuallyEq.symm heq) h⟩

/-- The expected terminal density plus the singular mass equals the original
changed mass, before any probability normalization. -/
theorem lintegral_limsup_rnDeriv_trim_add_measure_top
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    let D := fun ω => limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop
    (∫⁻ ω, D ω ∂μ) + ν {ω | D ω = ∞} = ν Set.univ := by
  have h := congrArg (fun η : Measure Ω => η Set.univ)
    (withDensity_limsup_rnDeriv_trim_add_restrict hgenerate hac)
  simpa only [add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.restrict_univ] using h

/-- Global absolute continuity is equivalent to preservation of total mass
by the terminal density (unit expectation for probability measures). -/
theorem absolutelyContinuous_iff_lintegral_limsup_rnDeriv_trim_eq
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    ν ≪ μ ↔ (∫⁻ ω, limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop ∂μ) = ν Set.univ := by
  have hmass := lintegral_limsup_rnDeriv_trim_add_measure_top hgenerate hac
  dsimp only at hmass
  rw [absolutelyContinuous_iff_limsup_rnDeriv_trim_ne_top hgenerate hac]
  simp only [ae_iff, not_not]
  constructor
  · intro hz
    simpa only [hz, add_zero] using hmass
  · intro hm
    rw [hm] at hmass
    exact (ENNReal.add_right_inj (measure_ne_top ν Set.univ)).mp
      (hmass.trans (add_zero (ν Set.univ)).symm)

/-- Complete singularity is equivalent to divergence of the local density
under the changed measure. This retains the local AC needed for that measure. -/
theorem mutuallySingular_iff_limsup_rnDeriv_trim_eq_top
    (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    ν ⟂ₘ μ ↔ ∀ᵐ ω ∂ν, limsup (fun n =>
      (ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω) atTop = ∞ := by
  constructor
  · intro hsing
    have hμ : μ ≪ ν + μ := Measure.AbsolutelyContinuous.rfl.add_right' _
    have hν : ν ≪ ν + μ := Measure.AbsolutelyContinuous.rfl.add_right _
    have hr : ν.restrict {ω | ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω = ∞} = ν :=
      (Measure.singularPart_eq_restrict_densityRatio hμ hν).symm.trans
        (Measure.singularPart_eq_self.mpr hsing)
    have hs : MeasurableSet {ω | ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω = ∞} :=
      ((Measure.measurable_rnDeriv _ _).div (Measure.measurable_rnDeriv _ _))
        (measurableSet_singleton ∞)
    have hp : ∀ᵐ ω ∂ν, ν.rnDeriv (ν + μ) ω / μ.rnDeriv (ν + μ) ω = ∞ := by
      have hsupport := ae_restrict_mem (μ := ν) hs
      rw [hr] at hsupport
      exact hsupport
    filter_upwards [(ae_add_measure_iff.mp
      (ae_limsup_rnDeriv_trim_eq_densityRatio hgenerate hac)).1, hp] with ω he hpω
    exact he.trans hpω
  · intro htop
    apply Measure.singularPart_eq_self.mp
    rw [singularPart_eq_restrict_limsup_rnDeriv_trim hgenerate hac]
    exact Measure.restrict_eq_self_of_ae_mem htop

end MeasureTheory
