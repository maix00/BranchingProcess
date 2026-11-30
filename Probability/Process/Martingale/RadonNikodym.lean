/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Local Radon–Nikodym density martingales

## Public declarations

In `MeasureTheory`:

* `martingale_rnDeriv_trim`: the densities of the restrictions of a finite
  measure `ν` with respect to `μ` form a martingale, assuming only absolute
  continuity at each time and a sigma-finite filtration for `μ`. The time
  index is any preorder; neither measure need be a probability.

* `eLpNorm_rnDeriv_trim`: each local density has L¹ norm `ν(univ)`.
* `uniformIntegrable_rnDeriv_trim`: global absolute continuity gives uniformly
  integrable local densities, on any preordered filtration without generation.
* `ae_tendsto_rnDeriv_trim`: for a finite base measure and discrete time,
  local densities converge almost everywhere without global absolute continuity.
* `tendsto_rnDeriv_trim_of_absolutelyContinuous`: if the filtration generates
  the ambient sigma-algebra and `ν ≪ μ`, convergence is almost everywhere and
  in L¹ to the native global Radon–Nikodym derivative.
* `withDensity_limitProcess_rnDeriv_trim`: under uniform integrability,
  `μ.withDensity (ofReal (limitProcess X μ)) = ν` on the generated sigma-algebra.
* `uniformIntegrable_rnDeriv_trim_iff`: for finite `μ,ν` and a generating
  filtration, locally absolutely continuous densities are uniformly integrable
  exactly when `ν ≪ μ` globally.

These are the density-martingale step of *Branching random walk*, Fudan
University lecture notes (Fall 2023), p. 14 (author not identified in the
supplied copy), citing R. Durrett, *Probability: Theory and Examples*, fourth
edition (2010), §5.3.3. No global absolute continuity or terminal density is
assumed by the basic martingale and almost-everywhere convergence results.
The terminal criterion characterizes global absolute continuity separately.
Existing native measures, restrictions and martingales are used;
there is no separate density-process structure. The finite-base hypothesis
of the convergence and closure results is inherited from the native martingale
convergence tools; it is not claimed to be necessary.
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} [Preorder T]
  {μ ν : Measure Ω} [IsFiniteMeasure ν] {ℱ : Filtration T mΩ}

/-- The local density has the prescribed integral on every current event. -/
private lemma setIntegral_rnDeriv_trim [SigmaFiniteFiltration μ ℱ] (t : T)
    (hac : ν.trim (ℱ.le t) ≪ μ.trim (ℱ.le t))
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    (∫ ω in A, ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal ∂μ) =
      ν.real A := by
  rw [setIntegral_trim (ℱ.le t)
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable hA,
    Measure.setIntegral_toReal_rnDeriv hac]
  simp only [measureReal_def, trim_measurableSet_eq (ℱ.le t) hA]

/-- Local absolute continuity suffices for the density martingale; no absolute
continuity on the entire ambient sigma-algebra is required. -/
theorem martingale_rnDeriv_trim [SigmaFiniteFiltration μ ℱ]
    (hac : ∀ t, ν.trim (ℱ.le t) ≪ μ.trim (ℱ.le t)) :
    Martingale (fun t ω =>
      ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal) ℱ μ := by
  have hm (t : T) : StronglyMeasurable[ℱ t] (fun ω =>
      ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  have hi (t : T) : Integrable (fun ω =>
      ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal) μ :=
    integrable_of_integrable_trim (ℱ.le t) Measure.integrable_toReal_rnDeriv
  refine ⟨hm, fun i j hij => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hi j)
    (fun _ _ _ => (hi i).integrableOn) (fun A hA _ => ?_) (hm i).aestronglyMeasurable
  rw [setIntegral_rnDeriv_trim i (hac i) hA,
    setIntegral_rnDeriv_trim j (hac j) (ℱ.mono hij A hA)]

/-- The local density has constant L¹ norm equal to the total mass of `ν`. -/
theorem eLpNorm_rnDeriv_trim [SigmaFiniteFiltration μ ℱ] (t : T)
    (hac : ν.trim (ℱ.le t) ≪ μ.trim (ℱ.le t)) :
    eLpNorm (fun ω => ((ν.trim (ℱ.le t)).rnDeriv
      (μ.trim (ℱ.le t)) ω).toReal) 1 μ = ν Set.univ := by
  have hi : Integrable (fun ω => ((ν.trim (ℱ.le t)).rnDeriv
      (μ.trim (ℱ.le t)) ω).toReal) μ :=
    integrable_of_integrable_trim (ℱ.le t) Measure.integrable_toReal_rnDeriv
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← setIntegral_univ, setIntegral_rnDeriv_trim t hac MeasurableSet.univ]
  exact ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)

/-- A global density gives uniformly integrable local densities on any
preordered filtration, without a generation or discrete-time hypothesis. -/
theorem uniformIntegrable_rnDeriv_trim [IsFiniteMeasure μ] (hac : ν ≪ μ) :
    UniformIntegrable (fun t ω =>
      ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal) 1 μ := by
  have hi : Integrable (fun ω => (ν.rnDeriv μ ω).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  exact hi.uniformIntegrable_condExp_filtration.ae_eq fun t =>
    (ae_eq_of_ae_eq_trim (toReal_rnDeriv_trim (ℱ.le t) hac)).symm

/-- Under a finite base measure, locally absolutely continuous densities
converge almost everywhere, even without a global Radon–Nikodym derivative. -/
theorem ae_tendsto_rnDeriv_trim [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) atTop
      (𝓝 (ℱ.limitProcess (fun n ω =>
        ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) μ ω)) := by
  apply (martingale_rnDeriv_trim hac).submartingale.ae_tendsto_limitProcess
  simp_rw [eLpNorm_rnDeriv_trim _ (hac _)]
  simp [measure_lt_top ν Set.univ]

/-- Global absolute continuity identifies the limit, both almost everywhere
and in L¹, when the finite-stage sigma-algebras generate the ambient one. -/
theorem tendsto_rnDeriv_trim_of_absolutelyContinuous [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (hgenerate : ⨆ n, ℱ n = mΩ) (hac : ν ≪ μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) atTop
        (𝓝 ((ν.rnDeriv μ ω).toReal))) ∧
    Tendsto (fun n => eLpNorm (fun ω =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal -
        (ν.rnDeriv μ ω).toReal) 1 μ) atTop (𝓝 0) := by
  have heq (n : ℕ) := ae_eq_of_ae_eq_trim (toReal_rnDeriv_trim (ℱ.le n) hac)
  have hi : Integrable (fun ω => (ν.rnDeriv μ ω).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  have hm : StronglyMeasurable[⨆ n, ℱ n] (fun ω => (ν.rnDeriv μ ω).toReal) := by
    rw [hgenerate]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  constructor
  · filter_upwards [hi.tendsto_ae_condExp (ℱ := ℱ) hm, ae_all_iff.2 heq] with ω ht heqω
    simpa only [heqω] using ht
  · refine (hi.tendsto_eLpNorm_condExp (ℱ := ℱ) hm).congr' ?_
    apply Filter.Eventually.of_forall
    intro n
    exact (eLpNorm_congr_ae ((heq n).sub (Filter.EventuallyEq.rfl))).symm

/-- Uniform integrability closes the finite-stage densities to a density of
`ν` on the entire generated sigma-algebra. -/
theorem withDensity_limitProcess_rnDeriv_trim [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n))
    (hui : UniformIntegrable (fun n ω =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) 1 μ) :
    μ.withDensity (fun ω => ENNReal.ofReal (ℱ.limitProcess (fun n ω =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) μ ω)) = ν := by
  let X := fun n ω => ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal
  let W := ℱ.limitProcess X μ
  have hX : Martingale X ℱ μ := martingale_rnDeriv_trim hac
  have hi : Integrable W μ :=
    (hX.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt).integrable le_rfl
  have hnonneg : 0 ≤ᵐ[μ] W := by
    filter_upwards [ae_tendsto_rnDeriv_trim hac] with ω hω
    exact ge_of_tendsto hω (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hset (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      μ.withDensity (fun ω => ENNReal.ofReal (W ω)) A = ν A := by
    rw [withDensity_apply _ (ℱ.le n A hA),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (ae_restrict_of_ae hnonneg)]
    have heq : (∫ ω in A, W ω ∂μ) = ν.real A := by
      calc
        _ = ∫ ω in A, μ[W | ℱ n] ω ∂μ := (setIntegral_condExp (ℱ.le n) hi hA).symm
        _ = ∫ ω in A, X n ω ∂μ :=
          setIntegral_congr_ae (ℱ.le n A hA)
            ((hX.ae_eq_condExp_limitProcess hui n).symm.mono fun ω h _ => h)
        _ = ν.real A := setIntegral_rnDeriv_trim n (hac n) hA
    rw [heq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν A)]
  symm
  apply ext_of_generate_finite (⋃ n, {A | MeasurableSet[ℱ n] A})
  · calc
      mΩ = ⨆ n, ℱ n := hgenerate.symm
      _ = MeasurableSpace.generateFrom {A | ∃ n, MeasurableSet[ℱ n] A} :=
        MeasurableSpace.measurableSpace_iSup_eq ℱ
      _ = MeasurableSpace.generateFrom (⋃ n, {A | MeasurableSet[ℱ n] A}) := by
        congr 1
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  · exact isPiSystem_iUnion_of_monotone _
      (fun n => (ℱ n).isPiSystem_measurableSet) (fun _ _ h => ℱ.mono h)
  · intro A hA
    rcases Set.mem_iUnion.mp hA with ⟨n, hn⟩
    exact (hset n A hn).symm
  · exact (hset 0 Set.univ MeasurableSet.univ).symm

/-- For finite measures, global absolute continuity is exactly uniform
integrability of the local densities on a generating filtration. -/
theorem uniformIntegrable_rnDeriv_trim_iff [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (hgenerate : ⨆ n, ℱ n = mΩ)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    UniformIntegrable (fun n ω =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) 1 μ ↔ ν ≪ μ := by
  constructor
  · intro hui
    rw [← withDensity_limitProcess_rnDeriv_trim hgenerate hac hui]
    exact withDensity_absolutelyContinuous _ _
  · exact fun hglobal => uniformIntegrable_rnDeriv_trim hglobal

end MeasureTheory
