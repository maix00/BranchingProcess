/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.Moments.Concentration
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic

/-!
# Lower-tail concentration of independent rooted counts

## Public declarations

* `RootIndexed.measure_sum_root_observable_le_half_mean`: Apply the same bound to m independent root observables.
* `RootIndexed.measure_sum_root_count_le_half_mean`: For extended nonnegative counts with finite first and second moments, apply the real Chebyshev bound without identifying infinity with zero.
* `RootIndexed.measure_sum_root_count_le_exponential_mean`: If E[C] ≥ exp(ab), E[C²] ≤ exp(a(2b+c)), then P(S ≤ m exp(ab)/2) ≤ 4 exp(ac)/m.

* `RootIndexed.measure_finiteRoot_sum_le_half_of_moments`: An exponential lower-tail bound for finite-root nonnegative counts.

The count bound for the existing independent rooted field law, including extended nonnegative counts and the exponential moment form.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open BranchProc.ProbabilityTheory

/-- The count concentration transfers through the existing independent root
product law, with moments computed on a single rooted field. -/
theorem RootIndexed.measure_sum_root_observable_le_half_mean
    {Root ι X : Type*} [MeasurableSpace X]
    (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (A : Finset Root) (hA : 0 < A.card)
    (g : BranchProc.Combinatorics.Branching.StepField ι X → ℝ)
    (hg : Measurable g) (hLp : MemLp g 2 (offspringFieldLaw μ))
    (mean second : ℝ) (hmean : 0 < mean)
    (hfirst : (∫ ω, g ω ∂offspringFieldLaw μ) = mean)
    (hsecond : (∫ ω, (g ω)^2 ∂offspringFieldLaw μ) ≤ second) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {field | (∑ r ∈ A, g (field r)) ≤ (A.card : ℝ) * mean / 2} ≤
      ENNReal.ofReal ((A.card : ℝ) * second / ((A.card : ℝ) * mean / 2)^2) := by
  classical
  let ν := RootIndexed.stepFieldLaw (Root := Root) μ
  have hp (r : Root) : MeasurePreserving (fun field : RootIndexed.StepField Root ι X => field r)
      ν (offspringFieldLaw μ) :=
    ⟨measurable_pi_apply r, RootIndexed.stepFieldLaw_root_marginal μ r⟩
  refine measure_sum_le_half_mean_of_pairwise_indep (μ := ν) A hA
    (fun r (field : RootIndexed.StepField Root ι X) => g (field r))
    (fun r _ => hLp.comp_measurePreserving (hp r)) ?_ mean second hmean ?_ ?_
  · intro i hi j hj hij
    exact ((RootIndexed.stepFieldLaw_roots_independent (Root := Root) μ).indepFun hij).comp hg hg
  · intro r hr
    calc
      _ = ∫ x, g x ∂ν.map (fun field => field r) :=
        (integral_map (hp r).measurable.aemeasurable hg.aestronglyMeasurable).symm
      _ = mean := by rw [(hp r).map_eq]; exact hfirst
  · intro r hr
    calc
      _ = ∫ x, (g x)^2 ∂ν.map (fun field => field r) :=
        (integral_map (hp r).measurable.aemeasurable (hg.pow_const 2).aestronglyMeasurable).symm
      _ ≤ second := by rw [(hp r).map_eq]; exact hsecond

/-- Concentration for actual finite-root counts, retaining the extended-real event. -/
theorem RootIndexed.measure_finiteRoot_sum_le_half_of_moments
    {E : Type*} [MeasurableSpace E] (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (g : BranchProc.Combinatorics.Branching.StepField ℕ E → ℝ≥0∞) (hg : Measurable g)
    (m s : ℝ) (hm : 0 < m) (hs : 0 < s)
    (hmean : ENNReal.ofReal m ≤ ∫⁻ ω, g ω ∂offspringFieldLaw μ)
    (hmeanTop : (∫⁻ ω, g ω ∂offspringFieldLaw μ) ≠ ∞)
    (hsecond : (∫⁻ ω, (g ω)^2 ∂offspringFieldLaw μ) ≤ ENNReal.ofReal s) :
    finiteRootStepFieldLaw μ N
      {ω | (∑ i : Fin N, g (ω i)) ≤ ENNReal.ofReal ((N : ℝ)*m/2)} ≤
        ENNReal.ofReal (Real.exp (-((N : ℝ)*m^2/(16*s)))) := by
  let Q := finiteRootStepFieldLaw μ N
  let X := fun (i : Fin N) (ω : FiniteRootStepField N ℕ E) => (g (ω i)).toReal
  let j : Fin N := ⟨0,hN⟩
  let eval := fun (ω : FiniteRootStepField N ℕ E) => ω j
  have hem : Measurable eval := measurable_pi_apply j
  have hmap : Q.map eval = offspringFieldLaw μ := finiteRootStepFieldLaw_root_marginal μ j
  have mp : MeasurePreserving eval Q (offspringFieldLaw μ) := ⟨hem,hmap⟩
  have hX (i : Fin N) : Measurable (X i) := hg.ennreal_toReal.comp (measurable_pi_apply i)
  have hindep : iIndepFun X Q := by
    simpa [X, Function.comp_def] using
      (finiteRootStepFieldLaw_roots_independent (α := ℕ) μ N).comp
        (fun _ ω => (g ω).toReal) (fun _ => hg.ennreal_toReal)
  have hi (i k : Fin N) : IdentDistrib (X i) (X k) Q Q := by
    have hbase : IdentDistrib (fun (ω : FiniteRootStepField N ℕ E) => ω i)
        (fun ω => ω k) Q Q := by
      refine ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply k).aemeasurable,?_⟩
      dsimp [Q]
      rw [finiteRootStepFieldLaw_root_marginal μ i, finiteRootStepFieldLaw_root_marginal μ k]
    exact hbase.comp hg.ennreal_toReal
  have h2top : (∫⁻ ω, (g ω)^2 ∂offspringFieldLaw μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsecond
  have hLp : MemLp (fun ω => (g ω).toReal) 2 (offspringFieldLaw μ) := by
    apply (memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).2
    simpa only [ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top (hg.pow_const 2).aemeasurable h2top
  have hLp' : MemLp (X j) 2 Q := hLp.comp_measurePreserving mp
  have hI' : Integrable (X j) Q := hLp'.integrable (by norm_num)
  have h2' : Integrable (fun ω => (X j ω)^2) Q :=
    (memLp_two_iff_integrable_sq (hX j).aestronglyMeasurable).mp hLp'
  have hmean' : m ≤ ∫ ω, X j ω ∂Q := by
    change m ≤ ∫ ω, (g (eval ω)).toReal ∂Q
    rw [← integral_map (μ := Q) hem.aemeasurable hg.ennreal_toReal.aestronglyMeasurable, hmap,
      integral_toReal hg.aemeasurable (ae_lt_top hg hmeanTop)]
    simpa [ENNReal.toReal_ofReal hm.le] using ENNReal.toReal_mono hmeanTop hmean
  have hsecond' : (∫ ω, (X j ω)^2 ∂Q) ≤ s := by
    change (∫ ω, (g (eval ω)).toReal^2 ∂Q) ≤ s
    simp_rw [← ENNReal.toReal_pow]
    rw [← integral_map (μ := Q) hem.aemeasurable (hg.pow_const 2).ennreal_toReal.aestronglyMeasurable,
      hmap, integral_toReal (hg.pow_const 2).aemeasurable (ae_lt_top (hg.pow_const 2) h2top)]
    simpa [ENNReal.toReal_ofReal hs.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsecond
  refine (measure_mono (t := {ω | (∑ i : Fin N, X i ω) ≤ (N : ℝ)*m/2}) ?_).trans ?_
  · intro field hf
    change (∑ i : Fin N, g (field i)) ≤ ENNReal.ofReal ((N : ℝ)*m/2) at hf
    have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
    have hfinite' : ∀ i ∈ (Finset.univ : Finset (Fin N)), g (field i) ≠ ∞ := by
      intro i hi
      exact ne_top_of_le_ne_top hfinite
        (Finset.single_le_sum (f := fun k => g (field k)) (fun _ _ => zero_le) hi)
    change (∑ i : Fin N, (g (field i)).toReal) ≤ (N : ℝ)*m/2
    rw [← ENNReal.toReal_sum hfinite']
    simpa [ENNReal.toReal_ofReal (show 0 ≤ (N : ℝ)*m/2 by positivity)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
  · simpa [Q, Finset.card_univ] using
      measure_iid_nonnegative_sum_le_half_mean Q X Finset.univ j (Finset.mem_univ j)
        hX hindep (fun i _ k _ => hi i k) (fun _ _ => ENNReal.toReal_nonneg)
        hI' h2' m s hm hs hmean' hsecond'

end BranchProc.ProbabilityTheory.BranchingRandomWalk

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk

open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)

/-- Extended nonnegative counts with a finite second moment can be passed
directly to the independent-root lower-tail bound. The event compares the
actual extended count with the finite threshold, without treating infinity
as zero. -/
theorem RootIndexed.measure_sum_root_count_le_half_mean
    {Root ι X : Type*} [MeasurableSpace X]
    (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (A : Finset Root) (hA : 0 < A.card)
    (g : BranchProc.Combinatorics.Branching.StepField ι X → ℝ≥0∞)
    (hg : Measurable g) (mean second : ℝ≥0∞)
    (hmean : 0 < mean) (hmeanTop : mean ≠ ∞) (hsecondTop : second ≠ ∞)
    (hfirst : (∫⁻ ω, g ω ∂offspringFieldLaw μ) = mean)
    (hsecond : (∫⁻ ω, (g ω)^2 ∂offspringFieldLaw μ) ≤ second) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {field | (∑ r ∈ A, g (field r)) ≤
        ENNReal.ofReal ((A.card : ℝ) * mean.toReal / 2)} ≤
      ENNReal.ofReal ((A.card : ℝ) * second.toReal /
        ((A.card : ℝ) * mean.toReal / 2)^2) := by
  classical
  have h2top : (∫⁻ ω, (g ω)^2 ∂offspringFieldLaw μ) ≠ ∞ :=
    ne_top_of_le_ne_top hsecondTop hsecond
  have hLp : MemLp (fun ω => (g ω).toReal) 2 (offspringFieldLaw μ) := by
    apply (memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).2
    simpa only [ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top (hg.pow_const 2).aemeasurable h2top
  have hFirstR : (∫ ω, (g ω).toReal ∂offspringFieldLaw μ) = mean.toReal := by
    rw [integral_toReal hg.aemeasurable (ae_lt_top hg (by rw [hfirst]; exact hmeanTop)), hfirst]
  have hSecondR : (∫ ω, (g ω).toReal ^ 2 ∂offspringFieldLaw μ) ≤ second.toReal := by
    simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal (hg.pow_const 2).aemeasurable (ae_lt_top (hg.pow_const 2) h2top)]
    exact ENNReal.toReal_mono hsecondTop hsecond
  have hmeanR : 0 < mean.toReal := ENNReal.toReal_pos hmean.ne' hmeanTop
  refine (measure_mono ?_).trans
    (RootIndexed.measure_sum_root_observable_le_half_mean μ A hA
      (fun ω => (g ω).toReal) hg.ennreal_toReal hLp mean.toReal second.toReal hmeanR hFirstR hSecondR)
  intro field hf
  change (∑ r ∈ A, g (field r)) ≤ ENNReal.ofReal ((A.card : ℝ) * mean.toReal / 2) at hf
  have hfinite : (∑ r ∈ A, g (field r)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hfinite' : ∀ r ∈ A, g (field r) ≠ ∞ := by
    intro r hr
    exact ne_top_of_le_ne_top hfinite (Finset.single_le_sum (f := fun i => g (field i)) (fun i _ => zero_le) hr)
  change (∑ r ∈ A, (g (field r)).toReal) ≤ (A.card : ℝ) * mean.toReal / 2
  rw [← ENNReal.toReal_sum hfinite']
  simpa [ENNReal.toReal_ofReal (show 0 ≤ (A.card : ℝ) * mean.toReal / 2 by positivity)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hf

end BranchProc.ProbabilityTheory.BranchingRandomWalk

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)

/-- Exponential first- and second-moment bounds give the independent forest
count estimate used in Mallein's Corollary 3.5. The probabilistic input is
the true one-root count, not a Bernoulli replacement. -/
theorem RootIndexed.measure_sum_root_count_le_exponential_mean
    {Root ι X : Type*} [MeasurableSpace X]
    (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (A : Finset Root) (hA : 0 < A.card)
    (g : BranchProc.Combinatorics.Branching.StepField ι X → ℝ≥0∞)
    (hg : Measurable g) (mean second : ℝ≥0∞)
    (hmeanTop : mean ≠ ∞) (hsecondTop : second ≠ ∞)
    (hfirst : (∫⁻ ω, g ω ∂offspringFieldLaw μ) = mean)
    (hsecond : (∫⁻ ω, (g ω)^2 ∂offspringFieldLaw μ) ≤ second)
    (a b c : ℝ) (hmean : Real.exp (a*b) ≤ mean.toReal)
    (hsecondExp : second.toReal ≤ Real.exp (a*(2*b+c))) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {field | (∑ r ∈ A, g (field r)) ≤
        ENNReal.ofReal ((A.card : ℝ) * Real.exp (a*b) / 2)} ≤
      ENNReal.ofReal (4 * Real.exp (a*c) / (A.card : ℝ)) := by
  classical
  have hmR : 0 < (A.card : ℝ) := by exact_mod_cast hA
  have hμR : 0 < mean.toReal := (Real.exp_pos _).trans_le hmean
  have hμ : 0 < mean := by
    by_contra! h
    have : mean = 0 := le_antisymm h bot_le
    simp [this] at hμR
  have hτ : (A.card : ℝ) * Real.exp (a*b) / 2 ≤ (A.card : ℝ) * mean.toReal / 2 := by
    gcongr
  refine (measure_mono (fun field hf => le_trans hf (ENNReal.ofReal_le_ofReal hτ))).trans
    ((RootIndexed.measure_sum_root_count_le_half_mean μ A hA g hg mean second hμ hmeanTop
      hsecondTop hfirst hsecond).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (A.card : ℝ) * Real.exp (a*(2*b+c)) /
        ((A.card : ℝ) * Real.exp (a*b) / 2)^2 := by
      gcongr
    _ = 4 * Real.exp (a*c) / (A.card : ℝ) := by
      rw [show a*(2*b+c) = a*b+a*b+a*c by ring, Real.exp_add, Real.exp_add]
      field_simp [ne_of_gt hmR, ne_of_gt (Real.exp_pos (a*b))] <;> ring

end BranchProc.ProbabilityTheory.BranchingRandomWalk
