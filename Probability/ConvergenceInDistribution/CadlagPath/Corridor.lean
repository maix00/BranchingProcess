/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.ConvergenceInDistribution.DeterministicParameter
public import Probability.ConvergenceInDistribution.Portmanteau
public import Topology.Cadlag.Skorokhod.Corridor.Scaling
public import Topology.Cadlag.Skorokhod.Path.Separable

/-!
# Moving corridor probabilities under Skorokhod convergence

## Public declarations

- `MeasureTheory.ProbabilityMeasure.corridor_probability_bounds_of_tendsto_scale`:
  if `μᵢ ⇒ μ`, `cᵢ → c > 0`, then
  \[
  μ(O(l/c,u/c)) \le \liminf_i μ_i(O(l/c_i,u/c_i))
  ,\qquad \limsup_i μ_i(O(l/c_i,u/c_i)) \le μ(C(l/c,u/c)).
  \]
  Here `O` has a positive uniform interior margin and `C` is the closed corridor.
- `MeasureTheory.ProbabilityMeasure.tendsto_measure_corridor_of_tendsto_scale`:
  under the same hypotheses, if `μ(C(l/c,u/c) ∖ O(l/c,u/c)) = 0`, the
  moving-corridor probabilities converge to `μ(O(l/c,u/c))`.

No Lévy, stable, moment, zero-start or countably generated filter hypothesis is
used. The proof reuses the native weak-convergence product, continuous mapping
and Portmanteau APIs. These are the probability-transfer steps needed in
A. A. Mogul'skii, *Small deviations in the sample function space*,
Theorem 4, §5 (1974), whose proof reuses Lemma 4, equations (38)--(41), p. 762,
DOI:10.1137/1119081. Path-law convergence and the zero boundary mass must still
be proved from that article's process assumptions; they are not inferred here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Skorokhod
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

variable {ι : Type*} {l : Filter ι}
  {μs : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ)}
  {μ : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
  {scales : ι → ℝ} {scale : ℝ}

private theorem tendsto_scaledPathLaw
    (hμ : Tendsto μs l (nhds μ)) (hc : Tendsto scales l (nhds scale)) :
    Tendsto (fun i => (μs i).map (scalePath (scales i))) l
      (nhds (μ.map (scalePath scale))) := by
  let g : CadlagPath unitInterval ℝ × ℝ → CadlagPath unitInterval ℝ :=
    fun p => scalePath p.2 p.1
  have hg : Continuous g := continuous_scalePath.comp continuous_swap
  have h := tendsto_map_prod_dirac_of_tendsto μs μ hμ scales scale hc g hg
  have heq (ν : ProbabilityMeasure (CadlagPath unitInterval ℝ)) (c : ℝ) :
      (ν.prod (diracProba c)).map g = ν.map (scalePath c) := by
    apply Subtype.ext
    change ((ν : Measure _).prod (Measure.dirac c)).map g =
      (ν : Measure _).map (scalePath c)
    rw [Measure.prod_dirac, Measure.map_map hg.measurable
      (show Measurable (fun x : CadlagPath unitInterval ℝ => (x, c)) from
        measurable_id.prodMk measurable_const)]
    rfl
  simpa only [heq] using h

private theorem scaled_measure_open
    (ν : ProbabilityMeasure (CadlagPath unitInterval ℝ))
    {c : ℝ} (hc : 0 < c) (lower upper : ℝ) :
    ((ν.map (scalePath c) : ProbabilityMeasure _) : Measure _)
        (rangeInOpenInterval lower upper) =
      (ν : Measure _) (rangeInOpenInterval (lower / c) (upper / c)) := by
  have hm : Measurable (scalePath c) :=
    (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  rw [toMeasure_map, Measure.map_apply hm
    (measurableSet_rangeInOpenInterval lower upper)]
  congr 1
  ext path
  exact mem_rangeInOpenInterval_scalePath_iff hc path

private theorem scaled_measure_closed
    (ν : ProbabilityMeasure (CadlagPath unitInterval ℝ))
    {c : ℝ} (hc : 0 < c) (lower upper : ℝ) :
    ((ν.map (scalePath c) : ProbabilityMeasure _) : Measure _)
        (rangeInClosedInterval lower upper) =
      (ν : Measure _) (rangeInClosedInterval (lower / c) (upper / c)) := by
  have hm : Measurable (scalePath c) :=
    (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  rw [toMeasure_map, Measure.map_apply hm
    (measurableSet_rangeInClosedInterval lower upper)]
  congr 1
  ext path
  exact mem_rangeInClosedInterval_scalePath_iff hc path

/-- Weak path-law convergence gives lower and upper probability bounds for
corridors whose boundaries change by a convergent positive spatial factor.
The upper bound uses a closed limiting corridor, without assuming its boundary
has zero mass. -/
theorem corridor_probability_bounds_of_tendsto_scale
    (hμ : Tendsto μs l (nhds μ)) (hc : Tendsto scales l (nhds scale))
    (hscale : 0 < scale)
    (lower upper : ℝ) :
    (μ : Measure _) (rangeInOpenInterval (lower / scale) (upper / scale)) ≤
        l.liminf (fun i => (μs i : Measure _)
          (rangeInOpenInterval (lower / scales i) (upper / scales i))) ∧
      l.limsup (fun i => (μs i : Measure _)
          (rangeInOpenInterval (lower / scales i) (upper / scales i))) ≤
        (μ : Measure _) (rangeInClosedInterval (lower / scale) (upper / scale)) := by
  have hscales : ∀ᶠ i in l, 0 < scales i :=
    hc.eventually (eventually_gt_nhds hscale)
  have h := tendsto_scaledPathLaw hμ hc
  have hprob : (fun i => ((μs i).map (scalePath (scales i)) : Measure _)
        (rangeInOpenInterval lower upper)) =ᶠ[l]
      (fun i => (μs i : Measure _)
        (rangeInOpenInterval (lower / scales i) (upper / scales i))) := by
    filter_upwards [hscales] with i hi
    exact scaled_measure_open (μs i) hi lower upper
  constructor
  · have hlo := le_liminf_measure_open_of_tendsto h
      (isOpen_rangeInOpenInterval lower upper)
    rw [scaled_measure_open μ hscale lower upper, liminf_congr hprob] at hlo
    exact hlo
  · have hup := limsup_measure_closed_le_of_tendsto h
      (isClosed_rangeInClosedInterval lower upper)
    rw [scaled_measure_closed μ hscale lower upper] at hup
    apply le_trans _ hup
    rw [← limsup_congr hprob]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with i
    apply measure_mono
    rintro path ⟨δ, hδ, hf⟩ t
    exact ⟨by linarith [(hf t).1], by linarith [(hf t).2]⟩

/-- A limiting corridor with zero mass on its closed-minus-open boundary
has convergent moving-corridor probabilities. -/
theorem tendsto_measure_corridor_of_tendsto_scale
    (hμ : Tendsto μs l (nhds μ)) (hc : Tendsto scales l (nhds scale))
    (hscale : 0 < scale)
    (lower upper : ℝ)
    (hboundary : (μ : Measure _) (rangeInClosedInterval (lower / scale) (upper / scale) \
      rangeInOpenInterval (lower / scale) (upper / scale)) = 0) :
    Tendsto (fun i => (μs i : Measure _)
        (rangeInOpenInterval (lower / scales i) (upper / scales i))) l
      (nhds ((μ : Measure _)
        (rangeInOpenInterval (lower / scale) (upper / scale)))) := by
  have hbounds := corridor_probability_bounds_of_tendsto_scale
    hμ hc hscale lower upper
  have hae : ∀ᵐ path ∂(μ : Measure _),
      path ∈ rangeInClosedInterval (lower / scale) (upper / scale) →
        path ∈ rangeInOpenInterval (lower / scale) (upper / scale) := by
    rw [ae_iff]
    change (μ : Measure _) {path | ¬ (path ∈
      rangeInClosedInterval (lower / scale) (upper / scale) → path ∈
      rangeInOpenInterval (lower / scale) (upper / scale))} = 0
    convert hboundary using 1
    congr 1
    ext path
    simp only [Set.mem_ofPred, Set.mem_sdiff, not_imp]

  exact tendsto_of_le_liminf_of_limsup_le hbounds.1
    (hbounds.2.trans (measure_mono_ae hae))

end MeasureTheory.ProbabilityMeasure

end
