/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.ConvergenceInDistribution.ContinuousMap.FiniteDimensional
public import BranchProc.Probability.Process.Brownian.PathLaw.ContinuousModification
import BranchProc.Topology.Order.NNReal.Rational
import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap

namespace BranchProc

/-!
# Laws of continuous Brownian paths

## Public declarations

- `BranchProc.ProbabilityTheory.brownianPathScaling`: the path transformation
  $f(t)\mapsto c^{-1/2}f(ct)$ for $c\ge 0$.
- `BranchProc.ProbabilityTheory.measurable_brownianPathScaling`: this map is measurable.
- `BranchProc.ProbabilityTheory.IsBrownianReal.measure_continuousPathMap_eq`:
  any two measurable continuous versions of the same Brownian process law
  have equal image measures on $C([0,\infty),\mathbb R)$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.measure_continuousPathMap_scale_eq`:
  for $c>0$, pushing the continuous Brownian path law forward by
  $f(t)\mapsto c^{-1/2}f(ct)$ leaves that law invariant.

The proof identifies finite-dimensional distributions on nonnegative
rational times, a countable dense subset. This path-law uniqueness is used
to formalize the Brownian scaling invariance cited by Erwin Bolthausen in
Lemma 2.2 of *On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Ann. Probab. 4(3) (1976), 480--485,
DOI 10.1214/aop/1176996098. Bolthausen cites Paul Lévy, *Processus
Stochastique et Mouvement Brownien* (Gauthier-Villars, Paris, 1945), p. 246,
for that invariance.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.ProbabilityTheory.BrownianReal
open scoped _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

private lemma continuousPath_standardBorel :
    StandardBorelSpace C(ℝ≥0, ℝ) := by infer_instance

/-- Apply the Brownian time and amplitude scaling to a continuous path. -/
noncomputable def brownianPathScaling (c : ℝ≥0) :
    C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun f =>
  ⟨fun t => (√c)⁻¹ * f (c * t), by fun_prop⟩

/-- Brownian scaling is measurable on continuous path space. -/
theorem measurable_brownianPathScaling (c : ℝ≥0) :
    Measurable (brownianPathScaling c) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact measurable_const.mul (ContinuousMap.measurable_eval (c * t))

/-- Continuous versions of Brownian processes have the same path law. The
finite-dimensional laws agree at every finite family of nonnegative rational
times, which form a dense subset of the time axis. -/
theorem IsBrownianReal.measure_continuousPathMap_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (hBmeasurable : ∀ t, Measurable (B t))
    (hCmeasurable : ∀ t, Measurable (C t)) :
    P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable) =
      P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hC) hCmeasurable) := by
  classical
  have : IsProbabilityMeasure P :=
    (hB.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  let := continuousPath_standardBorel
  apply ContinuousMap.measure_eq_of_map_finiteEvaluation_eq_of_denseRange
    (fun q : ℚ≥0 => (q : ℝ≥0)) NNRat.denseRange_cast_nnreal
  intro I
  let : Fintype I := Fintype.ofFinite I
  let time : ℚ≥0 ↪ ℝ≥0 :=
    ⟨(fun q : ℚ≥0 => (q : ℝ≥0)), NNRat.cast_injective⟩
  let J := I.map time
  let e : I ≃ J := I.equivMap time
  let reindex : (J → ℝ) → (I → ℝ) := fun x i => x (e i)
  let eval : C(ℝ≥0, ℝ) → (I → ℝ) :=
    ContinuousMap.finiteEvaluation (fun q : I => (q : ℝ≥0))
  have hreindex : Measurable reindex := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply (e i)
  have hlawB : HasLaw (fun ω => reindex (J.restrict (B · ω)))
      ((projectiveFamily J).map reindex) P := by
    exact (hasLaw_map hreindex.aemeasurable).comp
      (hB.toIsPreBrownianReal.hasLaw J)
  have hlawC : HasLaw (fun ω => reindex (J.restrict (C · ω)))
      ((projectiveFamily J).map reindex) P := by
    exact (hasLaw_map hreindex.aemeasurable).comp
      (hC.toIsPreBrownianReal.hasLaw J)
  have haeB : eval ∘ BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable =ᵐ[P]
      fun ω => reindex (J.restrict (B · ω)) := by
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hBmeasurable]
      with ω hω
    funext i
    change (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB)) hBmeasurable ω
        ((i : ℝ≥0)) = B ((e i : J) : ℝ≥0) ω
    rw [hω]
    rfl
  have haeC : eval ∘ BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hC) hCmeasurable =ᵐ[P]
      fun ω => reindex (J.restrict (C · ω)) := by
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hC) hCmeasurable]
      with ω hω
    funext i
    change (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hC)) hCmeasurable ω
        ((i : ℝ≥0)) = C ((e i : J) : ℝ≥0) ω
    rw [hω]
    rfl
  have hEvalB := hlawB.congr haeB
  have hEvalC := hlawC.congr haeC
  have hmapB :
      (P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable)).map eval =
        (projectiveFamily J).map reindex := by
    rw [Measure.map_map]
    · exact hEvalB.map_eq
    · exact (ContinuousMap.continuous_finiteEvaluation
        (fun q : I => (q : ℝ≥0))).measurable
    · exact BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable
  have hmapC :
      (P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hC) hCmeasurable)).map eval =
        (projectiveFamily J).map reindex := by
    rw [Measure.map_map]
    · exact hEvalC.map_eq
    · exact (ContinuousMap.continuous_finiteEvaluation
        (fun q : I => (q : ℝ≥0))).measurable
    · exact BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hC) hCmeasurable
  simpa [eval] using hmapB.trans hmapC.symm

/-- Brownian path measure is invariant under the scaling cited by
Paul Lévy, *Processus Stochastique et Mouvement Brownien* (1945), p. 246,
published by Gauthier-Villars, Paris, and used by Erwin Bolthausen in
Lemma 2.2 of *On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*. -/
theorem IsBrownianReal.measure_continuousPathMap_scale_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ t, Measurable (B t))
    {c : ℝ≥0} (hc : c ≠ 0) :
    P.map (brownianPathScaling c ∘ BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable) =
      P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable) := by
  let Bc : ℝ≥0 → Ω → ℝ := fun t ω => (√c)⁻¹ * B (c * t) ω
  have hBc : IsBrownianReal Bc P := hB.smul hc
  have hBcmeasurable (t : ℝ≥0) : Measurable (Bc t) :=
    measurable_const.mul (hBmeasurable (c * t))
  have hpathEq :
      brownianPathScaling c ∘ BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable =ᵐ[P]
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hBc)) hBcmeasurable := by
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hBmeasurable,
      BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hBc) hBcmeasurable] with ω hω hωc
    ext t
    change (√c)⁻¹ * BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω (c * t) =
      BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hBc) hBcmeasurable ω t
    rw [hω (c * t), hωc t]
  calc
    P.map (brownianPathScaling c ∘ BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable) =
        P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hBc) hBcmeasurable) := Measure.map_congr hpathEq
    _ = P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable) :=
      BranchProc.ProbabilityTheory.IsBrownianReal.measure_continuousPathMap_eq (hB := hBc) hB hBcmeasurable hBmeasurable

end ProbabilityTheory

end
