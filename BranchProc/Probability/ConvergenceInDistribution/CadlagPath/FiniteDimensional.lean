/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.CadlagPath.FiniteDimensional.Dense
public import BranchProc.Probability.ConvergenceInDistribution.Mapping
public import BranchProc.Topology.Cadlag.Skorokhod.Evaluation.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Endpoint

namespace BranchProc

/-!
# Weak convergence of càdlàg path laws from finite grids

Tightness and convergence of finite-dimensional laws identify weak limits in
Skorokhod path space. The underlying dense-coordinate measure-uniqueness
results are in `MeasureTheory.Measure.CadlagPath.FiniteDimensional.Dense`.

## Public declarations

- `BranchProc.ProbabilityTheory.CadlagPath.ProbabilityMeasure.exists_tendsto_subseq_of_tight`:
  every tight sequence $(\mu_n)$ of probability laws on
  $D([0,1],\mathbb R)$ has a strictly increasing $n_k$ and a probability law
  $\mu_0$ with $\mu_{n_k}\Rightarrow\mu_0$.
- `BranchProc.ProbabilityTheory.CadlagPath.ProbabilityMeasure.tendsto_of_tight_of_finiteGridEvaluation`:
  if $(\mu_i)$ is tight and $\mu_i\circ e_\pi^{-1}\Rightarrow
  \mu_0\circ e_\pi^{-1}$ for every finite increasing grid $\pi$ beginning
  at $0$, then $\mu_i\Rightarrow\mu_0$ on Skorokhod path space.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.MeasureTheory.CadlagPath
open _root_.BranchProc.Skorokhod
open scoped _root_.Topology

namespace ProbabilityTheory.CadlagPath
open _root_.ProbabilityTheory

/-- Every tight sequence of probability measures on the càdlàg path space
has a weakly convergent subsequence. This is the existence half of the
Prokhorov argument; unlike the finite-grid identification theorem below, it
does not require a preselected candidate limit law. -/
theorem ProbabilityMeasure.exists_tendsto_subseq_of_tight
    [FirstCountableTopology (ProbabilityMeasure (CadlagPath unitInterval ℝ))]
    (μ : ℕ → ProbabilityMeasure (CadlagPath unitInterval ℝ))
    (htight : IsTightMeasureSet
      {((μ n : ProbabilityMeasure (CadlagPath unitInterval ℝ)) :
        Measure (CadlagPath unitInterval ℝ)) | n}) :
    ∃ (sub : ℕ → ℕ) (μ₀ : ProbabilityMeasure (CadlagPath unitInterval ℝ)),
      StrictMono sub ∧ Tendsto (fun n => μ (sub n)) atTop (nhds μ₀) := by
  have hcompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using htight)
  obtain ⟨μ₀, hμ₀mem, sub, hsubStrict, hμsub⟩ :=
    hcompact.isSeqCompact fun n => subset_closure (Set.mem_range_self n)
  exact ⟨sub, μ₀, hsubStrict, hμsub⟩

set_option maxHeartbeats 1000000 in
/-- Tightness and convergence of every finite real-time grid imply weak
convergence of càdlàg path laws. For each weak cluster law, Fubini supplies a
dense family of almost-sure continuity times; finite-grid convergence
identifies the coordinate laws there, and dense-coordinate uniqueness
identifies the path law. -/
theorem ProbabilityMeasure.tendsto_of_tight_of_finiteGridEvaluation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [FirstCountableTopology (ProbabilityMeasure (CadlagPath unitInterval ℝ))]
    (μ : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ))
    (μ₀ : ProbabilityMeasure (CadlagPath unitInterval ℝ))
    (htight : IsTightMeasureSet
      {((μ i : ProbabilityMeasure (CadlagPath unitInterval ℝ)) :
        Measure (CadlagPath unitInterval ℝ)) | i})
    (hfinite : ∀ (blocks : ℕ) (grid : Fin (blocks + 1) → unitInterval),
      StrictMono grid → grid 0 = ⊥ →
        Tendsto (fun i => (μ i).map (denseEvaluation grid)) l
          (nhds (μ₀.map (denseEvaluation grid)))) :
    Tendsto μ l (nhds μ₀) := by
  have hcompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using htight)
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨μ', hμ'mem, sub, hsubStrict, hμsub⟩ :=
    hcompact.isSeqCompact fun k => subset_closure (Set.mem_range_self (ns k))
  have hsubAtTop : Tendsto sub atTop atTop := hsubStrict.tendsto_atTop

  let good : Set unitInterval := {t | ∀ᵐ path ∂(μ' : Measure (CadlagPath unitInterval ℝ)),
    ContinuousAt (fun s : unitInterval => path s) t}
  let candidate : Set unitInterval := good ∪ ({⊥, ⊤} : Set unitInterval)
  have hgoodDense : Dense good := dense_ae_continuityTimes_of_cadlag
    (μ' : Measure (CadlagPath unitInterval ℝ))
  have hcandidateDense : Dense candidate := hgoodDense.mono (by
    intro t ht
    exact Or.inl ht)
  obtain ⟨T, hTsub, hTcount, hTdense, hbot, htop⟩ :=
    hcandidateDense.exists_countable_dense_subset_bot_top
  let Index := T
  let time : Index → unitInterval := Subtype.val
  let : Countable Index := hTcount
  have htimeStrict : StrictMono time := by
    intro i j hij
    exact hij
  have htimeMono : Monotone time := htimeStrict.monotone
  have htimeDense : DenseRange time := hTdense.denseRange_val
  have htopRange : (⊤ : unitInterval) ∈ Set.range time :=
    ⟨⟨⊤, htop ⊤ isTop_top (by simp [candidate])⟩, rfl⟩
  have htimeEvaluationContinuous (i : Index) :
      ∀ᵐ path ∂(μ' : Measure (CadlagPath unitInterval ℝ)),
        ContinuousAt (fun p : CadlagPath unitInterval ℝ => p (time i)) path := by
    have hi := hTsub i.property
    rcases hi with hiGood | hiEnd
    · filter_upwards [hiGood] with path hpath
      exact continuousAt_apply_of_continuousAt path (time i) hpath
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hiEnd
      rcases hiEnd with hiBot | hiTop
      · filter_upwards [] with path
        simpa [time, hiBot] using
          (continuous_apply_bot.continuousAt :
            ContinuousAt (fun p : CadlagPath unitInterval ℝ => p ⊥) path)
      · filter_upwards [] with path
        simpa [time, hiTop] using
          (continuous_apply_top.continuousAt :
            ContinuousAt (fun p : CadlagPath unitInterval ℝ => p ⊤) path)

  have hgridMapEq (blocks : ℕ) (grid : Fin (blocks + 1) → unitInterval)
      (hgrid : StrictMono grid) (hstart : grid 0 = ⊥)
      (hvalues : ∀ j, grid j = ⊥ ∨ grid j ∈ Set.range time) :
      (μ' : Measure (CadlagPath unitInterval ℝ)).map (denseEvaluation grid) =
        (μ₀ : Measure (CadlagPath unitInterval ℝ)).map (denseEvaluation grid) := by
    have hcoordinate (j : Fin (blocks + 1)) :
        ∀ᵐ path ∂(μ' : Measure (CadlagPath unitInterval ℝ)),
          ContinuousAt (fun p : CadlagPath unitInterval ℝ => p (grid j)) path := by
      rcases hvalues j with hbot | ⟨i, hi⟩
      · rw [hbot]
        exact Filter.Eventually.of_forall fun path => continuous_apply_bot.continuousAt
      · filter_upwards [htimeEvaluationContinuous i] with path hcontinuous
        simpa only [hi] using hcontinuous
    have hall : ∀ᵐ path ∂(μ' : Measure (CadlagPath unitInterval ℝ)),
        ∀ j : Fin (blocks + 1),
          ContinuousAt (fun p : CadlagPath unitInterval ℝ => p (grid j)) path :=
      ae_all_iff.mpr hcoordinate
    have hcontinuous : ∀ᵐ path ∂(μ' : Measure (CadlagPath unitInterval ℝ)),
        ContinuousAt (denseEvaluation grid) path := by
      filter_upwards [hall] with path hpath
      change ContinuousAt (fun p : CadlagPath unitInterval ℝ =>
        fun j : Fin (blocks + 1) => p (grid j)) path
      exact continuousAt_pi.2 hpath
    have hfromCluster := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuousAt_ae
      hμsub (measurable_denseEvaluation grid) hcontinuous
    have hfromFinite := (hfinite blocks grid hgrid hstart).comp
      (hns.comp hsubAtTop)
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique hfromCluster hfromFinite)

  have hfiniteDense (I : Finset Index) :
      (μ' : Measure (CadlagPath unitInterval ℝ)).map
          (denseEvaluation (fun i : I => time i.1)) =
        (μ₀ : Measure (CadlagPath unitInterval ℝ)).map
          (denseEvaluation (fun i : I => time i.1)) :=
    measure_map_finiteEvaluation_eq_of_gridEvaluation_eq time
      (μ' : Measure (CadlagPath unitInterval ℝ)) (μ₀ : Measure _)
      htimeStrict hgridMapEq I
  have hμ'eq : μ' = μ₀ := by
    apply Subtype.ext
    apply measure_eq_of_map_finiteDenseEvaluation_eq time htimeDense
      htimeMono htopRange (μ' : Measure (CadlagPath unitInterval ℝ))
      (μ₀ : Measure (CadlagPath unitInterval ℝ)) hfiniteDense
  exact ⟨sub, by simpa [hμ'eq, Function.comp_def] using hμsub⟩


end ProbabilityTheory.CadlagPath

end
