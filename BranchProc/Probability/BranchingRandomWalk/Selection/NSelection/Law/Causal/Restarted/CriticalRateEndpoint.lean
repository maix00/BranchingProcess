/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.SelectedRestart
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.PopulationGrowth
public import BranchProc.Probability.BranchingRandomWalk.Coupling.TerminalEndpoint
public import BranchProc.Analysis.Asymptotics.Power.CriticalRateCapacity
public import BranchProc.Analysis.Asymptotics.Sequence.ContractingIncrement

/-!
# Almost-sure critical-rate endpoint limits

Bastien Mallein, “Branching random walk with selection at critical rate,”
arXiv:1502.07390v3, Theorem 1.1, in the reflected sign convention.
Exact restarted capacities on residue classes, conditional count comparisons,
and geometric iteration give both limits for the same original selected field.
The source (1.1)–(1.3) specialization is
`ae_tendsto_selectedCriticalRate_extrema_of_weightedMarkMoment`;
the spinal-weight tail version weakens the reproductive moment.

Research provenance: `LiteratureProofTest/Mallein2019CriticalRate/Endpoint/formalization.yaml`
in BranchingProcessResearch. Human-directed OpenAI Dot assisted the proof
derivation, formalization and mechanical verification under WANG Yiyang’s
direction; the source theorem is Mallein’s. No original-author review is asserted.
-/

@[expose] public section

open BranchProc BranchProc.Asymptotics BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical ENNReal Topology
open BranchProc.ProbabilityTheory.RandomWalk BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.Skorokhod.PathClass.StepCorridor
open BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
attribute [local instance] refNatAddressOrder refFinAddressOrder
noncomputable local instance (priority := 2000) : Preorder (RootIndexed.TreeNode ℕ ℕ) := refNatAddressOrder.toPreorder
noncomputable local instance (priority := 2000) (N : ℕ) : Preorder (RootIndexed.TreeNode (Fin N) ℕ) := (refFinAddressOrder N).toPreorder


theorem measure_selectedCapacitySublevelCount_critical_restart
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (b : ℝ) (d m H : ℕ) (hd : 0 < d) (hm : 0 < m) (hH : H ≤ d*m)
    (z : ℝ) (E : Set ℕ) (hE : MeasurableSet E) :
    let C := criticalRateCapacity b
    let D := fun k : ℕ => ⌊Real.exp (((d*m:ℕ):ℝ)^(1/3:ℝ) *
      shiftedCubicProfile b (1/(d:ℝ))
        (Set.projIcc 0 1 zero_le_one ((k:ℝ)/((d*m:ℕ):ℝ))))⌋₊
    (RootIndexed.stepFieldLaw (Root:=Fin (C m)) μ)
      ((selectedCapacitySublevelCount (fun k=>C (m+k)) Finset.univ (fun _=>0) H z) ⁻¹' E) =
    (RootIndexed.stepFieldLaw (Root:=ℕ) μ)
      ((selectedCapacitySublevelCount D (Finset.range (D 0)) (fun _=>0) H z) ⁻¹' E) := by
  dsimp only
  let C := criticalRateCapacity b
  let D := fun k : ℕ => ⌊Real.exp (((d*m:ℕ):ℝ)^(1/3:ℝ) *
    shiftedCubicProfile b (1/(d:ℝ))
      (Set.projIcc 0 1 zero_le_one ((k:ℝ)/((d*m:ℕ):ℝ))))⌋₊
  have hh (k : ℕ) (hk : k ≤ H) : C (m+k) = D k :=
    criticalRateCapacity_eq_shiftedProfile b d m k hd hm (hk.trans hH)
  have he : C m = D 0 := by simpa using hh 0 (Nat.zero_le _)
  change _ = (RootIndexed.stepFieldLaw (Root:=ℕ) μ)
      ((selectedCapacitySublevelCount D (Finset.range (D 0)) (fun _=>0) H z) ⁻¹' E)
  rw [← he]
  exact measure_selectedCapacitySublevelCount_fin_range μ (fun k=>C (m+k)) D H (C m) hh z E hE

/-- Summability transfers along an eventual probability comparison, even if the
two events live on different probability spaces. -/
theorem tsum_measure_ne_top_of_eventually_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (A : ℕ → Set Ω) (B : ℕ → Set Ω')
    (hB : (∑' n, Q (B n)) ≠ ∞)
    (h : ∀ᶠ n in atTop, P (A n) ≤ Q (B n)) :
    (∑' n, P (A n)) ≠ ∞ := by
  have hb := ENNReal.summable_toReal hB
  have ha : Summable (fun n => P.real (A n)) := by
    apply hb.of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hn
  convert ha.tsum_ofReal_ne_top using 1
  congr 1
  ext n
  exact (ofReal_measureReal (μ := P) (s := A n)).symm

set_option maxHeartbeats 3000000 in
theorem ae_eventually_critical_restart_count_control
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (b : ℝ) (d : ℕ) (hd : 0 < d) (H : ℕ → ℕ) (hH : ∀ n, H n ≤ n)
    (x₁ x₂ x₃ x₄ : ℕ → ℝ)
    (hfull : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id m ω).card = criticalRateCapacity b m)
    (hB : let C := criticalRateCapacity b
      let D := fun (m k : ℕ) => ⌊Real.exp (((d*m:ℕ):ℝ)^(1/3:ℝ) *
        shiftedCubicProfile b (1/(d:ℝ))
          (Set.projIcc 0 1 zero_le_one ((k:ℝ)/((d*m:ℕ):ℝ))))⌋₊
      (∑' m : ℕ, (RootIndexed.stepFieldLaw (Root:=ℕ) μ) {ω |
        let count := fun z => selectedCapacitySublevelCount (D m) (Finset.range (D m 0))
            (fun _=>0) (H (d*m)) z ω
        1 ≤ count (x₁ m) ∨ C (m+H (d*m)) ≤ count (x₂ m) ∨
          count (x₃ m) < 1 ∨ count (x₄ m) < C (m+H (d*m))}) ≠ ∞) :
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop,
      let C := criticalRateCapacity b
      let I := selectedSubtreeInitialPosition (fun _=>0) id
        (selectedRestartRoots C {0} (fun _=>0) m) ω
      let count := fun z => selectedCapacitySublevelCount C {0} (fun _=>0) (m+H (d*m)) z ω
      count (vectorMinimum I+x₁ m) = 0 ∧
        count (vectorMinimum I+x₂ m) < C (m+H (d*m)) ∧
        1 ≤ count (vectorMaximum I+x₃ m) ∧
        C (m+H (d*m)) ≤ count (vectorMaximum I+x₄ m) := by
  let P := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let C := criticalRateCapacity b
  let D := fun (m k : ℕ) => ⌊Real.exp (((d*m:ℕ):ℝ)^(1/3:ℝ) *
        shiftedCubicProfile b (1/(d:ℝ))
          (Set.projIcc 0 1 zero_le_one ((k:ℝ)/((d*m:ℕ):ℝ))))⌋₊
  let T := fun m : ℕ => m+H (d*m)
  let I := fun m => selectedSubtreeInitialPosition (fun _=>0) id
        (selectedRestartRoots C {0} (fun _=>0) m)
  let F := fun m (ω : StepField ℕ ℕ ℝ) =>
    (selectedPopulationTotalizedWithCapacity C {0} (fun _ => 0) id id m ω).card = C m
  let count := fun m z ω => selectedCapacitySublevelCount C {0} (fun _=>0) (T m) z ω
  let ref := fun m z ω => selectedCapacitySublevelCount (D m) (Finset.range (D m 0))
      (fun _=>0) (H (d*m)) z ω
  let A₁ := fun m => {ω | F m ω ∧ 1 ≤ count m (vectorMinimum (I m ω)+x₁ m) ω}
  let A₂ := fun m => {ω | F m ω ∧ C (T m) ≤ count m (vectorMinimum (I m ω)+x₂ m) ω}
  let A₃ := fun m => {ω | F m ω ∧ count m (vectorMaximum (I m ω)+x₃ m) ω < 1}
  let A₄ := fun m => {ω | F m ω ∧ count m (vectorMaximum (I m ω)+x₄ m) ω < C (T m)}
  let B := fun m => {ω | 1 ≤ ref m (x₁ m) ω ∨ C (T m) ≤ ref m (x₂ m) ω ∨
     ref m (x₃ m) ω < 1 ∨ ref m (x₄ m) ω < C (T m)}
  have hB' : (∑' m, P (B m)) ≠ ∞ := hB
  have compareGe (m : ℕ) (hm : 0 < m) (r : ℕ) (z : ℝ) :
      P {ω | F m ω ∧ r ≤ count m (vectorMinimum (I m ω)+z) ω} ≤
        P {ω | r ≤ ref m z ω} := by
    have h := measure_selectedRestart_count_ge_le μ hb C {0} (fun _=>0)
      m (H (d*m)) r z vectorMinimum (measurable_vectorMinimum _) vectorMinimum_le
    change _ ≤ _
    refine h.trans ?_
    have he := measure_selectedCapacitySublevelCount_critical_restart μ b d m (H (d*m)) hd hm (hH _) z (Set.Ici r) measurableSet_Ici
    exact he.le
  have compareLt (m : ℕ) (hm : 0 < m) (r : ℕ) (z : ℝ) :
      P {ω | F m ω ∧ count m (vectorMaximum (I m ω)+z) ω < r} ≤
        P {ω | ref m z ω < r} := by
    have h := measure_selectedRestart_count_lt_le μ hb C {0} (fun _=>0)
      m (H (d*m)) r z vectorMaximum (measurable_vectorMaximum _) le_vectorMaximum
    refine h.trans ?_
    have he := measure_selectedCapacitySublevelCount_critical_restart μ b d m (H (d*m)) hd hm (hH _) z (Set.Iio r) measurableSet_Iio
    exact he.le
  have hA₁ : (∑' m, P (A₁ m)) ≠ ∞ := by
    apply tsum_measure_ne_top_of_eventually_le P P A₁ B hB'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (compareGe m hm 1 (x₁ m)).trans (measure_mono fun ω h => Or.inl h)
  have hA₂ : (∑' m, P (A₂ m)) ≠ ∞ := by
    apply tsum_measure_ne_top_of_eventually_le P P A₂ B hB'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (compareGe m hm (C (T m)) (x₂ m)).trans (measure_mono fun ω h => Or.inr (Or.inl h))
  have hA₃ : (∑' m, P (A₃ m)) ≠ ∞ := by
    apply tsum_measure_ne_top_of_eventually_le P P A₃ B hB'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (compareLt m hm 1 (x₃ m)).trans (measure_mono fun ω h => Or.inr (Or.inr (Or.inl h)))
  have hA₄ : (∑' m, P (A₄ m)) ≠ ∞ := by
    apply tsum_measure_ne_top_of_eventually_le P P A₄ B hB'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (compareLt m hm (C (T m)) (x₄ m)).trans (measure_mono fun ω h => Or.inr (Or.inr (Or.inr h)))
  filter_upwards [ae_eventually_notMem hA₁,ae_eventually_notMem hA₂,
    ae_eventually_notMem hA₃,ae_eventually_notMem hA₄,hfull] with ω h1 h2 h3 h4 hf
  filter_upwards [h1,h2,h3,h4,hf] with m h1 h2 h3 h4 hf
  have hh1 : ¬ 1 ≤ count m (vectorMinimum (I m ω)+x₁ m) ω := fun h => h1 ⟨hf,h⟩
  have hh2 : ¬ C (T m) ≤ count m (vectorMinimum (I m ω)+x₂ m) ω := fun h => h2 ⟨hf,h⟩
  have hh3 : ¬ count m (vectorMaximum (I m ω)+x₃ m) ω < 1 := fun h => h3 ⟨hf,h⟩
  have hh4 : ¬ count m (vectorMaximum (I m ω)+x₄ m) ω < C (T m) := fun h => h4 ⟨hf,h⟩
  change count m (vectorMinimum (I m ω)+x₁ m) ω = 0 ∧
    count m (vectorMinimum (I m ω)+x₂ m) ω < C (T m) ∧
    1 ≤ count m (vectorMaximum (I m ω)+x₃ m) ω ∧
    C (T m) ≤ count m (vectorMaximum (I m ω)+x₄ m) ω
  exact ⟨by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Summable four-sided endpoint failures on the exact restarted capacity. -/
theorem ae_eventually_critical_restart_residue_counts
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (b : ℝ) (hbpos : 0 < b)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (d j : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hfull : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id m ω).card = criticalRateCapacity b m) :
    let C := criticalRateCapacity b
    let g := -b*(1/(d:ℝ))^(1/3:ℝ) +
      (3*Real.pi^2/(2*b^2)*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ))*
        (1-(1/(d:ℝ))^(1/3:ℝ))
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop,
      let a := ((d*m:ℕ):ℝ)^(1/3:ℝ)
      let I := selectedSubtreeInitialPosition (fun _=>0) id
        (selectedRestartRoots C {0} (fun _=>0) m) ω
      let count := fun z => selectedCapacitySublevelCount C {0} (fun _=>0) (d*m+j) z ω
      count (vectorMinimum I+a*(g-δ)) = 0 ∧
        count (vectorMinimum I+a*(g+b-δ)) < C (d*m+j) ∧
        1 ≤ count (vectorMaximum I+a*(g+δ)) ∧
        C (d*m+j) ≤ count (vectorMaximum I+a*(g+b+δ)) := by
  dsimp only
  let C := criticalRateCapacity b
  let Q := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let σ2 := ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ
  let H := restartHorizon d j
  let ε := 1/(d:ℝ)
  have hd0 : 0 < d := by omega
  have hdR : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by dsimp [ε]; exact (div_lt_one (by positivity)).2 (by linarith)
  let v : unitInterval := ⟨1-ε,sub_nonneg.mpr hε1.le,by linarith⟩
  let h := shiftedCubicProfile b ε
  let g := -b*ε^(1/3:ℝ) + (3*Real.pi^2/(2*b^2)*σ2)*(1-ε^(1/3:ℝ))
  let s := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let cap := fun n k : ℕ => ⌊Real.exp (s n*h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  have hv : 0 < (v:ℝ) := by dsimp [v]; linarith
  have hH : ∀ n, H n ≤ n := restartHorizon_le d j
  have hvlim : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 (v:ℝ)) :=
    tendsto_restartHorizon_ratio d j hd0
  have hpos := shiftedCubicProfile_pos b ε hbpos hε
  have hbound : ∀ c > (0:ℝ), ∀ᶠ n in atTop, ∀ i < H n,
      s n*(h (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-
        h (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c :=
    fun c hc => eventually_shiftedCubicProfile_horizon_slope b ε c hbpos hε hc H hH
  have hw : h v = b := by
    change b*((1-ε+ε)^(1/3:ℝ)) = b
    rw [sub_add_cancel,Real.one_rpow,mul_one]
  have hg : -h 0 + (Real.pi^2/2*σ2) *
      (∫ s in (0:ℝ)..(v:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) = g := by
    rw [integral_shiftedCubicProfile_invSq_to b ε hbpos hε v]
    change -(b*((0+ε)^(1/3:ℝ))) + (Real.pi^2/2*σ2) *
      ((3/b^2)*((1-ε+ε)^(1/3:ℝ)-ε^(1/3:ℝ))) = g
    rw [zero_add,sub_add_cancel,Real.one_rpow]
    dsimp [g]
    ring
  let roots := fun n : ℕ => Finset.range (cap n 0)
  let S := fun n (ω : StepField ℕ ℕ ℝ) => selectedPopulationTotalizedWithCapacity (cap n) (roots n)
        (fun _=>0) id id (H n) ω
  let cnt := fun n z ω => selectedCapacitySublevelCount (cap n) (roots n) (fun _=>0) (H n) z ω
  let B := fun n => {ω | 0 < cnt n (s n*(g-δ)) ω ∨ cap n (H n) ≤ cnt n (s n*(g+b-δ)) ω ∨
      cnt n (s n*(g+δ)) ω < 1 ∨ (S n ω).card < cap n (H n) ∨
        cnt n (s n*(g+b+δ)) ω < (S n ω).card}
  have hroots (n : ℕ) : roots n = Finset.range ⌊Real.exp (s n*h 0)⌋₊ := by
    have hp : Set.projIcc (0:ℝ) 1 zero_le_one ((0:ℝ)/n) = (0:unitInterval) := by
      apply Subtype.ext
      simp
    simp [roots,cap]
  have hB : (∑' n, Q (B n)) ≠ ∞ := by
    have ht := tsum_measure_selected_proportional_endpoint_control_failure_ne_top
      μ hb hcenter hvar hEscape h hpos hlf hne hsuper H v hv hH hvlim hbound δ hδ htail
    dsimp only at ht
    rw [hg,hw] at ht
    convert ht using 1
    congr 1
    funext n
    congr 1
    ext ω
    simp only [B,cnt,S,selectedCapacitySublevelCount]
    rw [hroots]
    simp only [Set.mem_ofPred_eq, or_assoc]
    rfl
  have hsub : (∑' m : ℕ, Q (B (d*m))) ≠ ∞ :=
    ne_top_of_le_ne_top hB (tsum_comp_le_tsum_of_injective (fun x y h => Nat.eq_of_mul_eq_mul_left hd0 h) (fun n => Q (B n)))
  let x₁ := fun m => s (d*m)*(g-δ)
  let x₂ := fun m => s (d*m)*(g+b-δ)
  let x₃ := fun m => s (d*m)*(g+δ)
  let x₄ := fun m => s (d*m)*(g+b+δ)
  have hA : (∑' m : ℕ, Q {ω |
      1 ≤ cnt (d*m) (x₁ m) ω ∨ C (m+H (d*m)) ≤ cnt (d*m) (x₂ m) ω ∨
      cnt (d*m) (x₃ m) ω < 1 ∨ cnt (d*m) (x₄ m) ω < C (m+H (d*m))}) ≠ ∞ := by
    apply tsum_measure_ne_top_of_eventually_le Q Q _ (fun m => B (d*m)) hsub
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hcap : C (m+H (d*m)) = cap (d*m) (H (d*m)) :=
      criticalRateCapacity_eq_shiftedProfile b d m _ hd0 hm (hH _)
    apply measure_mono
    intro ω hω
    change _ at hω
    rw [hcap] at hω
    change 0 < cnt (d*m) (x₁ m) ω ∨ cap (d*m) (H (d*m)) ≤ cnt (d*m) (x₂ m) ω ∨
      cnt (d*m) (x₃ m) ω < 1 ∨ (S (d*m) ω).card < cap (d*m) (H (d*m)) ∨
      cnt (d*m) (x₄ m) ω < (S (d*m) ω).card
    rcases hω with h1|h2|h3|h4
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · by_cases hcard : (S (d*m) ω).card < cap (d*m) (H (d*m))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hcard)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h4.trans_le (Nat.le_of_not_gt hcard)))))
  have ht := ae_eventually_critical_restart_count_control μ hb b d hd0 H hH x₁ x₂ x₃ x₄ hfull hA
  filter_upwards [ht] with ω hω
  filter_upwards [hω,eventually_ge_atTop j] with m hm hj
  have he : m+H (d*m) = d*m+j := by
    dsimp [H]
    rw [restartHorizon_eq_on_multiples d j m hd0 hj]
    have hmd : m ≤ d*m := Nat.le_mul_of_pos_left _ hd0
    omega
  dsimp only at hm
  rw [he] at hm
  exact hm

noncomputable def selectedCriticalMinimum (b : ℝ) (ω : StepField ℕ ℕ ℝ) (n : ℕ) : ℝ :=
  let S := selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0} (fun _=>0) id id n ω
  let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position (fun _=>0) id ω p.1 p.2
  if hs : S.Nonempty then S.inf' hs v else 0

noncomputable def selectedCriticalMaximum (b : ℝ) (ω : StepField ℕ ℕ ℝ) (n : ℕ) : ℝ :=
  let S := selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0} (fun _=>0) id id n ω
  let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position (fun _=>0) id ω p.1 p.2
  if hs : S.Nonempty then S.sup' hs v else 0

theorem extrema_bounds_of_shifted_sublevel_counts {α : Type*} [DecidableEq α] (S : Finset α)
    (v : α → ℝ) (l u z₁ z₂ z₃ z₄ : ℝ) (hs : S.Nonempty)
    (h₁ : (S.filter fun p => v p ≤ l+z₁).card = 0)
    (h₂ : (S.filter fun p => v p ≤ l+z₂).card < S.card)
    (h₃ : 1 ≤ (S.filter fun p => v p ≤ u+z₃).card)
    (h₄ : S.card ≤ (S.filter fun p => v p ≤ u+z₄).card) :
    z₁ ≤ S.inf' hs v-l ∧ z₂ ≤ S.sup' hs v-l ∧
    S.inf' hs v-u ≤ z₃ ∧ S.sup' hs v-u ≤ z₄ := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h₃)
  obtain ⟨hpS,hpv⟩ := Finset.mem_filter.mp hp
  refine ⟨?_,?_,?_,?_⟩
  · have h : l+z₁ ≤ S.inf' hs v := by
      apply Finset.le_inf'
      intro q hq
      by_contra! hb
      have hqf : q ∈ S.filter (fun p => v p ≤ l+z₁) := Finset.mem_filter.mpr ⟨hq,hb.le⟩
      have hh := Finset.card_pos.mpr ⟨q,hqf⟩
      omega
    linarith
  · have h' : ¬ ∀ q ∈ S, v q ≤ l+z₂ := by
      intro h
      rw [Finset.filter_eq_self.mpr h] at h₂
      exact (lt_irrefl _) h₂
    push Not at h'
    obtain ⟨q,hq,hv⟩ := h'
    have h := hv.le.trans (Finset.le_sup' _ hq)
    linarith
  · have h := (Finset.inf'_le _ hpS).trans hpv
    linarith
  · have h : S.sup' hs v ≤ u+z₄ := by
      apply Finset.sup'_le
      exact Finset.card_filter_eq_iff.mp (le_antisymm (Finset.card_filter_le _ _) h₄)
    linarith

set_option maxHeartbeats 3000000 in
theorem ae_eventually_critical_restart_residue_increments
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (b : ℝ) (hbpos : 0 < b)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (d j : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hfull : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id m ω).card = criticalRateCapacity b m) :
    let g := -b*(1/(d:ℝ))^(1/3:ℝ) +
      (3*Real.pi^2/(2*b^2)*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ))*
        (1-(1/(d:ℝ))^(1/3:ℝ))
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop,
      let a := ((d*m:ℕ):ℝ)^(1/3:ℝ)
      let L := selectedCriticalMinimum b ω
      let R := selectedCriticalMaximum b ω
      a*(g-δ) ≤ L (d*m+j)-L m ∧
        a*(g+b-δ) ≤ R (d*m+j)-L m ∧
        L (d*m+j)-R m ≤ a*(g+δ) ∧
        R (d*m+j)-R m ≤ a*(g+b+δ) := by
  dsimp only
  have ht := ae_eventually_critical_restart_residue_counts μ hb hcenter hvar hEscape b hbpos hlf hne hsuper htail d j hd δ hδ hfull
  let C := criticalRateCapacity b
  have hT : Tendsto (fun m : ℕ => d*m+j) atTop atTop := by
    apply tendsto_atTop_mono (f:=id) (g:=fun m => d*m+j) _ tendsto_id
    intro m
    dsimp
    have hh := Nat.le_mul_of_pos_left m (show 0 < d by omega)
    omega
  filter_upwards [ht,hfull] with ω hω hf
  filter_upwards [hω,hf,hT.eventually hf] with m hm hfm hfn
  dsimp only at hm ⊢
  let T := d*m+j
  let S := fun n => selectedPopulationTotalizedWithCapacity C {0} (fun _=>0) id id n ω
  let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position (fun _=>0) id ω p.1 p.2
  let I := selectedSubtreeInitialPosition (fun _=>0) id (selectedRestartRoots C {0} (fun _=>0) m) ω
  obtain ⟨hs,hl,hu⟩ := restartVector_extrema C {0} (fun _=>0) m ω hfm
    (criticalRateCapacity_pos b hbpos.le m)
  have hsT : (S T).Nonempty := Finset.card_pos.mp (hfn.symm ▸ criticalRateCapacity_pos b hbpos.le T)
  have hmL : vectorMinimum I = selectedCriticalMinimum b ω m := by
    rw [show selectedCriticalMinimum b ω m = (S m).inf' hs v by simp [selectedCriticalMinimum,S,hs,C,v]]
    exact hl
  have hmR : vectorMaximum I = selectedCriticalMaximum b ω m := by
    rw [show selectedCriticalMaximum b ω m = (S m).sup' hs v by simp [selectedCriticalMaximum,S,hs,C,v]]
    exact hu
  rw [← hmL,← hmR]
  have hTmin : selectedCriticalMinimum b ω T = (S T).inf' hsT v := by
    simp [selectedCriticalMinimum,S,hsT,C,v]
  have hTmax : selectedCriticalMaximum b ω T = (S T).sup' hsT v := by
    simp [selectedCriticalMaximum,S,hsT,C,v]
  rw [hTmin,hTmax]
  obtain ⟨h1,h2,h3,h4⟩ := hm
  rw [← hfn] at h2 h4
  exact extrema_bounds_of_shifted_sublevel_counts (S T) v _ _ _ _ _ _ hsT h1 h2 h3 h4

set_option maxHeartbeats 3000000 in
theorem ae_eventually_critical_restart_increments
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (b : ℝ) (hbpos : 0 < b)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0))
    (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hfull : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ m in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id m ω).card = criticalRateCapacity b m) :
    let g := -b*(1/(d:ℝ))^(1/3:ℝ) +
      (3*Real.pi^2/(2*b^2)*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ))*
        (1-(1/(d:ℝ))^(1/3:ℝ))
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      let L := selectedCriticalMinimum b ω
      let R := selectedCriticalMaximum b ω
      (g-δ)*a ≤ L n-L (n/d) ∧
        (g+b-δ)*a ≤ R n-L (n/d) ∧
        L n-R (n/d) ≤ (g+δ)*a ∧
        R n-R (n/d) ≤ (g+b+δ)*a := by
  dsimp only
  let Q := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let g := -b*(1/(d:ℝ))^(1/3:ℝ) +
      (3*Real.pi^2/(2*b^2)*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ))*
        (1-(1/(d:ℝ))^(1/3:ℝ))
  let s := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let E := fun (ω : StepField ℕ ℕ ℝ) (j m : ℕ) =>
    s (d*m)*(g-δ/2) ≤ selectedCriticalMinimum b ω (d*m+j)-selectedCriticalMinimum b ω m ∧
    s (d*m)*(g+b-δ/2) ≤ selectedCriticalMaximum b ω (d*m+j)-selectedCriticalMinimum b ω m ∧
    selectedCriticalMinimum b ω (d*m+j)-selectedCriticalMaximum b ω m ≤ s (d*m)*(g+δ/2) ∧
    selectedCriticalMaximum b ω (d*m+j)-selectedCriticalMaximum b ω m ≤ s (d*m)*(g+b+δ/2)
  have hres (j : Fin d) : ∀ᵐ ω ∂Q, ∀ᶠ m in atTop, E ω j m :=
    ae_eventually_critical_restart_residue_increments μ hb hcenter hvar hEscape b hbpos hlf hne hsuper htail
      d j hd (δ/2) (by positivity) hfull
  have hres' : ∀ᵐ ω ∂Q, ∀ j : Fin d, ∀ᶠ m in atTop, E ω j m := ae_all_iff.mpr hres
  have hd0 : 0 < d := by omega
  have hdv : Tendsto (fun n : ℕ => n/d) atTop atTop := Nat.tendsto_div_const_atTop hd0.ne'
  have hratio := tendsto_cubicRoot_multiple_div_index_ratio d hd0
  have bounds : ∀ᶠ n in atTop,
      g-δ ≤ (g-δ/2)*(s (d*(n/d))/s n) ∧
      g+b-δ ≤ (g+b-δ/2)*(s (d*(n/d))/s n) ∧
      (g+δ/2)*(s (d*(n/d))/s n) ≤ g+δ ∧
      (g+b+δ/2)*(s (d*(n/d))/s n) ≤ g+b+δ := by
    have h1 := hratio.const_mul (g-δ/2)
    have h2 := hratio.const_mul (g+b-δ/2)
    have h3 := hratio.const_mul (g+δ/2)
    have h4 := hratio.const_mul (g+b+δ/2)
    simp only [mul_one] at h1 h2 h3 h4
    filter_upwards [h1.eventually (Ioi_mem_nhds (show g-δ < g-δ/2 by linarith)),
      h2.eventually (Ioi_mem_nhds (show g+b-δ < g+b-δ/2 by linarith)),
      h3.eventually_lt_const (show g+δ/2 < g+δ by linarith),
      h4.eventually_lt_const (show g+b+δ/2 < g+b+δ by linarith)] with n h1 h2 h3 h4
    exact ⟨h1.le,h2.le,h3.le,h4.le⟩
  filter_upwards [hres'] with ω hω
  have hall : ∀ᶠ m in atTop, ∀ j : Fin d, E ω j m := Filter.eventually_all.mpr hω
  filter_upwards [hdv.eventually hall,bounds,eventually_gt_atTop (0:ℕ)] with n hn hB hn0
  let j : Fin d := ⟨n%d,Nat.mod_lt _ hd0⟩
  have hj := hn j
  have he : d*(n/d)+(j:ℕ)=n := by dsimp [j]; exact Nat.div_add_mod n d
  dsimp [E] at hj
  rw [he] at hj
  have hsp : 0 < s n := by dsimp [s]; positivity
  have hmul (x : ℝ) : (x*(s (d*(n/d))/s n))*s n = s (d*(n/d))*x := by
    rw [mul_assoc,div_mul_cancel₀ _ hsp.ne',mul_comm]
  obtain ⟨h1,h2,h3,h4⟩ := hB
  have b1 := mul_le_mul_of_nonneg_right h1 hsp.le
  have b2 := mul_le_mul_of_nonneg_right h2 hsp.le
  have b3 := mul_le_mul_of_nonneg_right h3 hsp.le
  have b4 := mul_le_mul_of_nonneg_right h4 hsp.le
  rw [hmul] at b1 b2 b3 b4
  exact ⟨b1.trans hj.1,b2.trans hj.2.1,hj.2.2.1.trans b3,hj.2.2.2.trans b4⟩


set_option maxHeartbeats 4000000 in
/-- Mallein's critical-rate one-root selected process has both almost-sure cubic
endpoint limits in the original field, under the spinal tail condition. -/
theorem ae_tendsto_selectedCriticalRate_extrema
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^2)/8))
    (b : ℝ) (hbpos : 0 < b)
    (hlf : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let K := (3*Real.pi^2/(2*b^2))*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      (∀ᶠ n in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id n ω).card = criticalRateCapacity b n) ∧
      Tendsto (fun n : ℕ => selectedCriticalMinimum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 K) ∧
      Tendsto (fun n : ℕ => selectedCriticalMaximum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 (K+b)) := by
  dsimp only
  let Q := RootIndexed.stepFieldLaw (Root:=ℕ) μ
  let K := (3*Real.pi^2/(2*b^2))*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let ρ := fun d : ℕ => (1/((d+2:ℕ):ℝ))^(1/3:ℝ)
  let c := fun d : ℕ => -b*ρ d+K*(1-ρ d)
  let m := fun d n : ℕ => n/(d+2)
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  let E := fun (ω : StepField ℕ ℕ ℝ) (d : ℕ) (ε : ℝ) (n : ℕ) =>
    (c d-ε)*a n ≤ selectedCriticalMinimum b ω n-selectedCriticalMinimum b ω (m d n) ∧
    (c d+b-ε)*a n ≤ selectedCriticalMaximum b ω n-selectedCriticalMinimum b ω (m d n) ∧
    selectedCriticalMinimum b ω n-selectedCriticalMaximum b ω (m d n) ≤ (c d+ε)*a n ∧
    selectedCriticalMaximum b ω n-selectedCriticalMaximum b ω (m d n) ≤ (c d+b+ε)*a n
  have hfull := ae_eventually_selectedPopulation_criticalRate_capacity μ b hbpos hlf hne hsuper
  have hdk (d k : ℕ) : ∀ᵐ ω ∂Q, ∀ᶠ n : ℕ in atTop, E ω d (δ k) n :=
    ae_eventually_critical_restart_increments μ hb hcenter hvar hEscape b hbpos hlf hne hsuper htail
      (d+2) (by omega) (δ k) (by dsimp [δ]; positivity) hfull
  have hall : ∀ᵐ ω ∂Q, ∀ d k : ℕ, ∀ᶠ n : ℕ in atTop, E ω d (δ k) n :=
    ae_all_iff.mpr (fun d => ae_all_iff.mpr (hdk d))
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have hh : Tendsto (fun d : ℕ => 1/((d+2:ℕ):ℝ)) atTop (𝓝 0) := by
      convert h using 1
      funext d
      simp [Nat.cast_add, add_assoc]
      ring
    have hr := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp hh
    rw [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] at hr
    exact hr
  have hc : Tendsto c atTop (𝓝 K) := by
    have h := (hρ.const_mul (-b)).add ((tendsto_const_nhds (x:=(1:ℝ)).sub hρ).const_mul K)
    simpa [c] using h
  have hm (d : ℕ) : Tendsto (m d) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have hdown (d : ℕ) : ∀ᶠ n in atTop, m d n < n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact Nat.div_lt_self hn (by omega)
  have hratio (d : ℕ) : Tendsto (fun n => a (m d n)/a n) atTop (𝓝 (ρ d)) :=
    tendsto_cubicRoot_div_index_ratio (d+2) (by omega)
  filter_upwards [hfull,hall] with ω hfull' hω
  refine ⟨hfull',?_⟩
  apply tendsto_endpoints_of_contracting_restarts (selectedCriticalMinimum b ω) (selectedCriticalMaximum b ω)
    a m ρ c K b ha hρ hc hm hdown hratio
  intro d ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  have hk' : δ k < ε := hk
  filter_upwards [hω d k] with n hn
  change E ω d ε n
  dsimp [E] at hn ⊢
  have hn0 : 0 ≤ a n := by dsimp [a]; positivity
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith : c d-ε ≤ c d-δ k) hn0).trans hn.1
  · exact (mul_le_mul_of_nonneg_right (by linarith : c d+b-ε ≤ c d+b-δ k) hn0).trans hn.2.1
  · exact hn.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith : c d+δ k ≤ c d+ε) hn0)
  · exact hn.2.2.2.trans (mul_le_mul_of_nonneg_right (by linarith : c d+b+δ k ≤ c d+b+ε) hn0)


theorem ae_tendsto_selectedCriticalRate_extrema_gaussian
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (b : ℝ) (hbpos : 0 < b)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (htail : ∀ δ > (0:ℝ), Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    let K := (3*Real.pi^2/(2*b^2))*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      (∀ᶠ n in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id n ω).card = criticalRateCapacity b n) ∧
      Tendsto (fun n : ℕ => selectedCriticalMinimum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 K) ∧
      Tendsto (fun n : ℕ => selectedCriticalMaximum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 (K+b)) := by
  let L : BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ℕ ℝ := ⟨μ,inferInstance⟩
  have hsuper' : L.IsSupercritical := by
    change 1 < L.expectedChildCount
    rw [BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.expectedChildCount,
      BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.childCountLaw_toMeasure,
      lintegral_map (by fun_prop) Step.childCount_measurable]
    exact hsuper
  have hvar : 0 < ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ :=
    spine_secondMoment_pos_of_normalized_supercritical L hb hsuper' ⟨hcenter,rfl⟩ hsq
  obtain ⟨Q,B,hB,_,_⟩ := BranchProc.ProbabilityTheory.exists_brownianReal
  let : IsProbabilityMeasure (Q : Measure (ℕ → CadlagPath unitInterval ℝ)) := Q.property
  obtain ⟨rate,hEscape,hc,_⟩ :=
    BranchProc.ProbabilityTheory.Process.Brownian.SmallDeviation.Range.exists_brownian_pathLaw_escapeRate_eq_neg_pi_sq_div_eight hB
  rw [hc] at hEscape
  exact ae_tendsto_selectedCriticalRate_extrema μ hb hcenter hvar hEscape b hbpos
    hb.ae_isLeftLocallyFinite hne hsuper htail

theorem ae_tendsto_selectedCriticalRate_extrema_of_spinalWeightTail
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (b : ℝ) (hbpos : 0 < b)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (htail : HasSpinalWeightTail realPotential μ) :
    let K := (3*Real.pi^2/(2*b^2))*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      (∀ᶠ n in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id n ω).card = criticalRateCapacity b n) ∧
      Tendsto (fun n : ℕ => selectedCriticalMinimum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 K) ∧
      Tendsto (fun n : ℕ => selectedCriticalMaximum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 (K+b)) := by
  exact ae_tendsto_selectedCriticalRate_extrema_gaussian μ hb hcenter hsq b hbpos hne hsuper
    (fun δ hδ => htail.tendsto_cubic_marked_tail realPotential μ hb δ hδ)

/-- Mallein, arXiv:1502.07390v3, Theorem 1.1, with the source (1.1)–(1.3)
assumptions, reflected spatial sign and eventual exact capacity. -/
theorem ae_tendsto_selectedCriticalRate_extrema_of_weightedMarkMoment
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (b : ℝ) (hbpos : 0 < b)
    (hne : μ nonemptySupport = 1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hmark : (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
       ENNReal.ofReal ((relativeSpinalWeight realPotential (ξ,i))^2) ∂μ) < ∞) :
    let K := (3*Real.pi^2/(2*b^2))*(∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ)
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      (∀ᶠ n in atTop, (selectedPopulationTotalizedWithCapacity (criticalRateCapacity b)
      {0} (fun _ => 0) id id n ω).card = criticalRateCapacity b n) ∧
      Tendsto (fun n : ℕ => selectedCriticalMinimum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 K) ∧
      Tendsto (fun n : ℕ => selectedCriticalMaximum b ω n/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 (K+b)) := by
  let : IsProbabilityMeasure (tiltedMarkedPotentialLaw realPotential (-1) μ (relativeSpinalWeight realPotential)) :=
    tiltedMarkedPotentialLaw_isProbability realPotential μ hb (relativeSpinalWeight_measurable realPotential)
  have hsqMark := (integrable_relative_mark_sq_iff_weighted_family_integral realPotential μ).2 hmark
  exact ae_tendsto_selectedCriticalRate_extrema_gaussian μ hb hcenter hsq b hbpos hne hsuper
    (fun δ hδ => Spine.tendsto_cubic_mark_tail_of_secondMoment _ hsqMark δ hδ)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
