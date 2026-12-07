module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter

open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open scoped _root_.ENNReal

private noncomputable def twoLogTwo : Step ℕ ℝ := fun j => if j < 2 then some (Real.log 2) else none
private theorem twoLogTwo_sibling : Step.IsSiblingClosed twoLogTwo := by
  intro i j hij hj
  simp only [twoLogTwo] at *
  split_ifs at hj ⊢ <;> simp_all; omega
private theorem twoLogTwo_super : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂Measure.dirac twoLogTwo := by
  rw [lintegral_dirac]
  have hc : twoLogTwo.childCount = 2 := by
    change (Set.encard {j | survive twoLogTwo j}) = 2
    have he : {j | survive twoLogTwo j} = ↑(Finset.range 2) := by
      ext j; simp [survive,twoLogTwo]
    rw [he]
    exact_mod_cast Finset.card_range 2
  rw [hc]
  norm_num
private theorem twoLogTwo_boundary : HasBoundaryNormalization realPotential (Measure.dirac twoLogTwo) := by
  change (∫⁻ ξ, totalPotentialWeight realPotential (-1) ξ ∂Measure.dirac twoLogTwo) = 1
  rw [lintegral_dirac,totalPotentialWeight_real_neg_one,totalChildWeight]
  rw [tsum_eq_sum (s := Finset.range 2) (fun j hj => by
    have h : ¬ j < 2 := fun h => hj (Finset.mem_range.mpr h)
    simp [realizedChildWeight,survive,twoLogTwo,h])]
  norm_num [Finset.sum_range_succ,realizedChildWeight,survive,value',twoLogTwo,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

-- A normalized supercritical deterministic law. The public bound applies
-- even to arbitrary, unbounded initial spreads, with one common constant.
example : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → ℝ,
    ∀ y : ℝ, 1 ≤ y → ∀ n : ℕ,
    C*(Real.log (N : ℝ)+Real.log y) ≤ (n : ℝ) →
    generationEnvironmentLaw (Measure.dirac twoLogTwo) N {ω | ∃ i j,
      y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i -
        measurableRepairedInfiniteOffspringRun n (x,ω) j} ≤
      ENNReal.ofReal (C*((N : ℝ)*(Real.log (N : ℝ)+Real.log y)/y)^2) := by
  apply exists_infiniteOffspringRun_diameter_tail_bound (Measure.dirac twoLogTwo)
    twoLogTwo_boundary
  · apply (mem_ae_iff_prob_eq_one nonemptySupport_measurable).mp
    rw [ae_dirac_eq]
    exact ⟨0,by norm_num [twoLogTwo,survive]⟩
  · rw [ae_dirac_eq]
    exact twoLogTwo_sibling
  · exact twoLogTwo_super
  · exact integrable_dirac (by simp)

-- The same C works for every deterministic initial cloud, not just a
-- separately restarted or zero-initialized process. No ordering or stable
-- attraction hypothesis is silently required by this interface.
example (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hs : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ)
    (hm : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hi : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → ℝ,
      ∀ y : ℝ, 1 ≤ y → ∀ n : ℕ,
      C*(Real.log (N : ℝ)+Real.log y) ≤ (n : ℝ) →
      generationEnvironmentLaw μ N {ω | ∃ i j,
        y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i -
          measurableRepairedInfiniteOffspringRun n (x,ω) j} ≤
        ENNReal.ofReal (C*((N : ℝ)*(Real.log (N : ℝ)+Real.log y)/y)^2) :=
  exists_infiniteOffspringRun_diameter_tail_bound μ hb hne hs hm hi

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_infiniteOffspringRun_diameter_tail_bound
