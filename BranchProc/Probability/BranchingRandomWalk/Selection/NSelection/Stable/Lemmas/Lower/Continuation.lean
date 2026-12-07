/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.Growth
import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Continuation

/-!
# Ordinary survival followed by fresh bounded growth

## Internal proof declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.hasSurvivingGrowth`
  names the same actual prefix/descendant event.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.measurableSet_hasSurvivingGrowth`
  proves its measurability for a measurable finite selector.

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.exists_survival_growth_probability`:
  raw nonempty supercritical offspring give a bounded selected subfamily S
  and p,gamma>0. At q=floor(gamma log N), survival to m below the weaker
  line times p is a lower bound for an actual surviving root with more than
  N selected descendants, all growth generations strictly below the target
  line, provided the already explicit vertical budget holds.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18. The root is selected from generation-m
information, and its original-law subtree is independent of that information.
This is the actual ordinary-tree survival/growth product, not an independence
assumption on overlapping trials. Capacity coupling and restart are separate.
-/
section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The original surviving prefix and its genuine bounded descendants. -/
def hasSurvivingGrowth {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (S : Step.FiniteSelection ℕ E) (m q N : ℕ) (ν ε : ℝ) : Set (StepField ℕ E) :=
  {ω | ∃ u : TreeNode ℕ, u.length=m ∧ surviveAlong ω [] u ∧
    (∀ j : Fin (m+1), pathHistory φ m 0 ω u j ≤ (1+ε)*ν*j) ∧
    N < (Selection.Stepwise.population S q (subtreeStepField u ω)).card ∧
    ∀ j ≤ q, ∀ v ∈ Selection.Stepwise.population S j (subtreeStepField u ω),
      surviveAlong ω [] (u++v) ∧ pathPotential φ ω (u++v) < (1+2*ε)*ν*(m+j)}

lemma measurableSet_hasSurvivingGrowth {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (S : Step.FiniteSelection ℕ E) (hS : Measurable S.select)
    (m q N : ℕ) (ν ε : ℝ) : MeasurableSet (hasSurvivingGrowth φ S m q N ν ε) := by
  classical
  have hpop (u : TreeNode ℕ) (j : ℕ) : Measurable
      (fun ω : StepField ℕ E => Selection.Stepwise.population S j (subtreeStepField u ω)) :=
    ((Selection.Stepwise.population_adapted S hS j).mono
      (generationFiltration (M := Step ℕ E) |>.le j) le_rfl).comp (subtreeStepField_measurable u)
  have hfuture (u : TreeNode ℕ) : MeasurableSet {ω : StepField ℕ E |
      ∀ j ≤ q, ∀ v ∈ Selection.Stepwise.population S j (subtreeStepField u ω),
        surviveAlong ω [] (u++v) ∧ pathPotential φ ω (u++v) < (1+2*ε)*ν*(m+j)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j ≤ q
    · simp only [hj,true_implies]
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun v => ?_
      have hmem := ((measurable_finset_mem v).comp (hpop u j)).setOf
      have hgood : MeasurableSet {ω : StepField ℕ E | surviveAlong ω [] (u++v) ∧
          pathPotential φ ω (u++v) < (1+2*ε)*ν*(m+j)} :=
        (measurableSet_surviveAlong [] (u++v)).inter
        (measurableSet_lt (pathPotential_measurable φ [] (u++v)) measurable_const)
      convert hmem.compl.union hgood using 1
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,Function.comp_def,imp_iff_not_or]
    · simp [hj]
  have hroot (u : TreeNode ℕ) : MeasurableSet {ω : StepField ℕ E |
      u.length=m ∧ surviveAlong ω [] u ∧
      (∀ j : Fin (m+1), pathHistory φ m 0 ω u j ≤ (1+ε)*ν*j) ∧
      N < (Selection.Stepwise.population S q (subtreeStepField u ω)).card ∧
      ∀ j ≤ q, ∀ v ∈ Selection.Stepwise.population S j (subtreeStepField u ω),
        surviveAlong ω [] (u++v) ∧ pathPotential φ ω (u++v) < (1+2*ε)*ν*(m+j)} := by
    have hpre : MeasurableSet {ω : StepField ℕ E |
        ∀ j : Fin (m+1), pathHistory φ m 0 ω u j ≤ (1+ε)*ν*j} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        ((measurable_pi_apply j).comp (pathHistory_measurable φ m 0 u)) measurable_const
    have hcard : MeasurableSet {ω : StepField ℕ E |
        N < (Selection.Stepwise.population S q (subtreeStepField u ω)).card} :=
      measurableSet_lt measurable_const
        ((measurable_of_countable (fun f : Finset (TreeNode ℕ) => f.card)).comp (hpop u q))
    exact (MeasurableSet.const (u.length=m)).inter ((measurableSet_surviveAlong [] u).inter
      (hpre.inter (hcard.inter (hfuture u))))
  simpa only [hasSurvivingGrowth,Set.ofPred_exists] using MeasurableSet.iUnion hroot

lemma exists_survival_growth_probability
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hne : μ nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ M : ℕ, ∃ S : Step.FiniteSelection ℕ E, Measurable S.select ∧
      S.IsBoundedBy 2 ∧ ∃ γ p : ℝ, 0 < γ ∧ 0 < p ∧ ∀ᶠ N : ℕ in atTop,
        let q := ⌊γ*Real.log (N : ℝ)⌋₊
        ∀ (m : ℕ) (ν ε : ℝ), 0 < ν → 0 < ε →
          (M : ℝ)*q < ε*ν*m →
          offspringFieldLaw μ (hasPathHistoryIn φ m 0
            {path | ∀ j : Fin (m+1), path j ≤ (1+ε)*ν*j})*ENNReal.ofReal p ≤
            offspringFieldLaw μ (hasSurvivingGrowth φ S m q N ν ε) := by
  classical
  obtain ⟨M,S,hS,hcap,_,hpos,hρ,γ,p,hγ,hp,hgrowth⟩ :=
    Selection.Stepwise.exists_bounded_supercritical_growth φ μ hne hsuper
  refine ⟨M,S,hS,hcap,γ,p,hγ,hp,?_⟩
  filter_upwards [hgrowth] with N hN
  dsimp only
  intro m ν ε hν hε hbudget
  let q := ⌊γ*Real.log (N : ℝ)⌋₊
  let C : Set (Fin (m+1) → ℝ) := {path | ∀ j, path j ≤ (1+ε)*ν*j}
  have hC : MeasurableSet C := by
    have hm : MeasurableSet (⋂ j : Fin (m+1),
        {path : Fin (m+1) → ℝ | path j ≤ (1+ε)*ν*j}) :=
      MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
    simpa only [C,Set.ofPred_forall] using hm
  let A := {ω : StepField ℕ E | N < (Selection.Stepwise.population S q ω).card}
  have hpop : Measurable (Selection.Stepwise.population S q) :=
    (Selection.Stepwise.population_adapted S hS q).mono
      (generationFiltration (M := Step ℕ E) |>.le q) le_rfl
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((measurable_of_countable Finset.card).comp hpop)
  have hprob : ENNReal.ofReal p ≤ offspringFieldLaw μ A := by
    have := ENNReal.ofReal_le_ofReal hN
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using this
  refine (mul_le_mul_of_nonneg_left hprob (by positivity)).trans ?_
  refine (measure_hasPathHistoryIn_mul_subtree_le φ μ m 0 C hC A hA).trans ?_
  apply measure_mono
  rintro ω ⟨u,hu,hs,hc,hg⟩
  refine ⟨u,hu,hs,hc,hg,?_⟩
  intro j hj v hv
  have hvsel := (Selection.Stepwise.mem_population_iff_length_selectedAlong
    S (subtreeStepField u ω) j v).mp hv
  have hvs := Selection.Stepwise.selectedAlong_surviveAlong S (subtreeStepField u ω) [] v hvsel.2
  have hvs' : surviveAlong ω u v := by
    simpa only [subtreeStepField,List.append_nil] using
      (surviveAlong_rebase ω u [] v).mp hvs
  refine ⟨(surviveAlong_append ω [] u v).mpr ⟨hs,by simpa using hvs'⟩,?_⟩
  have hend : pathPotential φ ω u ≤ (1+ε)*ν*m := by
    have he := hc ⟨m,Nat.lt_succ_self m⟩
    simpa only [pathHistory_last φ m 0 ω u hu,zero_add] using he
  have hlocal : pathPotential φ (subtreeStepField u ω) v ≤ (M : ℝ)*j :=
    hpos (subtreeStepField u ω) j v hv
  have hjR : (M : ℝ)*j ≤ (M : ℝ)*q :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (Nat.cast_nonneg _)
  calc
    pathPotential φ ω (u++v) = pathPotential φ ω u+pathPotential φ (subtreeStepField u ω) v :=
      pathPotential_append φ ω u v
    _ ≤ (1+ε)*ν*m+(M : ℝ)*j := add_le_add hend hlocal
    _ ≤ (1+ε)*ν*m+(M : ℝ)*q := by linarith
    _ < (1+ε)*ν*m+ε*ν*m := by linarith
    _ = (1+2*ε)*ν*m := by ring
    _ ≤ (1+2*ε)*ν*(m+j) := by
      apply mul_le_mul_of_nonneg_left
      · exact_mod_cast Nat.le_add_right m j
      · positivity

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower
