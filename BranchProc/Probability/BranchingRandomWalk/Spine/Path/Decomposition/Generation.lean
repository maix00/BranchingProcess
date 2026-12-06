/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Basic
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths

namespace BranchProc

/-!
# Actual generation observables of ancestral paths

## Public declarations

- `weightedPathGenerationTerm` and `pathGenerationTerm` are the weighted and
  unweighted contributions of one address, restricted to surviving paths of
  length $n$.
- `weightedPathGenerationTerm_eq_reciprocal_mul_pathGenerationTerm` gives
  $\widehat Z_{n,u}=e^{-V(u)}Z_{n,u}$ for each address contribution.
- `weightedPathGeneration` and `pathGeneration` sum those terms over all
  addresses.
- `pathGeneration_eq_tsum_fin` enumerates the same count by finite addresses:
  `Zₙ(F,x)=∑_(z:Fin n→ι) 1_survive(z) F(Hₙ(z))`.
- `weightedPathGenerationTerm_measurable` and
  `pathGenerationTerm_measurable` prove measurability of one-address terms
  for measurable $F$; `weightedPathGeneration_measurable` and
  `pathGeneration_measurable` prove it for the generation sums.
- `weightedPathGeneration_joint_measurable` and
  `pathGeneration_joint_measurable` give joint measurability in the initial
  position and branching field.
- `weightedPathGeneration_last` and `pathGeneration_last` identify the last
  coordinate of each contributing history with the endpoint at generation
  $n$.
- `pathGeneration_eq_weightedPathGeneration` recovers the unweighted count
  by multiplying each weighted term by its reciprocal endpoint factor.

The sums range over all addresses and use the same realization event as the
endpoint observables. Empty generations contribute zero.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.Classical

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open ProbabilityTheory.RandomWalk

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

noncomputable def weightedPathGenerationTerm
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ENNReal) (x : ℝ)
    (u : TreeNode ι) :
    Combinatorics.Branching.StepField ι X → ENNReal :=
  {ω | u.length = n ∧ surviveAlong ω [] u}.indicator fun ω =>
    ENNReal.ofReal (Real.exp (-pathPotential φ ω u)) *
      F (pathHistory φ n x ω u)

noncomputable def pathGenerationTerm
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ENNReal) (x : ℝ)
    (u : TreeNode ι) :
    Combinatorics.Branching.StepField ι X → ENNReal :=
  {ω | u.length = n ∧ surviveAlong ω [] u}.indicator fun ω =>
    F (pathHistory φ n x ω u)

/-- The weighted generation term is the unweighted path term multiplied by
the reciprocal endpoint potential. Both terms use the same survival event. -/
theorem weightedPathGenerationTerm_eq_reciprocal_mul_pathGenerationTerm
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ENNReal)
    (x : ℝ) (u : TreeNode ι) (ω : Combinatorics.Branching.StepField ι X) :
    weightedPathGenerationTerm φ n F x u ω =
      ENNReal.ofReal (Real.exp (-pathPotential φ ω u)) *
        pathGenerationTerm φ n F x u ω := by
  by_cases hu : u.length = n
  · by_cases hs : surviveAlong ω [] u
    · simp [weightedPathGenerationTerm, pathGenerationTerm, hu, hs]
    · simp [weightedPathGenerationTerm, pathGenerationTerm, hu, hs]
  · simp [weightedPathGenerationTerm, pathGenerationTerm, hu]

noncomputable def weightedPathGeneration
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) : ENNReal :=
  ∑' u : TreeNode ι, weightedPathGenerationTerm φ n F x u ω

noncomputable def pathGeneration
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) : ENNReal :=
  ∑' u : TreeNode ι, pathGenerationTerm φ n F x u ω

/-- Enumerate actual generation paths by finite child-label vectors, using
Mathlib's list/finite-tuple equivalence. The surviving address test is retained. -/
theorem pathGeneration_eq_tsum_fin {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ENNReal)
    (x : ℝ) (field : Combinatorics.Branching.StepField ι X) :
    pathGeneration φ n F x field =
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F (pathHistory φ n x field (List.ofFn z)) else 0 := by
  classical
  unfold pathGeneration
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ k, Fin k → ι,
    pathGenerationTerm φ n F x (List.ofFn p.2) field) = _
  rw [tsum_sigma', tsum_eq_single n]
  · apply tsum_congr
    intro z
    simp [pathGenerationTerm, Set.indicator]
  · intro k hk
    simp [pathGenerationTerm, hk]

theorem weightedPathGenerationTerm_measurable
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F)
    (x : ℝ) (u : TreeNode ι) :
    Measurable (weightedPathGenerationTerm φ n F x u) := by
  have hp := pathPotential_measurable φ [] u
  apply (hp.neg.exp.ennreal_ofReal.mul
    (hF.comp (pathHistory_measurable φ n x u))).indicator
  by_cases hu : u.length = n
  · simpa [hu] using measurableSet_surviveAlong (X := X) [] u
  · simp [hu]

theorem pathGenerationTerm_measurable
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F)
    (x : ℝ) (u : TreeNode ι) :
    Measurable (pathGenerationTerm φ n F x u) := by
  apply (hF.comp (pathHistory_measurable φ n x u)).indicator
  by_cases hu : u.length = n
  · simpa [hu] using measurableSet_surviveAlong (X := X) [] u
  · simp [hu]

theorem weightedPathGeneration_measurable
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : ℝ) :
    Measurable (weightedPathGeneration (ι := ι) φ n F x) :=
  Measurable.tsum fun u => weightedPathGenerationTerm_measurable φ n hF x u

theorem pathGeneration_measurable
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : ℝ) :
    Measurable (pathGeneration (ι := ι) φ n F x) :=
  Measurable.tsum fun u => pathGenerationTerm_measurable φ n hF x u

theorem weightedPathGeneration_joint_measurable
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F) :
    Measurable (fun p : ℝ × Combinatorics.Branching.StepField ι X =>
      weightedPathGeneration φ n F p.1 p.2) := by
  apply Measurable.tsum
  intro u
  have hp : Measurable (fun p : ℝ × Combinatorics.Branching.StepField ι X =>
      pathPotential φ p.2 u) :=
    (pathPotential_measurable φ [] u).comp measurable_snd
  have hevent : MeasurableSet
      {p : ℝ × Combinatorics.Branching.StepField ι X |
        u.length = n ∧ surviveAlong p.2 [] u} := by
    by_cases hu : u.length = n
    · convert (measurableSet_surviveAlong (X := X) [] u).preimage
          (measurable_snd : Measurable
            (Prod.snd : ℝ × Combinatorics.Branching.StepField ι X → _)) using 1
      simp [hu]
    · simp [hu]
  exact (hp.neg.exp.ennreal_ofReal.mul
    (hF.comp ((pathHistory_joint_measurable φ n u).comp
      (measurable_fst.prodMk measurable_snd)))).indicator hevent

theorem pathGeneration_joint_measurable
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F) :
    Measurable (fun p : ℝ × Combinatorics.Branching.StepField ι X =>
      pathGeneration φ n F p.1 p.2) := by
  apply Measurable.tsum
  intro u
  have hevent : MeasurableSet
      {p : ℝ × Combinatorics.Branching.StepField ι X |
        u.length = n ∧ surviveAlong p.2 [] u} := by
    by_cases hu : u.length = n
    · convert (measurableSet_surviveAlong (X := X) [] u).preimage
          (measurable_snd : Measurable
            (Prod.snd : ℝ × Combinatorics.Branching.StepField ι X → _)) using 1
      simp [hu]
    · simp [hu]
  exact (hF.comp ((pathHistory_joint_measurable φ n u).comp
    (measurable_fst.prodMk measurable_snd))).indicator hevent

@[simp] theorem weightedPathGeneration_zero
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (F : (Fin 1 → ℝ) → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) :
    weightedPathGeneration φ 0 F x ω = F (fun _ => x) := by
  classical
  rw [weightedPathGeneration, tsum_eq_single ([] : TreeNode ι)]
  · rw [weightedPathGenerationTerm, Set.indicator_of_mem]
    · simp only [pathPotential_nil, neg_zero,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
      congr 1
      funext k
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact pathHistory_zero φ 0 x ω []
    · exact ⟨rfl, surviveAlong_nil ω []⟩
  · intro u hu
    simp [weightedPathGenerationTerm, Set.indicator, hu,
      List.length_eq_zero_iff]

@[simp] theorem pathGeneration_zero
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (F : (Fin 1 → ℝ) → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) :
    pathGeneration φ 0 F x ω = F (fun _ => x) := by
  classical
  rw [pathGeneration, tsum_eq_single ([] : TreeNode ι)]
  · rw [pathGenerationTerm, Set.indicator_of_mem]
    · congr 1
      funext k
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact pathHistory_zero φ 0 x ω []
    · exact ⟨rfl, surviveAlong_nil ω []⟩
  · intro u hu
    simp [pathGenerationTerm, Set.indicator, hu,
      List.length_eq_zero_iff]

/-- Endpoint observables are path observables tested at the last coordinate. -/
theorem weightedPathGeneration_last
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (f : ℝ → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) :
    weightedPathGeneration φ n
        (fun path => f (path ⟨n, Nat.lt_succ_self n⟩)) x ω =
      weightedGenerationEndpoint φ n f x ω := by
  apply tsum_congr
  intro u
  by_cases hu : u.length = n
  · by_cases hs : surviveAlong ω [] u
    · simp [weightedPathGenerationTerm, weightedGenerationTerm, hu, hs,
        pathHistory_last]
    · simp [weightedPathGenerationTerm, weightedGenerationTerm, hu, hs]
  · simp [weightedPathGenerationTerm, weightedGenerationTerm, hu]

theorem pathGeneration_last
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (f : ℝ → ENNReal) (x : ℝ)
    (ω : Combinatorics.Branching.StepField ι X) :
    pathGeneration φ n
        (fun path => f (path ⟨n, Nat.lt_succ_self n⟩)) x ω =
      generationEndpoint φ n f x ω := by
  apply tsum_congr
  intro u
  by_cases hu : u.length = n
  · by_cases hs : surviveAlong ω [] u
    · simp [pathGenerationTerm, generationTerm, hu, hs, pathHistory_last]
    · simp [pathGenerationTerm, generationTerm, hu, hs]
  · simp [pathGenerationTerm, generationTerm, hu]

/-- The unweighted path sum is the weighted path sum after multiplying the
test by the reciprocal endpoint weight. -/
theorem pathGeneration_eq_weightedPathGeneration
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ENNReal)
    (x : ℝ) (ω : Combinatorics.Branching.StepField ι X) :
    pathGeneration φ n F x ω =
      weightedPathGeneration φ n
        (fun history => ENNReal.ofReal
          (Real.exp (history ⟨n, Nat.lt_succ_self n⟩ - x)) * F history)
        x ω := by
  apply tsum_congr
  intro u
  by_cases hu : u.length = n
  · by_cases hs : surviveAlong ω [] u
    · rw [pathGenerationTerm, weightedPathGenerationTerm,
        Set.indicator_of_mem, Set.indicator_of_mem]
      rotate_left
      · exact ⟨hu, hs⟩
      · exact ⟨hu, hs⟩
      rw [pathHistory_last φ n x ω u hu]
      rw [show x + pathPotential φ ω u - x = pathPotential φ ω u by ring]
      rw [← mul_assoc, ← ENNReal.ofReal_mul
        (le_of_lt (Real.exp_pos (-pathPotential φ ω u))), ← Real.exp_add]
      simp
    · simp [pathGenerationTerm, weightedPathGenerationTerm, hu, hs]
  · simp [pathGenerationTerm, weightedPathGenerationTerm, hu]

/-- On the state tree with additive potential update, the marked path count
equals `pathGeneration`: the state recursion is the position history, and the
finite-tuple reindexing is `pathGeneration_eq_tsum_fin`. -/
theorem markedPathCount_stateTree_eq_pathGeneration
    {ι X M : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (d : ℝ)
    (field : Combinatorics.Branching.StepField ι X)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (mark : Combinatorics.Branching.Step ι ℝ × ι → M) :
    ProbabilityTheory.BranchingProcess.State.markedPathCount d mark n
        (fun (history, _) => F history)
        (Combinatorics.Branching.stateTree (fun y (ξ : X) => y + φ ξ) d field) =
      pathGeneration φ n F d field := by
  rw [pathGeneration_eq_tsum_fin]
  rw [ProbabilityTheory.BranchingProcess.State.markedPathCount_stateTree]
  apply tsum_congr
  intro z
  by_cases hs : Combinatorics.Branching.surviveAlong field [] (List.ofFn z)
  · simp only [hs, ite_true]
    congr 1
    funext j
    exact stateAlong_additive_eq_pathHistory φ n d field (List.ofFn z) j
  · simp only [hs, ite_false]

end ProbabilityTheory.BranchingRandomWalk.Spine
