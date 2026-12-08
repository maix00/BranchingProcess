/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.Grid.SelectedFamily

/-!
# Surviving prefix families and population lower-tail events

## Public declarations

* `exists_surviving_prefix_extension`: Any surviving descendant to k has a surviving prefix of every j≤k.
* `exists_injective_surviving_prefix_family`: Distinct roots give distinct surviving prefix extensions.
* `raw_path_of_nonzero_markedPayoff`: Nonzero marked payoff entails a genuine surviving raw path with the required support.
* `exists_injective_barrier_prefix_family`: Distinct surviving extensions obey the whole ancestral upper barrier under the terminal margin.
* `exists_barrier_prefix_finset_of_subtree_successes`: The cardinality of the surviving prefix family dominates successful subtrees.
* `measure_barrier_prefix_failure_of_markedCount`: Conditional marked-count failure bound exp(−mq/4) for a prescribed prefix generation.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem exists_surviving_prefix_extension
    {ι E : Type*} [MeasurableSpace E]
    (φ : Potential E) (ω : StepField ι E) (u : TreeNode ι)
    (hu : surviveAlong ω [] u) (k j : ℕ) (hj : j ≤ k) (b : ℝ)
    (h : subtreeStepField u ω ∈ hasPathHistoryIn φ k 0 {y | ∀ i, y i ≤ b}) :
    ∃ v : TreeNode ι, v.length = j ∧ surviveAlong ω [] (u ++ v) ∧
      ∀ i : Fin (j+1), pathPotential φ ω (u ++ v.take i) ≤ pathPotential φ ω u + b := by
  obtain ⟨v,hv,hs,hpath⟩ := h
  refine ⟨v.take j,?_ ,?_,?_⟩
  · simp [List.length_take,hv,Nat.min_eq_left hj]
  · apply (surviveAlong_append ω [] u (v.take j)).mpr
    refine ⟨hu,?_⟩
    simp only [List.nil_append]
    have hpre : surviveAlong (subtreeStepField u ω) [] (v.take j) := by
      apply surviveAlong_prefix (subtreeStepField u ω) _ (v.drop j)
      simpa using hs
    simpa using (surviveAlong_rebase ω u [] (v.take j)).mp hpre
  · intro i
    have hi : (i:ℕ) ≤ j := Nat.le_of_lt_succ i.isLt
    have hik : (i:ℕ) < k+1 := Nat.lt_succ_of_le (hi.trans hj)
    rw [pathPotential_append]
    have hh := hpath (⟨i,hik⟩ : Fin (k+1))
    have hh2 : pathPotential φ (subtreeStepField u ω) ((v.take j).take i) ≤ b := by
      simpa [pathHistory,List.take_take,Nat.min_eq_left hi] using hh
    linarith

theorem exists_injective_surviving_prefix_family
    {Root ι E κ : Type*} [MeasurableSpace E]
    (φ : Potential E) (ω : RootIndexed.StepField Root ι E)
    (roots : κ → Root × TreeNode ι) (hinj : Function.Injective roots)
    (n k j : ℕ) (hj : j ≤ k) (b : ℝ)
    (hdepth : ∀ i, (roots i).2.length = n)
    (hs : ∀ i, surviveAlong (ω (roots i).1) [] (roots i).2)
    (h : ∀ i, RootIndexed.subtreeStepFieldVector roots ω i ∈
      hasPathHistoryIn φ k 0 {y | ∀ r, y r ≤ b}) :
    ∃ v : κ → TreeNode ι,
      (∀ i, (v i).length = j ∧
        surviveAlong (ω (roots i).1) [] ((roots i).2 ++ v i) ∧
        ∀ r : Fin (j+1), pathPotential φ (ω (roots i).1)
          ((roots i).2 ++ (v i).take r) ≤
            pathPotential φ (ω (roots i).1) (roots i).2 + b) ∧
      Function.Injective (fun i => ((roots i).1, (roots i).2 ++ v i)) := by
  classical
  have hex (i : κ) := exists_surviving_prefix_extension φ (ω (roots i).1)
    (roots i).2 (hs i) k j hj b (h i)
  choose v hv using hex
  refine ⟨v,hv,?_⟩
  intro a c he
  apply hinj
  have hr := congrArg Prod.fst he
  have hnode := congrArg (fun p : Root × TreeNode ι => p.2.take n) he
  have htake (i : κ) : ((roots i).2 ++ v i).take n = (roots i).2 := by
    rw [List.take_append_of_le_length (by rw [hdepth i])]
    simp [← hdepth i]
  exact Prod.ext hr (by simpa only [htake] using hnode)

theorem raw_path_of_nonzero_markedPayoff
    {ι E M : Type*} [MeasurableSpace E] (φ : Potential E) (x d : ℝ)
    (mark : Step ι ℝ × ι → M) (defaultChild : ι) (n : ℕ)
    (F : (Fin (n+1) → ℝ) × (Fin n → M) → ℝ≥0∞)
    (H : Set (Fin (n+1) → ℝ)) (hF : ∀ p, F p ≠ 0 → p.1 ∈ H)
    (ω : StepField ι E) (u : TreeNode ι)
    (h : State.markedPathPayoff defaultChild d mark n F u
      (stateTree (fun y e => y+φ e) x ω) ≠ 0) :
    u.length = n ∧ surviveAlong ω [] u ∧ pathHistory φ n x ω u ∈ H := by
  classical
  have hs : u.length=n ∧ survive (stateTree (fun y e => y+φ e) x ω) u := by
    by_contra hn
    exact h (by simp [State.markedPathPayoff,hn])
  have hraw : surviveAlong ω [] u := by
    by_contra hn
    simpa [stateTree,stateAlong?,survive,hn] using hs.2
  refine ⟨hs.1,hraw,?_⟩
  have heq : State.ancestralHistory d n u (stateTree (fun y e => y+φ e) x ω) =
      pathHistory φ n x ω u := by
    funext j
    have hp : surviveAlong ω [] (u.take j) := by
      apply surviveAlong_prefix ω _ (u.drop j)
      simpa using hraw
    simp [State.ancestralHistory,stateTree,stateAlong?,hp,stateAlong_add,pathHistory,pathPotential]
  unfold State.markedPathPayoff at h
  rw [ite_eq_left hs] at h
  rw [← heq]
  exact hF _ h

theorem exists_injective_barrier_prefix_family
    {Root ι E κ : Type*} [MeasurableSpace E]
    (φ : Potential E) (ω : RootIndexed.StepField Root ι E)
    (roots : κ → Root × TreeNode ι) (hinj : Function.Injective roots)
    (n k j : ℕ) (hj : j ≤ k) (b : ℝ) (g : ℕ → ℝ)
    (hdepth : ∀ i, (roots i).2.length = n)
    (hs : ∀ i, surviveAlong (ω (roots i).1) [] (roots i).2)
    (hp : ∀ i (r : Fin (n+1)), pathHistory φ n 0 (ω (roots i).1) (roots i).2 r ≤ g r)
    (hm : ∀ i (r : Fin (j+1)), pathPotential φ (ω (roots i).1) (roots i).2 + b ≤ g (n+r))
    (h : ∀ i, RootIndexed.subtreeStepFieldVector roots ω i ∈
      hasPathHistoryIn φ k 0 {y | ∀ r, y r ≤ b}) :
    ∃ w : κ → Root × TreeNode ι, Function.Injective w ∧
      ∀ i, (w i).1 = (roots i).1 ∧ (w i).2.length = n+j ∧
        surviveAlong (ω (w i).1) [] (w i).2 ∧
        ∀ r : Fin (n+j+1), pathHistory φ (n+j) 0 (ω (w i).1) (w i).2 r ≤ g r := by
  obtain ⟨v,hv,hvi⟩ := exists_injective_surviving_prefix_family φ ω roots hinj n k j hj b hdepth hs h
  refine ⟨fun i => ((roots i).1,(roots i).2++v i),hvi,?_⟩
  intro i
  refine ⟨rfl,by simp [hdepth i,(hv i).1],(hv i).2.1,?_⟩
  intro r
  by_cases hr : (r:ℕ) ≤ n
  · have hru : (r:ℕ) ≤ (roots i).2.length := by simpa [hdepth i] using hr
    have he := hp i (⟨r,Nat.lt_succ_of_le hr⟩ : Fin (n+1))
    simpa only [pathHistory,List.take_append_of_le_length hru] using he
  · let a : Fin (j+1) := ⟨(r:ℕ)-n,by omega⟩
    have hna : n+(a:ℕ) = (r:ℕ) := by dsimp [a]; omega
    have ht : ((roots i).2++v i).take r = (roots i).2 ++ (v i).take a := by
      have hlen : (roots i).2.length ≤ (r:ℕ) := by rw [hdepth i]; omega
      rw [List.take_append,List.take_of_length_le hlen,hdepth i]
    simp only [pathHistory,zero_add,ht]
    exact ((hv i).2.2 a).trans (by simpa only [hna] using hm i a)

theorem exists_barrier_prefix_finset_of_subtree_successes
    {Root ι E : Type*} [MeasurableSpace E]
    (φ : Potential E) (ω : RootIndexed.StepField Root ι E)
    (m : ℕ) (roots : Fin m → Root × TreeNode ι) (hinj : Function.Injective roots)
    (A : Finset Root) (n k j : ℕ) (hj : j ≤ k) (b : ℝ) (g : ℕ → ℝ)
    (hdepth : ∀ i, (roots i).2.length = n)
    (hactive : ∀ i, (roots i).1 ∈ A)
    (hs : ∀ i, surviveAlong (ω (roots i).1) [] (roots i).2)
    (hp : ∀ i (r : Fin (n+1)), pathHistory φ n 0 (ω (roots i).1) (roots i).2 r ≤ g r)
    (hm : ∀ i (r : Fin (j+1)), pathPotential φ (ω (roots i).1) (roots i).2 + b ≤ g (n+r)) :
    let B := hasPathHistoryIn (ι := ι) φ k 0 {y | ∀ r, y r ≤ b}
    ∃ T : Finset (Root × TreeNode ι),
      (∑ i : Fin m, B.indicator (fun _ => (1:ℝ)) (RootIndexed.subtreeStepFieldVector roots ω i)) ≤ T.card ∧
      ∀ p ∈ T, p.1 ∈ A ∧ p.2.length = n+j ∧ surviveAlong (ω p.1) [] p.2 ∧
        ∀ r : Fin (n+j+1), pathHistory φ (n+j) 0 (ω p.1) p.2 r ≤ g r := by
  classical
  dsimp only
  let B := hasPathHistoryIn (ι := ι) φ k 0 {y | ∀ r, y r ≤ b}
  let I : Finset (Fin m) := Finset.univ.filter (fun i => RootIndexed.subtreeStepFieldVector roots ω i ∈ B)
  let R : I → Root × TreeNode ι := fun i => roots i.1
  have hi : Function.Injective R := fun a c he => Subtype.ext (hinj he)
  obtain ⟨w,hwi,hw⟩ := exists_injective_barrier_prefix_family φ ω R hi n k j hj b g
    (fun i => hdepth i) (fun i => hs i) (fun i => hp i) (fun i => hm i)
      (fun i => by exact (Finset.mem_filter.mp i.2).2)
  let T := Finset.univ.map ⟨w,hwi⟩
  refine ⟨T,?_,?_⟩
  · have hcard : T.card = I.card := by simp [T]
    rw [hcard]
    change (∑ i : Fin m, B.indicator (fun _ => (1:ℝ)) (RootIndexed.subtreeStepFieldVector roots ω i)) ≤ (I.card:ℝ)
    have he : (∑ i : Fin m, B.indicator (fun _ => (1:ℝ)) (RootIndexed.subtreeStepFieldVector roots ω i)) =
        ∑ i ∈ I, (1:ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hb : RootIndexed.subtreeStepFieldVector roots ω i ∈ B <;> simp [Set.indicator,hb]
    rw [he]
    simp
  · intro p hp'
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hp'
    exact ⟨(hw i).1 ▸ hactive i, (hw i).2⟩

theorem measure_barrier_prefix_failure_of_markedCount
    {E M : Type*} [MeasurableSpace E] [MeasurableSpace M]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (mark : Step ℕ ℝ × ℕ → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ℕ ℝ => mark (ξ,i)))
    (A : Finset ℕ) (n m k j : ℕ) (hm : 0 < m) (hj : j ≤ k) (b : ℝ) (g : ℕ → ℝ)
    (F : (Fin (n+1) → ℝ) × (Fin n → M) → ℝ≥0∞)
    (hF : Measurable F) (hunit : ∀ p, F p ≤ 1)
    (hsupp : ∀ p, F p ≠ 0 →
      (∀ r : Fin (n+1), p.1 r ≤ g r) ∧
      (∀ r : Fin (j+1), p.1 ⟨n,Nat.lt_succ_self n⟩ + b ≤ g (n+r))) :
    let Ω := RootIndexed.StepField ℕ ℕ E
    let G : Set Ω := {ω | (m:ℝ≥0∞) ≤ ∑ r ∈ A, State.markedPathCount 0 mark n F
      (stateTree (fun y e => y+φ e) 0 (ω r))}
    let B := hasPathHistoryIn (ι := ℕ) φ k 0 {y | ∀ r, y r ≤ b}
    let q := (offspringFieldLaw μ B).toReal
    RootIndexed.stepFieldLaw (Root := ℕ) μ
      (G ∩ {ω | ¬ ∃ T : Finset (ℕ × TreeNode ℕ), (m:ℝ)*q/4 < T.card ∧
        ∀ p ∈ T, p.1 ∈ A ∧ p.2.length = n+j ∧ surviveAlong (ω p.1) [] p.2 ∧
          ∀ r : Fin (n+j+1), pathHistory φ (n+j) 0 (ω p.1) p.2 r ≤ g r}) ≤
      RootIndexed.stepFieldLaw (Root := ℕ) μ G *
        ENNReal.ofReal (Real.exp (-((m:ℝ)*q/4))) := by
  classical
  dsimp only
  let B := hasPathHistoryIn (ι := ℕ) φ k 0 {y | ∀ r, y r ≤ b}
  have hB : MeasurableSet B := by
    apply measurableSet_hasPathHistoryIn
    rw [show {y : Fin (k+1) → ℝ | ∀ r, y r ≤ b} = ⋂ r : Fin (k+1), {y | y r ≤ b} by ext y; simp]
    exact MeasurableSet.iInter fun r : Fin (k+1) => measurableSet_le (measurable_pi_apply (X := fun _ : Fin (k+1) => ℝ) r) measurable_const
  obtain ⟨chosen,hinj,hdepth,hchosen,hconc⟩ :=
    exists_markedPath_family_with_subtree_concentration μ (fun (y:ℝ) e => y+φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd)) 0 0
      mark hmark A n m hm F hF hunit B hB
  refine le_trans (measure_mono ?_) hconc
  intro ω hω
  refine ⟨hω.1,?_⟩
  have good := hchosen ω hω.1
  have raw (i : Fin m) := raw_path_of_nonzero_markedPayoff φ 0 0 mark 0 n F
    {p | (∀ r : Fin (n+1), p r ≤ g r) ∧
      (∀ r : Fin (j+1), p ⟨n,Nat.lt_succ_self n⟩ + b ≤ g (n+r))}
      hsupp (ω (chosen ω i).1) (chosen ω i).2 (good i).2
  have hmargin (i : Fin m) (r : Fin (j+1)) :
      pathPotential φ (ω (chosen ω i).1) (chosen ω i).2 + b ≤ g (n+r) := by
    have h := (raw i).2.2.2 r
    rw [pathHistory_last φ n 0 _ _ (raw i).1,zero_add] at h
    exact h
  obtain ⟨T,hcard,hT⟩ := exists_barrier_prefix_finset_of_subtree_successes φ ω
    m (chosen ω) (hinj ω) A n k j hj b g (hdepth ω) (fun i => (good i).1)
    (fun i => (raw i).2.1) (fun i => (raw i).2.2.1) hmargin
  change (∑ r : Fin m, B.indicator (fun _ => (1:ℝ)) (RootIndexed.selectedSubtreeStepFieldVector chosen ω r)) ≤ (m:ℝ)*((offspringFieldLaw μ) B).toReal/4
  by_contra! hbad
  exact hω.2 ⟨T,lt_of_lt_of_le hbad hcard,hT⟩

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
