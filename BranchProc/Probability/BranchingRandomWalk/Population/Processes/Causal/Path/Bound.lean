/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Path.Window
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.FiniteExpectations
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Identity
public import BranchProc.Probability.Process.RandomWalk.Path.Restart.FirstMoment
import BranchProc.Probability.Process.Path.Restart.Basic

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Crossing

namespace BranchProc

/-!
# Pathwise bounds for causal populations

## Public declarations

* `size_le_sum_pathGeneration_of_pathPayoff_ge_one` bounds actual finite population size by any ancestral payoff dominating one on the selected paths.
* `size_le_sum_closedCorridorCount_of_no_firstDownCrossing` applies this bound on fields with no lower-bound crossings.

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.size_le_pathGeneration_restartedWindow` bounds a one-root selected
  generation size by the unrestricted path-generation sum with the restarted
  window test.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.size_le_sum_pathGeneration_restartedWindow` gives the same inequality for
  finitely many initial roots, with the path-generation sums added over roots.

Every retained particle contributes to an unrestricted ancestral path sum.  The
finite-root version is obtained by partitioning particles by their initial
root; no integration or spine law is used here.

Writing `P^{(r)}` for the restarted selected population from root `r`, and
`P^{(R)}` for the one from the finite root set `R`, the pointwise bounds are

\[\begin{aligned}
\operatorname{size}(P^{(r)},n,\omega)
&\le \operatorname{pathGeneration}
  \bigl(\phi,n,\operatorname{restartedWindowTest}(c,W),x_r,\omega_r\bigr),\\
\operatorname{size}(P^{(R)},n,\omega)
&\le\sum_{r\in R}\operatorname{pathGeneration}
  \bigl(\phi,n,\operatorname{restartedWindowTest}(c,W),x_r,\omega_r\bigr).
\end{aligned}\]
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.BigOperators

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open Combinatorics.Branching.Walk
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.Process.Path
namespace RootIndexed.CausalPopulation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

attribute [local instance] Classical.propDecidable Classical.decEq

/-- For one initial root, every particle selected by the restarted
population contributes one to the corresponding unrestricted path sum. -/
theorem size_le_pathGeneration_restartedWindow
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (r : Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (hzero : 0 ∈ window 0)
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    (n : ℕ) (field : RootIndexed.StepField Root α Mark) :
    let P := ofRestartedRealPositionSets initialPosition d hd
      ({(r, ([] : TreeNode α))} : Finset (RootIndexed.TreeNode Root α))
      (by simp) cutoff window hwindow upper hupper
    P.size n field ≤
      pathGeneration (⟨d, hd⟩ : Potential Mark) n
        (restartedWindowTest cutoff window) (initialPosition r) (field r) := by
  classical
  dsimp only
  let P := ofRestartedRealPositionSets initialPosition d hd
    ({(r, ([] : TreeNode α))} : Finset (RootIndexed.TreeNode Root α))
    (by simp) cutoff window hwindow upper hupper
  have hPfinite : P.FiniteSlices := by
    dsimp [P]
    exact ofRestartedRealPositionSets_finiteSlices initialPosition d hd
      ({(r, ([] : TreeNode α))} : Finset (RootIndexed.TreeNode Root α))
      (by simp) cutoff window hwindow upper hupper
  let particles := hPfinite.toFinset n field
  let addresses : Finset (TreeNode α) := particles.image Prod.snd
  have hroot {q : RootIndexed.TreeNode Root α} (hq : q ∈ P n field) :
      q.1 = r := by
    have hinitial := P.initial_mem_of_mem hq
    change (q.1, ([] : TreeNode α)) ∈
      ({(r, ([] : TreeNode α))} :
        Finset (RootIndexed.TreeNode Root α)) at hinitial
    simpa using hinitial
  have hinj : Set.InjOn Prod.snd (↑particles :
      Set (RootIndexed.TreeNode Root α)) := by
    intro q hq q' hq' heq
    apply Prod.ext
    · exact (hroot ((hPfinite.mem_toFinset n field q).mp hq)).trans
        (hroot ((hPfinite.mem_toFinset n field q').mp hq')).symm
    · exact heq
  have hcard : addresses.card = particles.card :=
    Finset.card_image_iff.mpr hinj
  have hsize : P.size n field = (particles.card : ENNReal) := by
    rw [RootIndexed.CausalPopulation.size]
    have hparticles : (↑particles : Set (RootIndexed.TreeNode Root α)) =
        P n field := hPfinite.coe_toFinset n field
    rw [← hparticles]
    simp
  rw [hsize, ← hcard]
  calc
    (addresses.card : ENNReal) = ∑ u ∈ addresses, (1 : ENNReal) := by simp
    _ ≤ ∑ u ∈ addresses,
        pathGenerationTerm (⟨d, hd⟩ : Potential Mark) n
          (restartedWindowTest cutoff window) (initialPosition r) u
          (field r) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu
      have hqP : q ∈ P n field :=
        (hPfinite.mem_toFinset n field q).mp hq
      have hqroot : q.1 = r := hroot hqP
      have hqdepth : q.2.length = n := P.depth n field q hqP
      have hqsurvive : surviveAlong (field r) [] u := by
        have := P.surviveAlong_of_mem hqP
        simpa [hqroot, ← hqu] using this
      have hqwindow := mem_ofRestartedRealPositionSets_inRestartedWindows
        initialPosition d hd {(r, [])} (by simp) cutoff window hwindow hzero
        upper hupper hqP
      have huwindow : InRestartedWindows cutoff window
          (pathHistory (⟨d, hd⟩ : Potential Mark) n
            (initialPosition r) (field r) u) := by
        simpa [hqroot, ← hqu] using hqwindow
      have htest : restartedWindowTest cutoff window
          (pathHistory (⟨d, hd⟩ : Potential Mark) n
            (initialPosition r) (field r) u) = 1 :=
        (restartedWindowTest_eq_one_iff cutoff window _).2 huwindow
      rw [pathGenerationTerm, Set.indicator_of_mem]
      · exact le_of_eq htest.symm
      · exact ⟨by simpa [← hqu] using hqdepth, hqsurvive⟩
    _ ≤ ∑' u : TreeNode α,
        pathGenerationTerm (⟨d, hd⟩ : Potential Mark) n
          (restartedWindowTest cutoff window) (initialPosition r) u
          (field r) := ENNReal.sum_le_tsum addresses
    _ = pathGeneration (⟨d, hd⟩ : Potential Mark) n
        (restartedWindowTest cutoff window) (initialPosition r) (field r) := rfl

/-- Every selected particle contributes at least one to a nonnegative ancestral
payoff when that payoff is at least one on each selected history. -/
theorem card_le_sum_pathGeneration_of_pathPayoff_ge_one
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark)) id)
    (roots : Finset Root) (φ : Potential Mark) (n : ℕ)
    (initialPosition : Root → ℝ) (field : RootIndexed.StepField Root α Mark)
    (particles : Finset (RootIndexed.TreeNode Root α))
    (hselected : ∀ q ∈ particles, q ∈ Q n field)
    (F : (Fin (n + 1) → ℝ) → ENNReal)
    (hroot : ∀ q ∈ particles, q.1 ∈ roots)
    (hpath : ∀ q ∈ particles,
      1 ≤ F (pathHistory φ n (initialPosition q.1) (field q.1) q.2)) :
    (particles.card : ENNReal) ≤ ∑ r ∈ roots,
      pathGeneration φ n F (initialPosition r) (field r) := by
  classical
  have hcard : particles.card = ∑ r ∈ roots,
      (particles.filter fun q => q.1 = r).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro q hq
    exact hroot q hq
  rw [hcard, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro r hr
  let fiber := particles.filter fun q => q.1 = r
  let addresses : Finset (TreeNode α) := fiber.image Prod.snd
  have hinj : Set.InjOn Prod.snd
      (↑fiber : Set (RootIndexed.TreeNode Root α)) := by
    intro q hq q' hq' heq
    have hqr : q.1 = r := (Finset.mem_filter.mp hq).2
    have hq'r : q'.1 = r := (Finset.mem_filter.mp hq').2
    exact Prod.ext (hqr.trans hq'r.symm) heq
  have hfiberCard : addresses.card = fiber.card :=
    Finset.card_image_iff.mpr hinj
  rw [← hfiberCard]
  calc
    (addresses.card : ENNReal) = ∑ u ∈ addresses, (1 : ENNReal) := by simp
    _ ≤ ∑ u ∈ addresses,
        pathGenerationTerm φ n
          F (initialPosition r) u
          (field r) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu
      have hqParticles : q ∈ particles := (Finset.mem_filter.mp hq).1
      have hqroot : q.1 = r := (Finset.mem_filter.mp hq).2
      have hqP : q ∈ Q n field :=
        hselected q hqParticles
      have hqdepth : q.2.length = n := Q.depth n field q hqP
      have hqsurvive : surviveAlong (field r) [] u := by
        have := Q.surviveAlong_of_mem hqP
        simpa [hqroot, ← hqu] using this
      have htest : 1 ≤ F (pathHistory φ n (initialPosition r) (field r) u) := by
        simpa [hqroot, ← hqu] using hpath q hqParticles
      rw [pathGenerationTerm, Set.indicator_of_mem]
      · exact htest
      · exact ⟨by simpa [← hqu] using hqdepth, hqsurvive⟩
    _ ≤ ∑' u : TreeNode α,
        pathGenerationTerm φ n
          F (initialPosition r) u
          (field r) := sum_le_tsum addresses
    _ = pathGeneration φ n
        F (initialPosition r) (field r) := rfl

/-- The full selected generation contributes at least one on each selected history. -/
theorem size_le_sum_pathGeneration_of_pathPayoff_ge_one
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark)) id)
    (hfinite : Q.FiniteSlices) (roots : Finset Root) (φ : Potential Mark) (n : ℕ)
    (initialPosition : Root → ℝ) (field : RootIndexed.StepField Root α Mark)
    (F : (Fin (n + 1) → ℝ) → ENNReal)
    (hroot : ∀ q ∈ Q n field, q.1 ∈ roots)
    (hpath : ∀ q ∈ Q n field,
      1 ≤ F (pathHistory φ n (initialPosition q.1) (field q.1) q.2)) :
    Q.size n field ≤ ∑ r ∈ roots,
      pathGeneration φ n F (initialPosition r) (field r) := by
  classical
  let particles := hfinite.toFinset n field
  have hsize : Q.size n field = (particles.card : ENNReal) := by
    rw [RootIndexed.CausalPopulation.size]
    have hparticles : (↑particles : Set (RootIndexed.TreeNode Root α)) =
        Q n field := hfinite.coe_toFinset n field
    rw [← hparticles]
    simp
  rw [hsize]
  exact card_le_sum_pathGeneration_of_pathPayoff_ge_one Q roots φ n initialPosition field
    particles (fun q hq => (hfinite.mem_toFinset n field q).mp hq) F
    (fun q hq => hroot q ((hfinite.mem_toFinset n field q).mp hq))
    (fun q hq => hpath q ((hfinite.mem_toFinset n field q).mp hq))

/-- With finitely many initial roots, the selected generation size is bounded
by the sum of the unrestricted path observables rooted at those labels. -/
theorem size_le_sum_pathGeneration_restartedWindow
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (roots : Finset Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (hzero : 0 ∈ window 0)
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    (n : ℕ) (field : RootIndexed.StepField Root α Mark) :
    let P := ofRestartedRealPositionSets initialPosition d hd
      (RootIndexed.initialPopulation (α := α) roots)
      (by simp [RootIndexed.mem_initialPopulation_iff])
      cutoff window hwindow upper hupper
    P.size n field ≤ ∑ r ∈ roots,
      pathGeneration (⟨d, hd⟩ : Potential Mark) n
        (restartedWindowTest cutoff window) (initialPosition r) (field r) := by
  classical
  dsimp only
  let initial := RootIndexed.initialPopulation (α := α) roots
  let P := ofRestartedRealPositionSets initialPosition d hd initial
    (by simp [initial, RootIndexed.mem_initialPopulation_iff])
    cutoff window hwindow upper hupper
  have hPfinite : P.FiniteSlices := by
    dsimp [P]
    exact ofRestartedRealPositionSets_finiteSlices initialPosition d hd initial
      (by simp [initial, RootIndexed.mem_initialPopulation_iff])
      cutoff window hwindow upper hupper
  apply size_le_sum_pathGeneration_of_pathPayoff_ge_one P hPfinite roots
    (⟨d, hd⟩ : Potential Mark) n initialPosition field (restartedWindowTest cutoff window)
  · intro q hq
    have hinitial := P.initial_mem_of_mem hq
    change (q.1, ([] : TreeNode α)) ∈ initial at hinitial
    simpa [initial, RootIndexed.mem_initialPopulation_iff] using hinitial
  · intro q hq
    have hqwindow := mem_ofRestartedRealPositionSets_inRestartedWindows
      initialPosition d hd initial
      (by simp [initial, RootIndexed.mem_initialPopulation_iff])
      cutoff window hwindow hzero upper hupper hq
    exact le_of_eq ((restartedWindowTest_eq_one_iff cutoff window _).2 hqwindow).symm

theorem size_le_sum_closedCorridorCount_of_no_firstDownCrossing
    {Root ι X : Type*} [Fintype Root] [Countable ι] [MeasurableSpace X]
    [MeasurableSpace (RootIndexed.TreeNode Root ι)]
    (Q : RootIndexed.CausalPopulation (RootIndexed.StepField Root ι X) Root ι X
      (RootIndexed.stepFiltration (Root:=Root) (α:=ι) (X:=X)) id)
    (hfinite : Q.FiniteSlices) (φ : Potential X) (n N : ℕ) (hn : n ≤ N)
    (field : RootIndexed.StepField Root ι X)
    (lower upper : ℕ → ℝ) (hstart : lower 0 < 0)
    (hupper : ∀ k ≤ n, ∀ q ∈ Q k field,
      pathHistory φ k 0 (field q.1) q.2 ⟨k, Nat.lt_succ_self _⟩ ≤ upper k)
    (hno : ∀ r : Root, field r ∉ ⋃ k : Fin N, hasPathHistoryIn (ι:=ι) φ (k+1) 0
      (firstDownCrossingHistory lower upper (k+1))) :
    Q.size n field ≤ ∑ r : Root, pathGeneration (ι:=ι) φ n
      ({p : Fin (n+1) → ℝ | ∀ j : Fin (n+1), lower j ≤ p j ∧ p j ≤ upper j}.indicator
      (fun _ => (1:ℝ≥0∞))) 0 (field r) := by
  apply size_le_sum_pathGeneration_of_pathPayoff_ge_one Q hfinite Finset.univ φ n (fun _ => 0) field
  · simp
  · intro q hq
    have hdepth := Q.depth n field q hq
    have hs := Q.surviveAlong_of_mem hq
    have hup (j : Fin (n+1)) : pathHistory φ n 0 (field q.1) q.2 j ≤ upper j := by
      have hmem := Q.prefix_mem_of_mem hq (k:=j.val) (by omega)
      have h := hupper j (by omega) (q.1, q.2.take j) hmem
      simpa only [pathHistory, List.take_take, Nat.min_self] using h
    have hno' : field q.1 ∉ ⋃ k : Fin n, hasPathHistoryIn (ι:=ι) φ (k+1) 0
        (firstDownCrossingHistory lower upper (k+1)) := by
      intro hm
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
      apply hno q.1
      exact Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hk⟩
    have hpath := pathHistory_mem_openLowerClosedUpper_of_no_firstDownCrossing φ n 0 lower upper
      hstart (field q.1) q.2 hdepth hs hup hno'
    have hm : pathHistory φ n 0 (field q.1) q.2 ∈
        {p : Fin (n + 1) → ℝ | ∀ j : Fin (n + 1), lower j ≤ p j ∧ p j ≤ upper j} :=
      fun j => ⟨(hpath j).1.le, (hpath j).2⟩
    simpa only [Set.indicator_of_mem hm] using (le_rfl : (1 : ℝ≥0∞) ≤ 1)

end RootIndexed.CausalPopulation
end ProbabilityTheory.BranchingRandomWalk

end
