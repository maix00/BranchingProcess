/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Population
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Trajectory
public import BranchProc.Combinatorics.Selection.NSelection.Matching.ByRank

/-!
# Sublevel population comparison by rank coupling

## Public declarations

* `rankInstalledField_succ_apply_of_equal_rank`: equal dynamic ranks install the same offspring step.
* `thresholdCount_le_of_injective_sublevel_and_card`: an injection decreasing order keys below a cutoff, together with a total cardinality bound, implies sublevel count domination at every threshold.
* `nextGeneration_thresholdCount_le_of_sublevel`: a parent matching preserving child slots and decreasing positions propagates sublevel count domination when the comparison population contains all children below a barrier.
* `reverseRanked_nextGeneration_thresholdCount_le`: equal-rank installation realizes this comparison at the next generation.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Classical _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false

theorem rankInstalledField_succ_apply_of_equal_rank
    {Ω Root α X Value : Type*}
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    (ok : ℕ → Ω → RootIndexed.TreeNode Root α → Value)
    (pk : ℕ → Ω → RootIndexed.StepField Root α X → RootIndexed.TreeNode Root α → Value)
    (O : ℕ → Ω → Finset (RootIndexed.TreeNode Root α))
    (P : ℕ → Ω → RootIndexed.StepField Root α X → Finset (RootIndexed.TreeNode Root α))
    (source fallback : Ω → RootIndexed.StepField Root α X)
    (n : ℕ) (ω : Ω) (p q : RootIndexed.TreeNode Root α)
    (hp : p ∈ O n ω)
    (hq : q ∈ P n ω (RootIndexed.rankInstalledField ok pk O P source fallback n ω))
    (hd : q.2.length = n)
    (hr : rankBy (ok n ω) (O n ω) p =
      rankBy (pk n ω (RootIndexed.rankInstalledField ok pk O P source fallback n ω))
        (P n ω (RootIndexed.rankInstalledField ok pk O P source fallback n ω)) q) :
    RootIndexed.rankInstalledField ok pk O P source fallback (n+1) ω q.1 q.2 =
      source ω p.1 p.2 := by
  rw [RootIndexed.rankInstalledField_succ]
  change (if q.2.length = n then _ else _) = _
  rw [ite_eq_left hd]
  have h := objectAtPartnerRankBy_eq_some_iff.mpr ⟨hq,hp,hr⟩
  simp only [RootIndexed.rankInstalledStepField,valueAtMatchedRank,
    Coupling.valueAtObjectPreimage,h,Option.elim_some]

theorem thresholdCount_le_of_injective_sublevel_and_card
    {O P V : Type*} [LinearOrder V] (ok : O → V) (pk : P → V)
    (S : Finset O) (K : Finset P) (b : V) (hcard : S.card ≤ K.card)
    (hbound : ∀ q ∈ K, pk q ≤ b)
    (f : O → P) (hf : ∀ p ∈ S, ok p ≤ b → f p ∈ K ∧ pk (f p) ≤ ok p)
    (hinj : Set.InjOn f ↑(S.filter fun p => ok p ≤ b)) :
    ∀ x : V, (S.filter fun p => ok p ≤ x).card ≤ (K.filter fun q => pk q ≤ x).card := by
  classical
  intro x
  by_cases hx : x ≤ b
  · apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hpm,hpx⟩ := Finset.mem_filter.mp hp
      obtain ⟨hfm,hfp⟩ := hf p hpm (hpx.trans hx)
      exact Finset.mem_filter.mpr ⟨hfm,hfp.trans hpx⟩
    · intro p hp q hq he
      exact hinj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2.trans hx⟩)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
        (Finset.mem_filter.mp hq).2.trans hx⟩) he
  · have hK : K.filter (fun q => pk q ≤ x) = K :=
      Finset.filter_eq_self.mpr fun q hq => (hbound q hq).trans (le_of_lt (lt_of_not_ge hx))
    rw [hK]
    exact (Finset.card_filter_le _ _).trans hcard

set_option maxHeartbeats 500000 in
theorem nextGeneration_thresholdCount_le_of_sublevel
    {Root : Type*} [DecidableEq (RootIndexed.TreeNode Root ℕ)]
    (β γ : RootIndexed.StepField Root ℕ ℝ) (initial : Root → ℝ)
    (n : ℕ) (S K S' K' : Finset (RootIndexed.TreeNode Root ℕ)) (b : ℝ)
    (hS : ↑S' ⊆ Combinatorics.Branching.Population.childrenAtGeneration n S β)
    (hK : ∀ q, q ∈ K' ↔
      q ∈ Combinatorics.Branching.Population.childrenAtGeneration n K γ ∧
      (RootIndexed.BranchingWalk.ofStepField initial γ).position id q.1 q.2 ≤ b)
    (hcard : S'.card ≤ K'.card)
    (f : RootIndexed.TreeNode Root ℕ → RootIndexed.TreeNode Root ℕ)
    (hf : ∀ p ∈ S, f p ∈ K)
    (hinj : Set.InjOn f ↑S)
    (hd : ∀ p ∈ K, p.2.length = n)
    (hpos : ∀ p ∈ S,
      (RootIndexed.BranchingWalk.ofStepField initial γ).position id (f p).1 (f p).2 ≤
      (RootIndexed.BranchingWalk.ofStepField initial β).position id p.1 p.2)
    (hstep : ∀ p ∈ S, γ (f p).1 (f p).2 = β p.1 p.2) :
    ∀ x : ℝ,
      (S'.filter fun p => (RootIndexed.BranchingWalk.ofStepField initial β).position id p.1 p.2 ≤ x).card ≤
      (K'.filter fun q => (RootIndexed.BranchingWalk.ofStepField initial γ).position id q.1 q.2 ≤ x).card := by
  classical
  let B := RootIndexed.BranchingWalk.ofStepField initial β
  let G := RootIndexed.BranchingWalk.ofStepField initial γ
  let g := fun q : RootIndexed.TreeNode Root ℕ =>
    RootIndexed.childAddress (f (RootIndexed.parent q)) (q.2.getLast?.getD 0)
  have hg (p : RootIndexed.TreeNode Root ℕ) (i : ℕ) :
      g (RootIndexed.childAddress p i) = RootIndexed.childAddress (f p) i := by
    simp [g]
  change ∀ x : ℝ, (S'.filter fun p => B.position id p.1 p.2 ≤ x).card ≤
    (K'.filter fun q => G.position id q.1 q.2 ≤ x).card
  have hbound : ∀ q ∈ K', G.position id q.1 q.2 ≤ b := fun q hq => (hK q).mp hq |>.2
  have hmap : ∀ q ∈ S', B.position id q.1 q.2 ≤ b →
      g q ∈ K' ∧ G.position id (g q).1 (g q).2 ≤ B.position id q.1 q.2 := by
    intro q hq hb
    obtain ⟨p,hp,hpd,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n S β q).mp (hS hq)
    rw [hg]
    have hqmember := Combinatorics.Branching.Population.childAddress_mem_childrenAtGeneration n K γ
      (f p) (hf p hp) (hd _ (hf p hp)) i (by rwa [hstep p hp])
    have hle : G.position id (f p).1 ((f p).2++[i]) ≤
        B.position id p.1 (p.2++[i]) := by
      rw [RootIndexed.BranchingWalk.position_child,RootIndexed.BranchingWalk.position_child]
      change G.position id (f p).1 (f p).2 + value' ((γ (f p).1 (f p).2).map id) i ≤
        B.position id p.1 p.2 + value' ((β p.1 p.2).map id) i
      rw [hstep p hp]
      exact add_le_add_left (hpos p hp) _
    exact ⟨(hK _).mpr ⟨hqmember,hle.trans hb⟩,hle⟩
  have hinj' : Set.InjOn g ↑(S'.filter fun p => B.position id p.1 p.2 ≤ b) := by
    intro q hq q' hq' he
    obtain ⟨p,hp,hpd,i,hi,rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n S β q).mp
        (hS (Finset.mem_filter.mp hq).1)
    obtain ⟨p',hp',hpd',i',hi',rfl⟩ :=
      (Combinatorics.Branching.Population.mem_childrenAtGeneration_iff n S β q').mp
        (hS (Finset.mem_filter.mp hq').1)
    rw [hg,hg] at he
    have he' : (f p,i) = (f p',i') := RootIndexed.childAddress_joint_injective (show RootIndexed.childAddress (f p) i = RootIndexed.childAddress (f p') i' from he)
    obtain ⟨hfpp,hii⟩ := Prod.ext_iff.mp he'
    have hpp := hinj hp hp' hfpp
    have hii' : i = i' := hii
    rw [hpp,hii']
  exact thresholdCount_le_of_injective_sublevel_and_card
    (fun p => B.position id p.1 p.2) (fun q => G.position id q.1 q.2)
    S' K' b hcard hbound g hmap hinj'

set_option maxHeartbeats 500000 in
theorem reverseRanked_nextGeneration_thresholdCount_le
    {Ω Root : Type*} [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    (initial : Root → ℝ)
    (O : ℕ → Ω → Finset (RootIndexed.TreeNode Root ℕ))
    (P : ℕ → Ω → RootIndexed.StepField Root ℕ ℝ → Finset (RootIndexed.TreeNode Root ℕ))
    (source fallback : Ω → RootIndexed.StepField Root ℕ ℝ)
    (n : ℕ) (ω : Ω) :
    let ok := fun (k : ℕ) (w : Ω) (p : RootIndexed.TreeNode Root ℕ) =>
      RootIndexed.observedPositionAtGeneration initial id id k (source w) p
    let pk := fun (k : ℕ) (_ : Ω) (β : RootIndexed.StepField Root ℕ ℝ)
        (q : RootIndexed.TreeNode Root ℕ) =>
      RootIndexed.observedPositionAtGeneration initial id id k β q
    let F := RootIndexed.rankInstalledField ok pk O P source fallback
    let S := P n ω (F n ω)
    let K := O n ω
    let S' := P (n+1) ω (F (n+1) ω)
    let K' := O (n+1) ω
    ∀ (b : ℝ),
      S.card ≤ K.card →
      (∀ p ∈ S, p.2.length = n) →
      (∀ p ∈ K, p.2.length = n) →
      (∀ x : ℝ, (S.filter fun q => (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id q.1 q.2 ≤ x).card ≤
        (K.filter fun p => (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id p.1 p.2 ≤ x).card) →
      (↑S' ⊆ Combinatorics.Branching.Population.childrenAtGeneration n S (F (n+1) ω)) →
      (∀ q, q ∈ K' ↔ q ∈ Combinatorics.Branching.Population.childrenAtGeneration n K (source ω) ∧
        (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id q.1 q.2 ≤ b) →
      S'.card ≤ K'.card →
      ∀ x : ℝ, (S'.filter fun q => (RootIndexed.BranchingWalk.ofStepField initial (F (n+1) ω)).position id q.1 q.2 ≤ x).card ≤
        (K'.filter fun p => (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id p.1 p.2 ≤ x).card := by
  classical
  dsimp only
  intro b hcard hdS hdK hthreshold hS hK hcard'
  let ok := fun (k : ℕ) (w : Ω) (p : RootIndexed.TreeNode Root ℕ) =>
    RootIndexed.observedPositionAtGeneration initial id id k (source w) p
  let pk := fun (k : ℕ) (_ : Ω) (β : RootIndexed.StepField Root ℕ ℝ)
      (q : RootIndexed.TreeNode Root ℕ) =>
    RootIndexed.observedPositionAtGeneration initial id id k β q
  let F := RootIndexed.rankInstalledField ok pk O P source fallback
  let S := P n ω (F n ω)
  let K := O n ω
  let S' := P (n+1) ω (F (n+1) ω)
  let K' := O (n+1) ω
  have hcard0 : S.card ≤ K.card := hcard
  let f := matchByRankOrSelf (pk n ω (F n ω)) (ok n ω) S K hcard0
  have hf : ∀ p ∈ S, f p ∈ K := fun p hp =>
    matchByRankOrSelf_mem _ _ _ _ hcard0 hp
  have hinj : Set.InjOn f ↑S := matchByRankOrSelf_injOn _ _ _ _ hcard0
  have hguardS (p : RootIndexed.TreeNode Root ℕ) (hp : p ∈ S) :
      pk n ω (F n ω) p = (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id p.1 p.2 :=
    RootIndexed.observedPositionAtGeneration_eq initial id id n (F n ω) p (hdS p hp)
  have hguardK (p : RootIndexed.TreeNode Root ℕ) (hp : p ∈ K) :
      ok n ω p = (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id p.1 p.2 :=
    RootIndexed.observedPositionAtGeneration_eq initial id id n (source ω) p (hdK p hp)
  have hthreshold' : ∀ x : ℝ, (S.filter fun p => pk n ω (F n ω) p ≤ x).card ≤
      (K.filter fun p => ok n ω p ≤ x).card := by
    intro x
    have h1 : S.filter (fun p => pk n ω (F n ω) p ≤ x) =
        S.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id p.1 p.2 ≤ x) :=
      Finset.filter_congr fun p hp => by rw [hguardS p hp]
    have h2 : K.filter (fun p => ok n ω p ≤ x) =
        K.filter (fun p => (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id p.1 p.2 ≤ x) :=
      Finset.filter_congr fun p hp => by rw [hguardK p hp]
    rw [h1,h2]
    exact hthreshold x
  have hpos : ∀ p ∈ S,
      (RootIndexed.BranchingWalk.ofStepField initial (source ω)).position id (f p).1 (f p).2 ≤
        (RootIndexed.BranchingWalk.ofStepField initial (F (n+1) ω)).position id p.1 p.2 := by
    intro p hp
    have h0 := matchByRankOrSelf_partnerOrderKey_le
      (pk n ω (F n ω)) (ok n ω) S K hcard0 hthreshold' hp
    rw [hguardK _ (hf p hp),hguardS p hp] at h0
    have heq : (RootIndexed.BranchingWalk.ofStepField initial (F (n+1) ω)).position id p.1 p.2 =
        (RootIndexed.BranchingWalk.ofStepField initial (F n ω)).position id p.1 p.2 := by
      dsimp [F]
      exact RootIndexed.BranchingWalk.position_updateGeneration_of_le id n initial _ _ p.1 p.2
        (le_of_eq (hdS p hp))
    exact heq.symm ▸ h0
  have hstep : ∀ p ∈ S, source ω (f p).1 (f p).2 = F (n+1) ω p.1 p.2 := by
    intro p hp
    have hr : rankBy (ok n ω) K (f p) = rankBy (pk n ω (F n ω)) S p := by
      dsimp [f]
      rw [matchByRankOrSelf_of_mem _ _ _ _ hcard0 hp]
      exact rankBy_matchByRank _ _ _ _ hcard0 p hp
    exact (rankInstalledField_succ_apply_of_equal_rank ok pk O P source fallback n ω
      (f p) p (hf p hp) hp (hdS p hp) hr).symm
  exact nextGeneration_thresholdCount_le_of_sublevel (F (n+1) ω) (source ω) initial n S K S' K' b
    hS hK hcard' f hf hinj hdK hpos hstep


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
