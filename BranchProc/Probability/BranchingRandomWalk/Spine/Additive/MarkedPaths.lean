/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Decomposition.Generation
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Marked
public import BranchProc.Probability.Process.Path.Restart.Measurability
public import BranchProc.Probability.Process.RandomWalk.Path.Basic
namespace BranchProc
/-!
# Relative reproductive marks in the additive state realization

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine.Additive`:

* `ae_markedPathCount_stateTree` identifies the actual marked path count
  from the raw field with its observation on the canonical additive state tree.
  The observed score `log(∑ exp(−y_i))+y_j` equals the raw score
  `log(∑ exp(−φ(e_i)))+φ(e_j)` at each present ancestral child.
* `map_relativeMarkedPathCount_law` transfers the complete distribution of
  that count to the existing offspring-state kernel `y_i=x+φ(e_i)`.

* `lintegral_relativeMarkedPathCount` identifies the first moment of the actual
  state-tree count with its original joint marked-walk many-to-one integral,
  retaining every endpoint and ancestral reproductive observation.

* `lintegral_relativeMarkedPathCount_ge` gives the matching lower exponential
  bound for the restarted marked event, with terminal window, sibling cutoff
  and floor restart, from the marked identity rather than an unmarked path
  probability.

* `markedPathCount_statePayoff` recovers the existing BRW `pathGeneration`;
`lintegral_markedPathCount_eq_lintegral_pathGeneration` transfers its first
moment to the offspring-field `pathGeneration` integral.
`stateTreePathPayoff` is the generation-n corridor test read from a state
tree, and `tsum_stateTreePathPayoff_eq_pathGeneration` proves that its address
sum is `pathGeneration`.
`tsum_list_eq_tsum_fin_of_length` reindexes a list sum supported at length `n`
into a `Fin n → ι` sum.
`stateTreePathPayoff_eq_zero_of_length_ne`, `stateTreePathPayoff_le_one` and
`stateTreePathPayoff_ne_zero_imp` give the support, boundedness and nonzero
structure used by the spinal second-moment hypotheses, and
`stateTreePathPayoff_measurable` gives the tree-filtration measurability, and
`stateTreePathPayoff_ne_zero_imp_endpoint` gives the endpoint bound.
  when the payoff ignores the family marks, pointwise without probability premises.
* `lintegral_markedPathCount_le_pathGeneration` removes reproductive restrictions
  dominated by a measurable state-path payoff before ordinary-subtree averaging.
  This comparison needs neither normalization nor finite realized weight.

The relative-score law transport requires countable child slots, measurable raw marks,
a probability offspring law,
and almost surely finite realized exponential weight are required. In the
normalized model the last premise follows from `E[∑ exp(−φ(e_i))]=1`; that
equality itself is not required by the transport. Coordinate marginals give
simultaneous finiteness at all field coordinates. No injective potential,
finite family, cross moment or tail condition is added. The payoff is arbitrary
nonnegative measurable, so the law identification also covers second moments.

This is the observation/law identification in B. Mallein, *N-branching random
walk with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.4, pp.10–11.
It does not assert the subsequent conditional second-moment bound or survival
lower bound. The count and the state-tree law are reused, not redefined.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.ProbabilityTheory _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

/-- Raw and state-tree relative marked counts agree almost surely. -/
theorem ae_markedPathCount_stateTree {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞) (x d : ℝ) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    ∀ᵐ field ∂offspringFieldLaw μ,
      State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F
        (stateTree (fun y e => y + φ e) x field) =
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0 := by
  have hfinite : ∀ᵐ field ∂offspringFieldLaw μ,
      ∀ u : List ι, totalPotentialWeight φ (-1) (field u) ≠ ∞ := by
    rw [ae_all_iff]
    intro u
    have h := hweight
    rw [← offspringFieldLaw_coordinate μ u] at h
    exact ae_of_ae_map (measurable_pi_apply u).aemeasurable h
  filter_upwards [hfinite] with field hf
  rw [State.markedPathCount_stateTree]
  apply tsum_congr
  intro z
  by_cases hs : surviveAlong field [] (List.ofFn z)
  · rw [ite_eq_left hs, ite_eq_left hs]
    congr 1
    congr 1
    funext j
    apply relativeSpinalWeight_map_add φ _ _ _ (hf _)
    have hp := (surviveAlong_root_iff_forall_fin field (List.ofFn z)).mp hs
      (Fin.cast (by simp) j)
    simpa using hp
  · rw [ite_eq_right hs, ite_eq_right hs]
/-- Distributional transport of the actual count, including unbounded payoffs. -/
theorem map_relativeMarkedPathCount_law {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞) (x d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (offspringFieldLaw μ).map (fun field =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0) =
      (State.treeKernel (offspringKernel φ μ) (some x)).map
        (State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F) := by
  have ha := ae_markedPathCount_stateTree φ μ hweight x d n F
  have hg := State.map_markedPathCount_offspringFieldLaw μ
    (fun (y : ℝ) (e : E) => y + φ e)
    (measurable_fst.add (φ.measurable_toFun.comp measurable_snd)) x d
    (relativeSpinalWeight (ι := ι) realPotential)
    (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF
  refine Eq.trans ?_ hg
  apply Measure.map_congr
  filter_upwards [ha] with field hh
  exact hh.symm.trans (State.markedPathCount_stateTree
    (fun y e => y + φ e) x d (relativeSpinalWeight (ι := ι) realPotential) n F field)

/-- The first moment of the existing state-tree marked count is the original
joint increment/family-mark many-to-one integral. This is the first-moment
identity in Mallein, arXiv:1503.03762v2, Lemma 3.4, p.10. -/
theorem lintegral_relativeMarkedPathCount {ι E : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (x d : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t, State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F t
      ∂State.treeKernel (offspringKernel φ μ) (some x)) =
      ∫⁻ sequence, ENNReal.ofReal (Real.exp (∑ j : Fin n, (sequence j).1)) *
        F (AdditivePath.finitePrefix x (fun j => (sequence j).1),
          fun j : Fin n => (sequence j).2)
        ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
  have hc : Measurable (State.markedPathCount d
      (relativeSpinalWeight (ι := ι) realPotential) n F) :=
    (State.markedPathCount_measurable d _
      (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
        (State.treeFiltration.le n) le_rfl
  have hr : Measurable (fun field : StepField ι E =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0) := by
    apply Measurable.tsum
    intro z
    apply Measurable.ite (Combinatorics.Branching.surviveAlong_measurableSet [] (List.ofFn z))
    · apply hF.comp
      apply Measurable.prodMk
      · apply Measurable.of_eval
        intro j
        simpa only [stateAlong_add,
          _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory,
          _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathPotential,
          Function.comp_def] using
          (measurable_pi_apply j).comp (pathHistory_measurable φ n x (List.ofFn z))
      · exact Measurable.of_eval (fun j =>
          (relativeSpinalWeight_measurable_fixedSlot φ (z j)).comp (measurable_pi_apply _))
    · exact measurable_const
  have hmap := map_relativeMarkedPathCount_law φ μ
    (hb.ae_totalPotentialWeight_ne_top φ μ) x d n hF
  have hpay : Measurable (fun s : Fin n → ℝ × ℝ =>
      F (AdditivePath.finitePrefix x (fun j => (s j).1), fun j => (s j).2)) := by
    apply hF.comp
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        simp only [AdditivePath.finitePrefix_succ]
        exact ih.add (measurable_fst.comp (measurable_pi_apply j))
    · fun_prop
  calc
    _ = ∫⁻ field, ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong (fun y e => y + φ e) field x [] ((List.ofFn z).take j)),
          fun j => relativeSpinalWeight φ (field ((List.ofFn z).take j), z j)) else 0
        ∂offspringFieldLaw μ := by
      calc
        _ = ∫⁻ y, y ∂((State.treeKernel (offspringKernel φ μ) (some x)).map
            (State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n F)) :=
          (lintegral_map (measurable_id' : Measurable (fun y : ℝ≥0∞ => y)) hc).symm
        _ = _ := by
          rw [← hmap]
          exact lintegral_map (measurable_id' : Measurable (fun y : ℝ≥0∞ => y)) hr
    _ = _ := by
      have hi := markedPathManyToOne φ μ hb (relativeSpinalWeight_measurable φ) n hpay
      refine (lintegral_congr fun field => ?_).trans hi
      apply tsum_congr
      intro z
      split_ifs
      · congr 1
        apply Prod.ext
        · funext j
          simpa only [stateAlong_add,
            _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory,
            _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathPotential] using
            congrFun (pathHistory_eq_finitePrefix_records φ n x field z) j
        · rfl
      · rfl

/-- Ignoring the family observations recovers the existing raw-field path count,
without adding a parallel unmarked count. -/
theorem markedPathCount_statePayoff {ι E M : Type*} [MeasurableSpace E]
    (φ : Potential E) (x d : ℝ) (mark : Step ι ℝ × ι → M) (n : ℕ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (field : StepField ι E) :
    State.markedPathCount d mark n (fun p => G p.1)
      (stateTree (fun y e => y + φ e) x field) = pathGeneration φ n G x field := by
  rw [State.markedPathCount_stateTree,pathGeneration_eq_tsum_fin]
  apply tsum_congr
  intro z
  split_ifs
  · simp only [stateAlong_add]
    rfl
  · rfl

/-- Dropping reproductive restrictions before ordinary-subtree averaging in
B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11. The smaller payoff and mark need not be measurable;
the dominating state-path payoff is measurable. No normalization is used. -/
theorem lintegral_markedPathCount_le_pathGeneration {ι E M : Type*} [Countable ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (x d : ℝ) (mark : Step ι ℝ × ι → M) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) × (Fin n → M) → ℝ≥0∞)
    {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ h m, F (h,m) ≤ G h) :
    (∫⁻ t, State.markedPathCount d mark n F t ∂State.treeKernel (offspringKernel φ μ) (some x)) ≤
      ∫⁻ field, pathGeneration φ n G x field ∂offspringFieldLaw μ := by
  have hle (t : List ι → Option ℝ) : State.markedPathCount d mark n F t ≤
      State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n (fun p => G p.1) t := by
    unfold State.markedPathCount
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs
    · apply hFG
    · exact le_rfl
  have hc : Measurable (State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n
      (fun p => G p.1)) :=
    (State.markedPathCount_measurable d _ (fun _ => measurable_const) n
      (hG.comp measurable_fst)).mono (State.treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree (fun (y : ℝ) (e : E) => y + φ e) x :
      StepField ι E → List ι → Option ℝ) :=
    (stateTree_measurable (fun (y : ℝ) (e : E) => y + φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ t, State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n
        (fun p => G p.1) t ∂State.treeKernel (offspringKernel φ μ) (some x) := lintegral_mono hle
    _ = _ := by
      rw [← map_stateTree_law φ μ x,lintegral_map hc ht]
      apply lintegral_congr
      intro field
      exact markedPathCount_statePayoff φ x d (fun _ => ()) n G field
/-- Lower exponential bound for the restarted marked event of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 3.4, proof, pp. 9–10.

The event consists of a spine history in the restarted windows `W_k` with
restart `cutoff` (the floor-rounded time `p=⌊εa_n⌋` of the source), every
ancestral relative sibling score at most `siblingCutoff` (`ξ(w_j)≤δa_n`), and
terminal position at least `terminalLower` (the reflected form of the
source terminal window `V(w_n)≤(ε−θ)a_n`: with `X=-V` the marked many-to-one
weight is `e^{ΣX}` and `ΣX≥terminalLower-x`). On this event the marked path
count has first moment at least `e^{terminalLower-x}` times the tilted marked
event probability. The proof uses `lintegral_relativeMarkedPathCount`, not an
unmarked path probability. -/
theorem lintegral_relativeMarkedPathCount_ge
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (x d : ℝ) (n cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (terminalLower siblingCutoff : ℝ)
    (hterminal : ∀ s : ℕ → ℝ × ℝ,
      Process.Path.InRestartedWindows cutoff window
          (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) →
        terminalLower ≤ ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)
          ⟨n, Nat.lt_succ_self n⟩) :
    ENNReal.ofReal (Real.exp (terminalLower - x)) *
        (iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
          {s : ℕ → ℝ × ℝ |
            Process.Path.InRestartedWindows cutoff window
              (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) ∧
            ∀ j : Fin n, (s j).2 ≤ siblingCutoff} ≤
      ∫⁻ t, State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n
        (fun p => if Process.Path.InRestartedWindows cutoff window p.1 ∧
            ∀ j : Fin n, p.2 j ≤ siblingCutoff then 1 else 0) t
        ∂State.treeKernel (offspringKernel φ μ) (some x) := by
  let E : Set (ℕ → ℝ × ℝ) :=
    {s | Process.Path.InRestartedWindows cutoff window
        (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) ∧
      ∀ j : Fin n, (s j).2 ≤ siblingCutoff}
  let F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
    fun p => if Process.Path.InRestartedWindows cutoff window p.1 ∧
      ∀ j : Fin n, p.2 j ≤ siblingCutoff then 1 else 0
  have hF : Measurable F := by
    dsimp only [F]
    have h1 : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
        Process.Path.InRestartedWindows cutoff window p.1} :=
      (Process.Path.measurableSet_inRestartedWindows cutoff window hwindow).preimage
        measurable_fst
    have h2 : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
        ∀ j : Fin n, p.2 j ≤ siblingCutoff} := by
      rw [show {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
            ∀ j : Fin n, p.2 j ≤ siblingCutoff}
          = ⋂ j : Fin n, {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
              p.2 j ≤ siblingCutoff} by ext p; simp]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (f := fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => p.2 j)
          (by fun_prop) (g := fun _ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => siblingCutoff)
          measurable_const
    exact Measurable.ite (h1.inter h2) measurable_const measurable_const
  have hE : MeasurableSet E := by
    dsimp only [E]
    have h1 : MeasurableSet {s : ℕ → ℝ × ℝ |
        Process.Path.InRestartedWindows cutoff window
          (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1))} :=
      (Process.Path.measurableSet_inRestartedWindows cutoff window hwindow).preimage
        ((ProbabilityTheory.RandomWalk.history_measurable n x).comp
          (measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)))
    have h2 : MeasurableSet {s : ℕ → ℝ × ℝ |
        ∀ j : Fin n, (s j).2 ≤ siblingCutoff} := by
      rw [show {s : ℕ → ℝ × ℝ | ∀ j : Fin n, (s j).2 ≤ siblingCutoff}
          = ⋂ j : Fin n, {s : ℕ → ℝ × ℝ | (s j).2 ≤ siblingCutoff} by ext s; simp]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (f := fun s : ℕ → ℝ × ℝ => (s j).2)
          (by fun_prop) (g := fun _ : ℕ → ℝ × ℝ => siblingCutoff) measurable_const
    exact h1.inter h2
  have hF_eq : ∀ s : ℕ → ℝ × ℝ,
      F (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1),
          fun j => (s j).2) = E.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    intro s
    by_cases hs : s ∈ E
    · rw [Set.indicator_of_mem hs]
      have hs' : Process.Path.InRestartedWindows cutoff window
            (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) ∧
          ∀ j : Fin n, (s j).2 ≤ siblingCutoff := hs
      simp only [F]
      rw [ite_eq_left hs']
    · rw [Set.indicator_of_notMem hs]
      have hs' : ¬(Process.Path.InRestartedWindows cutoff window
            (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) ∧
          ∀ j : Fin n, (s j).2 ≤ siblingCutoff) := hs
      simp only [F]
      rw [ite_eq_right hs']
  have hterm : ∀ s ∈ E, terminalLower - x ≤ ∑ j : Fin n, (s j).1 := by
    intro s hs
    have h := hterminal s hs.1
    have hpos : ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)
        ⟨n, Nat.lt_succ_self n⟩ = x + ∑ j : Fin n, (s j).1 := by
      rw [ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun k => (s k).1) n).symm
    rw [hpos] at h
    linarith
  rw [lintegral_relativeMarkedPathCount φ μ hb x d n hF]
  calc
    ENNReal.ofReal (Real.exp (terminalLower - x)) *
        (iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))) E
        = ∫⁻ s, ENNReal.ofReal (Real.exp (terminalLower - x)) *
            E.indicator (fun _ => (1 : ℝ≥0∞)) s
            ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
          rw [lintegral_const_mul _ (measurable_const.indicator hE),
            lintegral_indicator_const hE]
          simp
    _ ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (∑ j : Fin n, (s j).1)) *
            E.indicator (fun _ => (1 : ℝ≥0∞)) s
            ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
          apply lintegral_mono
          intro s
          change ENNReal.ofReal (Real.exp (terminalLower - x)) *
              E.indicator (fun _ => (1 : ℝ≥0∞)) s ≤
            ENNReal.ofReal (Real.exp (∑ j : Fin n, (s j).1)) *
              E.indicator (fun _ => (1 : ℝ≥0∞)) s
          by_cases hs : s ∈ E
          · rw [Set.indicator_of_mem hs]
            simpa using ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.mpr (hterm s hs))
          · rw [Set.indicator_of_notMem hs]
            simp
    _ = ∫⁻ s, ENNReal.ofReal (Real.exp (∑ j : Fin n, (s j).1)) *
            F (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1),
              fun j => (s j).2)
            ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
          apply lintegral_congr
          intro s
          rw [hF_eq s]
    _ = ∫⁻ s, ENNReal.ofReal (Real.exp (∑ j : Fin n, (s j).1)) *
            F (AdditivePath.finitePrefix x (fun j => (s j).1), fun j => (s j).2)
            ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
          apply lintegral_congr
          intro s
          rfl

/-- The marked-path first moment, with a history-only test, equals the
`pathGeneration` first moment under the offspring field law. This is the
bridge between the marked entrance bound and the spinal second-moment
theorem, whose payoff is stated as `pathGeneration`. -/
theorem lintegral_markedPathCount_eq_lintegral_pathGeneration
    {ι X M : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace X] [MeasurableSpace M]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (n : ℕ) (d : ℝ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (mark : Step ι ℝ × ι → M)
    (hm : ∀ i, Measurable (fun ξ : Step ι ℝ => mark (ξ, i))) :
    (∫⁻ t, State.markedPathCount d mark n (fun (history, _) => F history) t
        ∂State.treeKernel (offspringKernel φ μ) (some d)) =
      ∫⁻ ω, pathGeneration φ n F d ω ∂offspringFieldLaw μ := by
  have hupd : Measurable (Function.uncurry (fun y (e : X) => y + φ e)) :=
    measurable_fst.add (φ.measurable_toFun.comp measurable_snd)
  have hc : Measurable (State.markedPathCount d mark n (fun (history, _) => F history)) :=
    (State.markedPathCount_measurable d mark hm n (hF.comp measurable_fst)).mono
      (State.treeFiltration.le n) le_rfl
  have hst : Measurable (Combinatorics.Branching.stateTree (α := ι)
      (fun y (e : X) => y + φ e) d) := by
    have h := Combinatorics.Branching.stateTree_measurable (α := ι)
      (fun y (e : X) => y + φ e) hupd
    have hp : Measurable
        (fun a : Combinatorics.Branching.StepField ι X => (d, a)) :=
      measurable_const.prodMk measurable_id
    exact h.comp hp
  change (∫⁻ t, State.markedPathCount d mark n (fun (history, _) => F history) t
      ∂State.treeKernel (BranchingProcess.offspringStateKernel
        (fun y (e : X) => y + φ e) hupd (Kernel.const ℝ μ)) (some d)) =
    ∫⁻ ω, pathGeneration φ n F d ω ∂offspringFieldLaw μ
  rw [← BranchProc.ProbabilityTheory.BranchingProcess.State.map_stateTree_offspringFieldLaw
    μ (fun y (e : X) => y + φ e) hupd d]
  rw [lintegral_map hc hst]
  exact lintegral_congr fun ω => markedPathCount_statePayoff φ d d mark n F ω

/-- A list function supported on `length = n` is the sum over finite tuples.
Local to this module; the public reindexing is `pathGeneration_eq_tsum_fin`. -/
theorem tsum_list_eq_tsum_fin_of_length {ι : Type*} [Countable ι]
    (g : List ι → ℝ≥0∞) (n : ℕ) (h : ∀ u, u.length ≠ n → g u = 0) :
    (∑' u : List ι, g u) = ∑' z : Fin n → ι, g (List.ofFn z) := by
  classical
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ k, Fin k → ι, g (List.ofFn p.2)) = _
  rw [tsum_sigma']
  rw [tsum_eq_single n (fun k hk => by
    rw [tsum_eq_zero_iff]
    intro z
    exact h _ (by simp [List.length_ofFn, hk]))]

/-- The generation-`n` payoff read from a realized state tree: the corridor
test `F` applied to the ancestral history. This is the spine payoff `g` of the
spinal second-moment theorem in the state-tree language. -/
noncomputable def stateTreePathPayoff {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (d : ℝ) :
    List ι → (List ι → Option ℝ) → ℝ≥0∞ :=
  fun u t => if u.length = n then
    (if Combinatorics.Branching.survive t u then F (State.ancestralHistory d n u t) else 0) else 0

/-- Summing the state-tree payoff over all addresses recovers
`pathGeneration`: reindex to finite tuples and use
`State.markedPathCount_statePayoff`. -/
theorem tsum_stateTreePathPayoff_eq_pathGeneration
    {ι X : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (d : ℝ)
    (ω : StepField ι X) :
    (∑' u : List ι, stateTreePathPayoff φ n F d u
      (Combinatorics.Branching.stateTree (fun y (e : X) => y + φ e) d ω)) =
      pathGeneration φ n F d ω := by
  classical
  rw [← markedPathCount_statePayoff φ d d (fun _ : Step ι ℝ × ι => ()) n F ω]
  unfold State.markedPathCount
  rw [tsum_list_eq_tsum_fin_of_length (fun u => stateTreePathPayoff φ n F d u
      (stateTree (fun y (e : X) => y + φ e) d ω)) n
    (fun u hu => by simp [stateTreePathPayoff, hu])]
  apply tsum_congr
  intro z
  simp only [stateTreePathPayoff, List.length_ofFn, ↓reduceIte]

/-- The state-tree payoff vanishes off generation `n`. -/
theorem stateTreePathPayoff_eq_zero_of_length_ne
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (d : ℝ)
    {u : List ι} (hu : u.length ≠ n) (t : List ι → Option ℝ) :
    stateTreePathPayoff φ n F d u t = 0 := by
  simp [stateTreePathPayoff, hu]

/-- The state-tree payoff is at most one for a zero-one corridor test. -/
theorem stateTreePathPayoff_le_one
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (d : ℝ)
    (hF : ∀ h, F h ≤ 1) (u : List ι) (t : List ι → Option ℝ) :
    stateTreePathPayoff φ n F d u t ≤ 1 := by
  unfold stateTreePathPayoff
  split_ifs with hu hs
  · exact hF _
  · exact zero_le
  · exact zero_le

/-- A nonzero state-tree payoff forces length `n`, survival, and a nonzero
corridor test at the ancestral history. -/
theorem stateTreePathPayoff_ne_zero_imp
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (d : ℝ)
    {u : List ι} {t : List ι → Option ℝ}
    (h : stateTreePathPayoff φ n F d u t ≠ 0) :
    u.length = n ∧ Combinatorics.Branching.survive t u ∧
      F (State.ancestralHistory d n u t) ≠ 0 := by
  unfold stateTreePathPayoff at h
  split_ifs at h with hu hs
  · exact ⟨hu, hs, h⟩
  · exact absurd rfl h
  · exact absurd rfl h

/-- The state-tree payoff is measurable at the tree filtration of its own
generation, for a measurable corridor test. -/
theorem stateTreePathPayoff_measurable
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (d : ℝ) (u : List ι) :
    Measurable[State.treeFiltration u.length]
      (stateTreePathPayoff (ι := ι) (X := X) φ n F d u) := by
  letI : MeasurableSpace (List ι → Option ℝ) := State.treeFiltration u.length
  unfold stateTreePathPayoff
  by_cases hu : u.length = n
  · simp only [hu, ↓reduceIte]
    have hset : MeasurableSet {a : List ι → Option ℝ |
        Combinatorics.Branching.survive a u} := by
      have h := (State.measurable_tree_apply u le_rfl)
        (measurableSet_singleton (none : Option ℝ)).compl
      convert h using 1
      ext a
      simp [Combinatorics.Branching.survive_iff_ne_none]
    exact Measurable.ite hset (hF.comp (State.measurable_ancestralHistory d n u))
      measurable_const
  · simp only [hu, ↓reduceIte]
    exact measurable_const

/-- A nonzero state-tree payoff has its endpoint bounded by the terminal bound
of the corridor test. This is the spinal `hend` hypothesis. -/
theorem stateTreePathPayoff_ne_zero_imp_endpoint
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (d : ℝ)
    {U : ℝ} (hFend : ∀ h, F h ≠ 0 → h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    {u : List ι} {t : List ι → Option ℝ}
    (h : stateTreePathPayoff (ι := ι) (X := X) φ n F d u t ≠ 0) :
    ∃ y, t u = some y ∧ y ≤ U := by
  obtain ⟨hlen, hsurv, hFne⟩ := stateTreePathPayoff_ne_zero_imp φ n F d h
  have hne : t u ≠ none := (survive_iff_ne_none t u).1 hsurv
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hne
  refine ⟨y, hy.symm, ?_⟩
  have htake : u.take n = u := List.take_of_length_le (by omega)
  have hget : State.ancestralHistory d n u t ⟨n, Nat.lt_succ_self n⟩ = y := by
    show (t (u.take n)).getD d = y
    rw [htake, hy.symm]
    rfl
  rw [← hget]
  exact hFend _ hFne

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive
end
