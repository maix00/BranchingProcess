/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Law.Excursions
public import BranchProc.Probability.Sequence.IID.Blocks.Prefix
public import BranchProc.Probability.Sequence.Filtration

namespace BranchProc

/-!
# Source marked-entrance probability at the floor restart

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.sourceMarkedEntrance`
  is the absolute source event in reflected coordinates: the corridor
  `V(w_k) ∈ [lower k, upper k]` for every `k ≤ n`, the relative sibling budget
  `ξ(w_k) ≤ budget` for every strict ancestor `k < n`, and the terminal window
  `terminalLower ≤ V(w_n)`.
- `prefixBox` is the one-step box `[x,y] × (-∞,markBound]`.
- `sourceMarkedWindow` is the restarted window that enforces the corridor up to
  time `n-1` and `[max (lower n) terminalLower, upper n]` at time `n`, so that
  `InRestartedWindows` carries the terminal window.
- `restartedMarkedPayoff` is the payoff of the marked path count on the
  restarted-window event with the sibling budget.
- `tailEntrance p n z …` is the shifted tail event at the restart position `z`:
  `z + S_j ∈ [lower (p+j), upper (p+j)]` for `1 ≤ j ≤ n-p`, the sibling budget
  on the tail, and the terminal window at time `n`.
- `sourceMarkedEntrance_eq_restartedWindows` identifies the source event with
  the restarted-window event and the sibling budget.
- `markedEntranceProbability_ge` is the floor-restart estimate
  `ν([x,y]×(-∞,markBound])^p · s ≤ P(sourceMarkedEntrance)`, where `s` bounds
  from below the probability of **each individual** shifted tail event,
  `s ≤ P(tailEntrance p n z …)` for every `z ∈ [zL,zU]`. The prefix increments
  in `[x,y]` put the restart position in `[zL,zU]`.
- `markedEntranceProbability_ge_floor` states the same estimate at the source's
  floor restart `p = ⌊ε a_n⌋`.
- `lintegral_relativeMarkedPathCount_ge_of_markedEntrance` is the resulting
  first-moment lower estimate, obtained by combining the probability estimate
  with the marked many-to-one exponential bound
  `lintegral_relativeMarkedPathCount_ge`.

The initial position `a` and the increment lower bound `x` are separate
parameters: the source's one-step box `[x,y]` is a box of *increments*, whereas
`a` translates the whole corridor. Using one number for both would require the
first increment to start at the corridor's initial height, which is not the
source statement.

This formalizes the restart step in the proof of
B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 3.4, p.10, in the reflected `exp(-V)` orientation. There the one-step box
`P̂(V(w_1) ∈ [x,y], ξ(w_1) ≤ A)^p` with `p = ⌊ε a_n⌋` and the restart position
in `[x ε a_n, y ε a_n]` are combined with
`inf_{z ∈ [x ε a_n, y ε a_n]} P̂_z(V(w_j) ∈ I^{(n)}_{j+p}, ξ(w_j) ≤ δ a_n, j ≤ n-p)`.

The source's `inf_z` is represented by the per-`z` uniform lower bound `s`. It
is **not** replaced by the probability of one event that must hold
simultaneously for every shift: that event requires the corridor to be wider
than the whole restart range and is empty otherwise, so it is strictly stronger
than the source's estimate. Supplying `s` from the Mogul'skiĭ uniform-in-`z`
small-deviation lower bound is a separate analytic input; it is not the goal of
this module and is not assumed as one.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal _root_.Classical

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive

/-- The zero-extended block sum through time `j`, for `j ≤ m`. -/
def blockFirstSum {m : ℕ} (t : Fin m → ℝ × ℝ) (j : ℕ) : ℝ :=
  AdditivePath.displacement j (fun i => if h : i < m then (t ⟨i, h⟩).1 else 0)

theorem measurable_blockFirstSum {m : ℕ} (j : ℕ) :
    Measurable (fun t : Fin m → ℝ × ℝ => blockFirstSum t j) := by
  unfold blockFirstSum AdditivePath.displacement
  fun_prop

/-- The source marked occurrence event, in reflected coordinates: the absolute
corridor at every time `k ≤ n`, the relative sibling budget at every strict
ancestor `k < n`, and the terminal window `terminalLower ≤ V(w_n)`. The initial
position is `a`; it is independent of the one-step increment box `[x,y]` used by
`markedEntranceProbability_ge`. -/
def sourceMarkedEntrance (n : ℕ) (a budget terminalLower : ℝ)
    (lower upper : ℕ → ℝ) : Set (ℕ → ℝ × ℝ) :=
  {s | (∀ k ≤ n, a + AdditivePath.displacement k (fun i => (s i).1) ∈
        Set.Icc (lower k) (upper k)) ∧
      (∀ k < n, (s k).2 ≤ budget) ∧
      terminalLower ≤ a + AdditivePath.displacement n (fun i => (s i).1)}

/-- The one-step prefix box `[x,y] × (-∞,markBound]` of increments and relative
sibling scores. -/
def prefixBox (x y markBound : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x y ×ˢ Set.Iic markBound

/-- The restarted window whose time-`n` section also enforces the terminal
window `terminalLower ≤ V(w_n)`. -/
def sourceMarkedWindow (n : ℕ) (a terminalLower : ℝ) (lower upper : ℕ → ℝ) :
    ℕ → Set ℝ :=
  fun k => {y | a + y ∈ Set.Icc
    (if k = n then max (lower n) terminalLower else lower k)
    (if k = n then upper n else upper k)}

/-- Every window of `sourceMarkedWindow` is measurable. -/
theorem measurableSet_sourceMarkedWindow (n : ℕ) (a terminalLower : ℝ)
    (lower upper : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (sourceMarkedWindow n a terminalLower lower upper k) :=
  measurableSet_Icc.preimage (by fun_prop : Measurable (fun y : ℝ => a + y))

/-- The restarted marked payoff of the many-to-one count: the indicator of the
restarted-window event together with the sibling budget. -/
noncomputable def restartedMarkedPayoff (window : ℕ → Set ℝ) (budget : ℝ) (n : ℕ) :
    (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
  fun p => if Process.Path.InRestartedWindows 0 window p.1 ∧
    ∀ j : Fin n, p.2 j ≤ budget then 1 else 0

/-- The shifted tail event at the restart position `z`: the corridor from time
`p+1` to `n`, the sibling budget on the tail, and the terminal window at time
`n`. This is the source's
`P̂_z(V(w_j) ∈ I^{(n)}_{j+p}, ξ(w_j) ≤ δ a_n, j ≤ n-p)` with the terminal
restriction included. -/
def tailEntrance (p n : ℕ) (z terminalLower budget : ℝ)
    (lower upper : ℕ → ℝ) : Set (Fin (n - p) → ℝ × ℝ) :=
  {t | (∀ j : Fin (n - p),
        z + blockFirstSum t (j.val + 1) ∈
          Set.Icc (lower (p + (j.val + 1))) (upper (p + (j.val + 1)))) ∧
      (∀ j : Fin (n - p), (t j).2 ≤ budget) ∧
      terminalLower ≤ z + blockFirstSum t (n - p)}

/-- The tail event is jointly measurable in the restart position and the tail
increments. -/
theorem measurableSet_tailEntrance_joint (p n : ℕ) (terminalLower budget : ℝ)
    (lower upper : ℕ → ℝ) :
    MeasurableSet {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
      q.2 ∈ tailEntrance p n q.1 terminalLower budget lower upper} := by
  have hcorr : MeasurableSet (⋂ j : Fin (n - p),
      {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
        q.1 + blockFirstSum q.2 (j.val + 1) ∈
          Set.Icc (lower (p + (j.val + 1))) (upper (p + (j.val + 1)))}) :=
    MeasurableSet.iInter fun j =>
      measurableSet_Icc.preimage
        (measurable_fst.add ((measurable_blockFirstSum (j.val + 1)).comp measurable_snd))
  have hmark : MeasurableSet (⋂ j : Fin (n - p),
      {q : ℝ × (Fin (n - p) → ℝ × ℝ) | (q.2 j).2 ≤ budget}) :=
    MeasurableSet.iInter fun j =>
      measurableSet_le
        (f := fun q : ℝ × (Fin (n - p) → ℝ × ℝ) => (q.2 j).2)
        (by fun_prop)
        (g := fun _ : ℝ × (Fin (n - p) → ℝ × ℝ) => budget) measurable_const
  have hterm : MeasurableSet {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
      terminalLower ≤ q.1 + blockFirstSum q.2 (n - p)} :=
    measurableSet_le measurable_const
      (measurable_fst.add ((measurable_blockFirstSum (n - p)).comp measurable_snd))
  have hEq : {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
      q.2 ∈ tailEntrance p n q.1 terminalLower budget lower upper} =
      (⋂ j : Fin (n - p),
        {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
          q.1 + blockFirstSum q.2 (j.val + 1) ∈
            Set.Icc (lower (p + (j.val + 1))) (upper (p + (j.val + 1)))}) ∩
      ((⋂ j : Fin (n - p), {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
          (q.2 j).2 ≤ budget}) ∩
        {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
          terminalLower ≤ q.1 + blockFirstSum q.2 (n - p)}) := by
    ext q
    simp only [tailEntrance, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  exact hcorr.inter (hmark.inter hterm)

/-- The tail event at a fixed restart position is measurable. -/
theorem measurableSet_tailEntrance (p n : ℕ) (z terminalLower budget : ℝ)
    (lower upper : ℕ → ℝ) :
    MeasurableSet (tailEntrance p n z terminalLower budget lower upper) :=
  (measurableSet_tailEntrance_joint p n terminalLower budget lower upper).preimage
    (measurable_const.prodMk measurable_id)

/-- The prefix box event is measurable in the first `p` coordinates. -/
private theorem measurableSet_prefixBox_coordinates (p : ℕ) (x y markBound : ℝ) :
    MeasurableSet (Set.pi Set.univ (fun _ : Fin p => prefixBox x y markBound)) :=
  MeasurableSet.pi Set.countable_univ fun _ _ =>
    measurableSet_Icc.prod measurableSet_Iic

/-- The source marked event is the intersection of the restarted corridor, the
terminal window and the sibling budget. -/
theorem sourceMarkedEntrance_eq_restartedWindows (n : ℕ) (a budget terminalLower : ℝ)
    (lower upper : ℕ → ℝ) :
    sourceMarkedEntrance n a budget terminalLower lower upper =
      {s : ℕ → ℝ × ℝ |
        Process.Path.InRestartedWindows 0 (sourceMarkedWindow n a terminalLower lower upper)
            (ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)) ∧
          ∀ j : Fin n, (s j).2 ≤ budget} := by
  ext s
  constructor
  · rintro ⟨hcorr, hmark, hterm⟩
    refine ⟨?_, fun j => hmark j.val j.isLt⟩
    intro k
    have hk : (k : ℕ) ≤ n := by omega
    have hanchor : Process.Path.restartAnchor 0 (k : ℕ) = 0 := by
      simp [Process.Path.restartAnchor]
    simp only [hanchor, sourceMarkedWindow, Set.mem_ofPred_eq,
      ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
      add_zero, add_sub_cancel_left]
    by_cases hkn : (k : ℕ) = n
    · simp only [hkn, ↓reduceIte]
      exact ⟨max_le (hcorr n le_rfl).1 hterm, (hcorr n le_rfl).2⟩
    · simp only [hkn, ↓reduceIte]
      exact hcorr (k : ℕ) hk
  · rintro ⟨hcorr, hmark⟩
    have hanchor : ∀ k : ℕ, Process.Path.restartAnchor 0 k = 0 := fun k => by
      simp [Process.Path.restartAnchor]
    have hbound (k : ℕ) (hk : k ≤ n) :
        a + AdditivePath.displacement k (fun i => (s i).1) ∈
          Set.Icc (if k = n then max (lower n) terminalLower else lower k)
            (if k = n then upper n else upper k) := by
      have h := hcorr ⟨k, by omega⟩
      simpa only [hanchor k, sourceMarkedWindow, Set.mem_ofPred_eq,
        ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
        add_zero, add_sub_cancel_left] using h
    refine ⟨?_, fun k hk => hmark ⟨k, hk⟩, ?_⟩
    · intro k hk
      have h := hbound k hk
      by_cases hkn : k = n
      · simp only [hkn, ↓reduceIte] at h ⊢
        exact ⟨(max_le_iff.mp h.1).1, h.2⟩
      · simp only [hkn, ↓reduceIte] at h ⊢
        exact h
    · have h := hbound n le_rfl
      simp only [↓reduceIte] at h
      exact (max_le_iff.mp h.1).2

/-- The sum of the first `p` increments as a finite sum over `Fin p`; this is
the restart position increment used by `markedEntranceProbability_ge`. -/
private theorem displacement_eq_finSum {p : ℕ} (u : Fin p → ℝ × ℝ) :
    AdditivePath.displacement p (fun i => if h : i < p then (u ⟨i, h⟩).1 else 0) =
      ∑ i : Fin p, (u i).1 := by
  rw [AdditivePath.displacement,
    ← Fin.sum_univ_eq_sum_range (fun i => if h : i < p then (u ⟨i, h⟩).1 else 0) p]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Floor-restart marked probability estimate. The number `s` is a uniform
lower bound for the probability of **each** shifted tail event: it bounds
`P̂_z(tailEntrance)` from below for every restart position `z ∈ [zL,zU]`, exactly
as the source's `inf_z`. It is not required to be the probability of a common
event contained in all the shifted events.

The one-step box `[x,y]` is a box of increments; the initial position `a` is a
separate parameter and only translates the corridor. -/
theorem markedEntranceProbability_ge
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {a x y markBound zL zU terminalLower budget : ℝ}
    (hmark : markBound ≤ budget)
    {p n : ℕ} (hp : p ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) => ν))
        (tailEntrance p n z terminalLower budget lower upper)) :
    (ν (prefixBox x y markBound)) ^ p * s ≤
      iidSequenceLaw ν (sourceMarkedEntrance n a budget terminalLower lower upper) := by
  let box := prefixBox x y markBound
  let A : Set (Fin p → ℝ × ℝ) := Set.pi Set.univ (fun _ : Fin p => box)
  let f := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 p
  let g := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) p (n - p)
  let Z : (Fin p → ℝ × ℝ) → ℝ := fun u => a + ∑ i : Fin p, (u i).1
  let T : ℝ → Set (Fin (n - p) → ℝ × ℝ) :=
    fun z => tailEntrance p n z terminalLower budget lower upper
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Iic
  have hA : MeasurableSet A := measurableSet_prefixBox_coordinates p x y markBound
  have hpreEq : f ⁻¹' A = {s : ℕ → ℝ × ℝ | ∀ k < p, s k ∈ box} := by
    ext s
    simp [A, f, Combinatorics.Sequence.blockCoordinates, Fin.forall_iff]
  have hpreMass : iidSequenceLaw ν {s : ℕ → ℝ × ℝ | ∀ k < p, s k ∈ box} =
      (ν box) ^ p := by
    simpa [box] using iidSequenceLaw_measure_forall_lt ν box hbox p
  have hAmass : (Measure.pi (fun _ : Fin p => ν)) A = (ν box) ^ p := by
    rw [← iidSequenceLaw_measure_blockCoordinates_preimage_eq_pi ν 0 p A hA, hpreEq]
    exact hpreMass
  have hZ : Measurable Z := by
    dsimp only [Z]
    exact measurable_const.add
      (Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i))
  have hT : MeasurableSet {q : ℝ × (Fin (n - p) → ℝ × ℝ) | q.2 ∈ T q.1} :=
    measurableSet_tailEntrance_joint p n terminalLower budget lower upper
  have hmem_of (u : Fin p → ℝ × ℝ) (hu : u ∈ A) (i : Fin p) : u i ∈ box :=
    (Set.mem_pi.mp hu) i (Set.mem_univ i)
  have hZrange (u : Fin p → ℝ × ℝ) (hu : u ∈ A) :
      Z u ∈ Set.Icc (a + p * x) (a + p * y) := by
    have hcoord (i : Fin p) : (u i).1 ∈ Set.Icc x y :=
      (Set.mem_prod.mp (hmem_of u hu i)).1
    constructor
    · have hle : (p : ℝ) * x ≤ ∑ i : Fin p, (u i).1 := by
        calc (p : ℝ) * x = ∑ _i : Fin p, x := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ i : Fin p, (u i).1 :=
              Finset.sum_le_sum fun i _ => (hcoord i).1
      dsimp only [Z]
      linarith
    · have hle : ∑ i : Fin p, (u i).1 ≤ (p : ℝ) * y := by
        calc ∑ i : Fin p, (u i).1 ≤ ∑ _i : Fin p, y :=
              Finset.sum_le_sum fun i _ => (hcoord i).2
          _ = (p : ℝ) * y := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [Z]
      linarith
  have hsA : ∀ u ∈ A, s ≤ (Measure.pi (fun _ : Fin (n - p) => ν)) (T (Z u)) :=
    fun u hu => hs (Z u) (hrange (hZrange u hu))
  have hsection :=
    iidSequenceLaw_measure_prefix_inter_blockShifted_ge ν A hA Z hZ T hT s hsA
  have hsubset : {ω : ℕ → ℝ × ℝ |
      f ω ∈ A ∧ g ω ∈ T (Z (f ω))} ⊆
      sourceMarkedEntrance n a budget terminalLower lower upper := by
    rintro s ⟨hA_mem, hT_mem⟩
    have hmemA (i : Fin p) : (f s) i ∈ box := hmem_of (f s) hA_mem i
    have hstep (i : Fin p) : ((f s) i).1 ∈ Set.Icc x y :=
      (Set.mem_prod.mp (hmemA i)).1
    have hmarkStep (i : Fin p) : ((f s) i).2 ≤ markBound :=
      Set.mem_Iic.mp (Set.mem_prod.mp (hmemA i)).2
    have hcoord (i : Fin p) : (f s) i = s i := by
      simp [f, Combinatorics.Sequence.blockCoordinates]
    have hZfs : Z (f s) = a + AdditivePath.displacement p (fun i => (s i).1) := by
      dsimp only [Z]
      congr 1
      rw [AdditivePath.displacement,
        ← Fin.sum_univ_eq_sum_range (fun i => (s i).1) p]
      exact Finset.sum_congr rfl fun i _ => by
        simp [f, Combinatorics.Sequence.blockCoordinates]
    rw [hZfs] at hT_mem
    have hsumBounds (k : ℕ) (hk : k ≤ p) :
        (k : ℝ) * x ≤ AdditivePath.displacement k (fun i => (s i).1) ∧
          AdditivePath.displacement k (fun i => (s i).1) ≤ (k : ℝ) * y := by
      constructor
      · calc (k : ℝ) * x = ∑ _i ∈ Finset.range k, x := by
              simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ i ∈ Finset.range k, (s i).1 :=
              Finset.sum_le_sum fun i hi => by
                have hip : i < p := by
                  have := Finset.mem_range.mp hi
                  omega
                have h := (Set.mem_Icc.mp (hstep ⟨i, hip⟩)).1
                simpa [hcoord ⟨i, hip⟩] using h
          _ = AdditivePath.displacement k (fun i => (s i).1) := rfl
      · calc AdditivePath.displacement k (fun i => (s i).1)
              = ∑ i ∈ Finset.range k, (s i).1 := rfl
          _ ≤ ∑ _i ∈ Finset.range k, y :=
              Finset.sum_le_sum fun i hi => by
                have hip : i < p := by
                  have := Finset.mem_range.mp hi
                  omega
                have h := (Set.mem_Icc.mp (hstep ⟨i, hip⟩)).2
                simpa [hcoord ⟨i, hip⟩] using h
          _ = (k : ℝ) * y := by simp [Finset.sum_const, mul_comm]
    have hblockEqAux (m : ℕ) (hm : m ≤ n - p) :
        blockFirstSum (g s) m = AdditivePath.blockSum p m (fun i => (s i).1) := by
      rw [blockFirstSum, AdditivePath.displacement,
        AdditivePath.blockSum_eq_displacement_natAdd, AdditivePath.displacement]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n - p := by
        have := Finset.mem_range.mp hi
        omega
      simp [g, Combinatorics.Sequence.blockCoordinates, hi']
    have hdispAux (m : ℕ) (hm : m ≤ n - p) :
        AdditivePath.displacement (p + m) (fun i => (s i).1) =
          AdditivePath.displacement p (fun i => (s i).1) +
            AdditivePath.blockSum p m (fun i => (s i).1) := by
      rw [AdditivePath.displacement_add, AdditivePath.blockSum_eq_displacement_natAdd]
    have hcorridor (k : ℕ) (hk : k ≤ n) :
        a + AdditivePath.displacement k (fun i => (s i).1) ∈
          Set.Icc (lower k) (upper k) := by
      by_cases hkp : k ≤ p
      · exact hprefix k hkp ⟨by linarith [(hsumBounds k hkp).1],
          by linarith [(hsumBounds k hkp).2]⟩
      · have hpk : p < k := Nat.lt_of_not_ge hkp
        let m := k - p
        have hmpos : 0 < m := by omega
        have hmn : m ≤ n - p := by omega
        have hkEq : p + m = k := by omega
        let j : Fin (n - p) := ⟨m - 1, by omega⟩
        have hjval : j.val + 1 = m := by dsimp [j]; omega
        have htTail := hT_mem.1 j
        rw [hjval, hkEq] at htTail
        have hblockEq := hblockEqAux m hmn
        have hdisp : AdditivePath.displacement k (fun i => (s i).1) =
            AdditivePath.displacement p (fun i => (s i).1) +
              AdditivePath.blockSum p m (fun i => (s i).1) := by
          rw [show k = p + m by omega]
          exact hdispAux m hmn
        rw [hblockEq] at htTail
        rw [hdisp, ← add_assoc]
        exact htTail
    refine ⟨hcorridor, ?_, ?_⟩
    · intro k hk
      by_cases hkp : k < p
      · have h1 : (s k).2 ≤ markBound := by
          have := hmarkStep ⟨k, hkp⟩
          simpa [hcoord ⟨k, hkp⟩] using this
        exact h1.trans hmark
      · have hpk : p ≤ k := Nat.le_of_not_gt hkp
        have hklt : k - p < n - p := by omega
        have h := hT_mem.2.1 (⟨k - p, hklt⟩ : Fin (n - p))
        have hg : (g s) ⟨k - p, hklt⟩ = s k := by
          simp [g, Combinatorics.Sequence.blockCoordinates, show p + (k - p) = k by omega]
        rwa [hg] at h
    · have h := hT_mem.2.2
      have hZeq : (a + AdditivePath.displacement p (fun i => (s i).1)) +
          blockFirstSum (g s) (n - p) =
          a + AdditivePath.displacement n (fun i => (s i).1) := by
        have hblockEq := hblockEqAux (n - p) le_rfl
        have hdisp := hdispAux (n - p) le_rfl
        rw [show p + (n - p) = n by omega] at hdisp
        rw [hblockEq]
        linarith [hdisp]
      rwa [hZeq] at h
  calc
    (ν (prefixBox x y markBound)) ^ p * s
        = (Measure.pi (fun _ : Fin p => ν)) A * s := by rw [hAmass]
    _ ≤ (iidSequenceLaw ν) {ω : ℕ → ℝ × ℝ | f ω ∈ A ∧ g ω ∈ T (Z (f ω))} := hsection
    _ ≤ (iidSequenceLaw ν) (sourceMarkedEntrance n a budget terminalLower lower upper) :=
      measure_mono hsubset

/-- The floor-restart estimate at the source's restart index `p = ⌊ε a_n⌋`. The
number `a_n` is the spatial scale of the source; the hypothesis
`⌊ε a_n⌋ ≤ n` is the eventual floor-restart bound that the source obtains from
`a_n = o(n)`. This states the actual relation between the otherwise arbitrary
restart `p` of `markedEntranceProbability_ge` and the source's `⌊ε a_n⌋`. -/
theorem markedEntranceProbability_ge_floor
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {a x y markBound zL zU terminalLower budget : ℝ}
    (hmark : markBound ≤ budget)
    (scale : ℕ → ℝ) (ε : ℝ) {n : ℕ}
    (hp : Nat.floor (ε * scale n) ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ Nat.floor (ε * scale n), Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + (Nat.floor (ε * scale n) : ℝ) * x)
      (a + (Nat.floor (ε * scale n) : ℝ) * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - Nat.floor (ε * scale n)) => ν))
        (tailEntrance (Nat.floor (ε * scale n)) n z terminalLower budget lower upper)) :
    (ν (prefixBox x y markBound)) ^ (Nat.floor (ε * scale n)) * s ≤
      iidSequenceLaw ν (sourceMarkedEntrance n a budget terminalLower lower upper) :=
  markedEntranceProbability_ge ν hmark hp lower upper hprefix hrange s hs

/-- Source first-moment lower estimate at the floor restart: combine the
floor-restart probability estimate with the marked many-to-one exponential
bound. The right side is the actual marked path-count first moment on the
restarted corridor event, which carries both the terminal window and the
sibling budget. -/
theorem lintegral_relativeMarkedPathCount_ge_of_markedEntrance
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {a x y markBound zL zU terminalLower budget : ℝ}
    (hmark : markBound ≤ budget)
    {p n : ℕ} (hp : p ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (tailEntrance p n z terminalLower budget lower upper))
    (d : ℝ) :
    ENNReal.ofReal (Real.exp (terminalLower - a)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
            (prefixBox x y markBound) ^ p * s)
      ≤ ∫⁻ t, State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedMarkedPayoff
            (sourceMarkedWindow n a terminalLower lower upper) budget n) t
          ∂State.treeKernel (offspringKernel φ μ) (some a) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  have hprob : (ν (prefixBox x y markBound)) ^ p * s ≤
      iidSequenceLaw ν (sourceMarkedEntrance n a budget terminalLower lower upper) :=
    @markedEntranceProbability_ge ν
      (tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ))
      a x y markBound zL zU terminalLower budget hmark p n hp lower upper hprefix hrange s hs
  have hterminal : ∀ s : ℕ → ℝ × ℝ,
      Process.Path.InRestartedWindows 0 (sourceMarkedWindow n a terminalLower lower upper)
          (ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)) →
        terminalLower ≤ ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)
          ⟨n, Nat.lt_succ_self n⟩ := by
    intro s hs
    have h := hs ⟨n, Nat.lt_succ_self n⟩
    have hanchor : Process.Path.restartAnchor 0 n = 0 := by
      simp [Process.Path.restartAnchor]
    simp only [hanchor, sourceMarkedWindow, Set.mem_ofPred_eq,
      ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
      add_zero, add_sub_cancel_left, ↓reduceIte] at h
    rw [ProbabilityTheory.RandomWalk.history_apply]
    exact (max_le_iff.mp h.1).2
  have hexp := lintegral_relativeMarkedPathCount_ge φ μ hb a d n 0
    (sourceMarkedWindow n a terminalLower lower upper)
    (measurableSet_sourceMarkedWindow n a terminalLower lower upper)
    terminalLower budget hterminal
  calc
    ENNReal.ofReal (Real.exp (terminalLower - a)) *
        (ν (prefixBox x y markBound) ^ p * s)
        ≤ ENNReal.ofReal (Real.exp (terminalLower - a)) *
            (iidSequenceLaw ν)
              (sourceMarkedEntrance n a budget terminalLower lower upper) := by
          gcongr
    _ = ENNReal.ofReal (Real.exp (terminalLower - a)) *
            (iidSequenceLaw ν) {s : ℕ → ℝ × ℝ |
              Process.Path.InRestartedWindows 0
                  (sourceMarkedWindow n a terminalLower lower upper)
                  (ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)) ∧
                ∀ j : Fin n, (s j).2 ≤ budget} := by
          rw [sourceMarkedEntrance_eq_restartedWindows]
    _ ≤ ∫⁻ t, State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedMarkedPayoff
            (sourceMarkedWindow n a terminalLower lower upper) budget n) t
          ∂State.treeKernel (offspringKernel φ μ) (some a) := hexp

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end
