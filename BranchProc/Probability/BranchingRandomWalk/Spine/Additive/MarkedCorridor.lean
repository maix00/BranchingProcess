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
public import BranchProc.Probability.MeasureTheory.Moments.PaleyZygmund
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Spinal
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass

namespace BranchProc

/-!
# Marked corridor probability at a restart

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine.Additive`:

- `blockPartialSum t j` is the zero-based partial sum `∑_{i<j} (t i).1` of a
  finite increment vector, i.e. the `start = 0` block sum of its zero
  extension; `blockPartialSum_eq_blockSum` records that relation to
  `AdditivePath.blockSum`.
- `markedCorridorEvent n a siblingCutoff terminalLower lower upper` is the event that
  the walk started at `a` stays in the corridor `lower k ≤ a + S_k ≤ upper k`
  for every `k ≤ n`, every strict ancestor `k < n` has relative sibling score
  `ξ ≤ siblingCutoff`, and `terminalLower ≤ a + S_n`.
- `oneStepWindow x y stepCutoff` is the one-step window `[x,y] × (-∞,stepCutoff]` of
  increments and relative sibling scores.
- `markedCorridorWindow n a terminalLower lower upper` is the restarted window
  whose time-`n` section enforces `[max (lower n) terminalLower, upper n]`, so
  that `InRestartedWindows` carries the terminal window.
- `measurableSet_markedCorridorWindow` proves every section is measurable.
- `restartedCorridorPayoff window siblingCutoff n` is the payoff of the marked path
  count on the restarted-window event with the sibling cutoff.
- `shiftedCorridor p n z terminalLower siblingCutoff lower upper` is the shifted corridor
  event `z + S_j ∈ [lower (p+j), upper (p+j)]` for `1 ≤ j ≤ n-p`, with the
  sibling cutoff and the terminal window.
- `measurableSet_shiftedCorridor_joint` and `measurableSet_shiftedCorridor` prove
  joint and fixed-`z` measurability.
- `markedCorridorEvent_eq_restartedWindows` identifies the corridor event with
  the restarted-window event and the sibling cutoff.
- `markedCorridorProbability_ge` is the restart estimate
  `ν([x,y]×(-∞,stepCutoff])^p · s ≤ P(markedCorridorEvent)`, where `s` bounds
  from below the probability of **each individual** shifted corridor event,
  `s ≤ P(shiftedCorridor p n z …)` for every `z ∈ [zL,zU]`. The prefix increments
  in `[x,y]` put the restart position in `[zL,zU]`.
- `lintegral_relativeMarkedPathCount_ge_of_markedCorridor` is the resulting
  first-moment lower estimate, obtained from the probability estimate and the
  marked many-to-one exponential bound `lintegral_relativeMarkedPathCount_ge`.

The initial position `a` and the increment lower bound `x` are separate
parameters: `[x,y]` is a box of *increments*, whereas `a` translates the whole
corridor. The restart `p` is a free natural number; the reference's
`p = ⌊ε aₙ⌋` is instantiated at the call site, without a separate wrapper.

This formalizes the restart step in the proof of
B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 3.4, p.10, in the reflected `exp(-V)` orientation. The reference's `inf_z`
is represented by the per-`z` uniform lower bound `s`; it is **not** replaced
by the probability of one event that must hold for every shift, which requires
the corridor to be wider than the restart range and is empty otherwise.
Supplying `s` from the marked Mogul'skiĭ estimate is a separate analytic input.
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

/-- The zero-based partial sum of the first `j` increments of a finite vector,
i.e. the `start = 0` block sum of its zero extension. -/
def blockPartialSum {m : ℕ} (t : Fin m → ℝ × ℝ) (j : ℕ) : ℝ :=
  AdditivePath.displacement j (fun i => if h : i < m then (t ⟨i, h⟩).1 else 0)

private theorem measurable_blockPartialSum {m : ℕ} (j : ℕ) :
    Measurable (fun t : Fin m → ℝ × ℝ => blockPartialSum t j) := by
  unfold blockPartialSum AdditivePath.displacement
  fun_prop

/-- The finite-vector partial sum is the zero-based `AdditivePath.blockSum` of the
zero extension; it introduces no second block-sum object. -/
theorem blockPartialSum_eq_blockSum {m : ℕ} (t : Fin m → ℝ × ℝ) (j : ℕ) :
    blockPartialSum t j =
      AdditivePath.blockSum 0 j (fun i => if h : i < m then (t ⟨i, h⟩).1 else 0) := by
  rw [blockPartialSum, ← AdditivePath.blockSum_zero_start]

/-- The marked corridor event, in reflected coordinates: the absolute
corridor at every time `k ≤ n`, the relative sibling cutoff at every strict
ancestor `k < n`, and the terminal window `terminalLower ≤ V(w_n)`. The initial
position is `a`; it is independent of the one-step increment box `[x,y]` used by
`markedCorridorProbability_ge`. -/
def markedCorridorEvent (n : ℕ) (a siblingCutoff terminalLower : ℝ)
    (lower upper : ℕ → ℝ) : Set (ℕ → ℝ × ℝ) :=
  {s | (∀ k ≤ n, a + AdditivePath.displacement k (fun i => (s i).1) ∈
        Set.Icc (lower k) (upper k)) ∧
      (∀ k < n, (s k).2 ≤ siblingCutoff) ∧
      terminalLower ≤ a + AdditivePath.displacement n (fun i => (s i).1)}

/-- The one-step prefix box `[x,y] × (-∞,stepCutoff]` of increments and relative
sibling scores. -/
def oneStepWindow (x y stepCutoff : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x y ×ˢ Set.Iic stepCutoff

/-- The restarted window whose time-`n` section also enforces the terminal
window `terminalLower ≤ V(w_n)`. -/
def markedCorridorWindow (n : ℕ) (a terminalLower : ℝ) (lower upper : ℕ → ℝ) :
    ℕ → Set ℝ :=
  fun k => {y | a + y ∈ Set.Icc
    (if k = n then max (lower n) terminalLower else lower k)
    (if k = n then upper n else upper k)}

/-- Every window of `markedCorridorWindow` is measurable. -/
theorem measurableSet_markedCorridorWindow (n : ℕ) (a terminalLower : ℝ)
    (lower upper : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (markedCorridorWindow n a terminalLower lower upper k) :=
  measurableSet_Icc.preimage (by fun_prop : Measurable (fun y : ℝ => a + y))

/-- The restarted marked payoff of the many-to-one count: the indicator of the
restarted-window event together with the sibling cutoff. -/
noncomputable def restartedCorridorPayoff (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (n : ℕ) :
    (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
  fun p => if Process.Path.InRestartedWindows 0 window p.1 ∧
    ∀ j : Fin n, p.2 j ≤ siblingCutoff then 1 else 0

/-- The shifted corridor event at the restart position `z`: the corridor from time
`p+1` to `n`, the sibling cutoff on the tail, and the terminal window at time
`n`. This is the reference's
`P̂_z(V(w_j) ∈ I^{(n)}_{j+p}, ξ(w_j) ≤ δ a_n, j ≤ n-p)` with the terminal
restriction included. -/
def shiftedCorridor (p n : ℕ) (z terminalLower siblingCutoff : ℝ)
    (lower upper : ℕ → ℝ) : Set (Fin (n - p) → ℝ × ℝ) :=
  {t | (∀ j : Fin (n - p),
        z + blockPartialSum t (j.val + 1) ∈
          Set.Icc (lower (p + (j.val + 1))) (upper (p + (j.val + 1)))) ∧
      (∀ j : Fin (n - p), (t j).2 ≤ siblingCutoff) ∧
      terminalLower ≤ z + blockPartialSum t (n - p)}

/-- The shifted corridor event is jointly measurable in the restart position and the tail
increments. -/
theorem measurableSet_shiftedCorridor_joint (p n : ℕ) (terminalLower siblingCutoff : ℝ)
    (lower upper : ℕ → ℝ) :
    MeasurableSet {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
      q.2 ∈ shiftedCorridor p n q.1 terminalLower siblingCutoff lower upper} := by
  have hcorr : MeasurableSet (⋂ j : Fin (n - p),
      {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
        q.1 + blockPartialSum q.2 (j.val + 1) ∈
          Set.Icc (lower (p + (j.val + 1))) (upper (p + (j.val + 1)))}) :=
    MeasurableSet.iInter fun j =>
      measurableSet_Icc.preimage
        (measurable_fst.add ((measurable_blockPartialSum (j.val + 1)).comp measurable_snd))
  have hmark : MeasurableSet (⋂ j : Fin (n - p),
      {q : ℝ × (Fin (n - p) → ℝ × ℝ) | (q.2 j).2 ≤ siblingCutoff}) :=
    MeasurableSet.iInter fun j =>
      measurableSet_le
        (f := fun q : ℝ × (Fin (n - p) → ℝ × ℝ) => (q.2 j).2)
        (by fun_prop)
        (g := fun _ : ℝ × (Fin (n - p) → ℝ × ℝ) => siblingCutoff) measurable_const
  have hterm : MeasurableSet {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
      terminalLower ≤ q.1 + blockPartialSum q.2 (n - p)} :=
    measurableSet_le measurable_const
      (measurable_fst.add ((measurable_blockPartialSum (n - p)).comp measurable_snd))
  have hEq : {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
      q.2 ∈ shiftedCorridor p n q.1 terminalLower siblingCutoff lower upper} =
      (⋂ j : Fin (n - p),
        {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
          q.1 + blockPartialSum q.2 (j.val + 1) ∈
            Set.Icc (lower (p + (j.val + 1))) (upper (p + (j.val + 1)))}) ∩
      ((⋂ j : Fin (n - p), {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
          (q.2 j).2 ≤ siblingCutoff}) ∩
        {q : ℝ × (Fin (n - p) → ℝ × ℝ) |
          terminalLower ≤ q.1 + blockPartialSum q.2 (n - p)}) := by
    ext q
    simp only [shiftedCorridor, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  exact hcorr.inter (hmark.inter hterm)

/-- The shifted corridor event at a fixed restart position is measurable. -/
theorem measurableSet_shiftedCorridor (p n : ℕ) (z terminalLower siblingCutoff : ℝ)
    (lower upper : ℕ → ℝ) :
    MeasurableSet (shiftedCorridor p n z terminalLower siblingCutoff lower upper) :=
  (measurableSet_shiftedCorridor_joint p n terminalLower siblingCutoff lower upper).preimage
    (measurable_const.prodMk measurable_id)

/-- The prefix box event is measurable in the first `p` coordinates. -/
private theorem measurableSet_oneStepWindow_coordinates (p : ℕ) (x y stepCutoff : ℝ) :
    MeasurableSet (Set.pi Set.univ (fun _ : Fin p => oneStepWindow x y stepCutoff)) :=
  MeasurableSet.pi Set.countable_univ fun _ _ =>
    measurableSet_Icc.prod measurableSet_Iic

/-- The marked corridor event is the intersection of the restarted corridor, the
terminal window and the sibling cutoff. -/
theorem markedCorridorEvent_eq_restartedWindows (n : ℕ) (a siblingCutoff terminalLower : ℝ)
    (lower upper : ℕ → ℝ) :
    markedCorridorEvent n a siblingCutoff terminalLower lower upper =
      {s : ℕ → ℝ × ℝ |
        Process.Path.InRestartedWindows 0 (markedCorridorWindow n a terminalLower lower upper)
            (ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)) ∧
          ∀ j : Fin n, (s j).2 ≤ siblingCutoff} := by
  ext s
  constructor
  · rintro ⟨hcorr, hmark, hterm⟩
    refine ⟨?_, fun j => hmark j.val j.isLt⟩
    intro k
    have hk : (k : ℕ) ≤ n := by omega
    have hanchor : Process.Path.restartAnchor 0 (k : ℕ) = 0 := by
      simp [Process.Path.restartAnchor]
    simp only [hanchor, markedCorridorWindow, Set.mem_ofPred_eq,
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
      simpa only [hanchor k, markedCorridorWindow, Set.mem_ofPred_eq,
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
the restart position increment used by `markedCorridorProbability_ge`. -/
private theorem displacement_eq_finSum {p : ℕ} (u : Fin p → ℝ × ℝ) :
    AdditivePath.displacement p (fun i => if h : i < p then (u ⟨i, h⟩).1 else 0) =
      ∑ i : Fin p, (u i).1 := by
  rw [AdditivePath.displacement,
    ← Fin.sum_univ_eq_sum_range (fun i => if h : i < p then (u ⟨i, h⟩).1 else 0) p]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Restart marked-corridor probability estimate. The number `s` is a uniform
lower bound for the probability of **each** shifted corridor event: it bounds
`P̂_z(shiftedCorridor)` from below for every restart position `z ∈ [zL,zU]`, exactly
as the reference's `inf_z`. It is not required to be the probability of a common
event contained in all the shifted events.

The one-step window `[x,y]` is a window of increments; the initial position `a` is a
separate parameter and only translates the corridor. -/
theorem markedCorridorProbability_ge
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {a x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p n : ℕ} (hp : p ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) => ν))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper)) :
    (ν (oneStepWindow x y stepCutoff)) ^ p * s ≤
      iidSequenceLaw ν (markedCorridorEvent n a siblingCutoff terminalLower lower upper) := by
  let box := oneStepWindow x y stepCutoff
  let A : Set (Fin p → ℝ × ℝ) := Set.pi Set.univ (fun _ : Fin p => box)
  let f := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 p
  let g := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) p (n - p)
  let Z : (Fin p → ℝ × ℝ) → ℝ := fun u => a + ∑ i : Fin p, (u i).1
  let T : ℝ → Set (Fin (n - p) → ℝ × ℝ) :=
    fun z => shiftedCorridor p n z terminalLower siblingCutoff lower upper
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Iic
  have hA : MeasurableSet A := measurableSet_oneStepWindow_coordinates p x y stepCutoff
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
    measurableSet_shiftedCorridor_joint p n terminalLower siblingCutoff lower upper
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
  let C : Set ((Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ)) :=
    {q | q.1 ∈ A ∧ q.2 ∈ T (Z q.1)}
  have hC : MeasurableSet C := by
    have h1 : MeasurableSet {q : (Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ) | q.1 ∈ A} :=
      hA.preimage measurable_fst
    have h2 : MeasurableSet {q : (Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ) |
        q.2 ∈ T (Z q.1)} := by
      have hEq : {q : (Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ) | q.2 ∈ T (Z q.1)} =
          (fun q : (Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ) => (Z q.1, q.2)) ⁻¹'
            {q : ℝ × (Fin (n - p) → ℝ × ℝ) | q.2 ∈ T q.1} := by
        ext q
        simp
      rw [hEq]
      exact hT.preimage ((hZ.comp measurable_fst).prodMk measurable_snd)
    have hCeq : C = {q : (Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ) | q.1 ∈ A} ∩
        {q : (Fin p → ℝ × ℝ) × (Fin (n - p) → ℝ × ℝ) | q.2 ∈ T (Z q.1)} := by
      ext q
      simp [C]
    rw [hCeq]
    exact h1.inter h2
  have hsA : ∀ u ∈ A, s ≤ (Measure.pi (fun _ : Fin (n - p) => ν)) (Prod.mk u ⁻¹' C) := by
    intro u hu
    have hsec : Prod.mk u ⁻¹' C = T (Z u) := by
      ext t
      simp [C, hu]
    rw [hsec]
    exact hs (Z u) (hrange (hZrange u hu))
  have hsection :=
    iidSequenceLaw_measure_blockPair_preimage_ge ν A C hA hC s hsA
  have hpairSet : (fun ω : ℕ → ℝ × ℝ => (f ω, g ω)) ⁻¹' C =
      {ω : ℕ → ℝ × ℝ | f ω ∈ A ∧ g ω ∈ T (Z (f ω))} := by
    ext ω
    simp [C]
  rw [hpairSet] at hsection
  have hsubset : {ω : ℕ → ℝ × ℝ |
      f ω ∈ A ∧ g ω ∈ T (Z (f ω))} ⊆
      markedCorridorEvent n a siblingCutoff terminalLower lower upper := by
    rintro s ⟨hA_mem, hT_mem⟩
    have hmemA (i : Fin p) : (f s) i ∈ box := hmem_of (f s) hA_mem i
    have hstep (i : Fin p) : ((f s) i).1 ∈ Set.Icc x y :=
      (Set.mem_prod.mp (hmemA i)).1
    have hmarkStep (i : Fin p) : ((f s) i).2 ≤ stepCutoff :=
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
        blockPartialSum (g s) m = AdditivePath.blockSum p m (fun i => (s i).1) := by
      rw [blockPartialSum, AdditivePath.displacement,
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
      · have h1 : (s k).2 ≤ stepCutoff := by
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
          blockPartialSum (g s) (n - p) =
          a + AdditivePath.displacement n (fun i => (s i).1) := by
        have hblockEq := hblockEqAux (n - p) le_rfl
        have hdisp := hdispAux (n - p) le_rfl
        rw [show p + (n - p) = n by omega] at hdisp
        rw [hblockEq]
        linarith [hdisp]
      rwa [hZeq] at h
  calc
    (ν (oneStepWindow x y stepCutoff)) ^ p * s
        = (Measure.pi (fun _ : Fin p => ν)) A * s := by rw [hAmass]
    _ ≤ (iidSequenceLaw ν) {ω : ℕ → ℝ × ℝ | f ω ∈ A ∧ g ω ∈ T (Z (f ω))} := hsection
    _ ≤ (iidSequenceLaw ν) (markedCorridorEvent n a siblingCutoff terminalLower lower upper) :=
      measure_mono hsubset

/-- First-moment lower estimate at the restart: combine the
restart probability estimate with the marked many-to-one exponential
bound. The right side is the actual marked path-count first moment on the
restarted corridor event, which carries both the terminal window and the
sibling cutoff. -/
theorem lintegral_relativeMarkedPathCount_ge_of_markedCorridor
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {a x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p n : ℕ} (hp : p ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper))
    (d : ℝ) :
    ENNReal.ofReal (Real.exp (terminalLower - a)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
            (oneStepWindow x y stepCutoff) ^ p * s)
      ≤ ∫⁻ t, State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedCorridorPayoff
            (markedCorridorWindow n a terminalLower lower upper) siblingCutoff n) t
          ∂State.treeKernel (offspringKernel φ μ) (some a) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  have hprob : (ν (oneStepWindow x y stepCutoff)) ^ p * s ≤
      iidSequenceLaw ν (markedCorridorEvent n a siblingCutoff terminalLower lower upper) :=
    @markedCorridorProbability_ge ν
      (tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ))
      a x y stepCutoff zL zU terminalLower siblingCutoff hmark p n hp lower upper hprefix hrange s hs
  have hterminal : ∀ s : ℕ → ℝ × ℝ,
      Process.Path.InRestartedWindows 0 (markedCorridorWindow n a terminalLower lower upper)
          (ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)) →
        terminalLower ≤ ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)
          ⟨n, Nat.lt_succ_self n⟩ := by
    intro s hs
    have h := hs ⟨n, Nat.lt_succ_self n⟩
    have hanchor : Process.Path.restartAnchor 0 n = 0 := by
      simp [Process.Path.restartAnchor]
    simp only [hanchor, markedCorridorWindow, Set.mem_ofPred_eq,
      ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
      add_zero, add_sub_cancel_left, ↓reduceIte] at h
    rw [ProbabilityTheory.RandomWalk.history_apply]
    exact (max_le_iff.mp h.1).2
  have hexp := lintegral_relativeMarkedPathCount_ge φ μ hb a d n 0
    (markedCorridorWindow n a terminalLower lower upper)
    (measurableSet_markedCorridorWindow n a terminalLower lower upper)
    terminalLower siblingCutoff hterminal
  calc
    ENNReal.ofReal (Real.exp (terminalLower - a)) *
        (ν (oneStepWindow x y stepCutoff) ^ p * s)
        ≤ ENNReal.ofReal (Real.exp (terminalLower - a)) *
            (iidSequenceLaw ν)
              (markedCorridorEvent n a siblingCutoff terminalLower lower upper) := by
          gcongr
    _ = ENNReal.ofReal (Real.exp (terminalLower - a)) *
            (iidSequenceLaw ν) {s : ℕ → ℝ × ℝ |
              Process.Path.InRestartedWindows 0
                  (markedCorridorWindow n a terminalLower lower upper)
                  (ProbabilityTheory.RandomWalk.history n a (fun j => (s j).1)) ∧
                ∀ j : Fin n, (s j).2 ≤ siblingCutoff} := by
          rw [markedCorridorEvent_eq_restartedWindows]
    _ ≤ ∫⁻ t, State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedCorridorPayoff
            (markedCorridorWindow n a terminalLower lower upper) siblingCutoff n) t
          ∂State.treeKernel (offspringKernel φ μ) (some a) := hexp

/-- Marked-entry first moment combined with Paley--Zygmund: the squared
normalized marked-corridor entrance count, divided by any upper bound on the
second moment, is at most the probability that the marked path count is
nonzero. The second-moment bound is a hypothesis, supplied later by the
finite-bin aggregation. -/
theorem measure_markedPathCount_ne_zero_ge_of_markedCorridor
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {a x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p n : ℕ} (hp : p ≤ n) (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper))
    (d : ℝ)
    (hmeas : Measurable (State.markedPathCount d
      (relativeSpinalWeight (ι := ι) realPotential) n
      (restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
        siblingCutoff n)))
    (second : ℝ≥0∞)
    (hsecond : (∫⁻ t, (State.markedPathCount d
      (relativeSpinalWeight (ι := ι) realPotential) n
      (restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
        siblingCutoff n) t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some a)) ≤ second)
    (hsecond_top : second ≠ ∞) :
    (ENNReal.ofReal (Real.exp (terminalLower - a)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
          (oneStepWindow x y stepCutoff) ^ p * s)) ^ 2 / second ≤
      (State.treeKernel (offspringKernel φ μ) (some a))
        {t | State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
            siblingCutoff n) t ≠ 0} := by
  have hfirst := lintegral_relativeMarkedPathCount_ge_of_markedCorridor φ μ hb hmark hp
    lower upper hprefix hrange s hs d
  exact sq_div_le_measure_ne_zero_of_first_moment_ge (State.treeKernel (offspringKernel φ μ) (some a))
    (State.markedPathCount d (relativeSpinalWeight (ι := ι) realPotential) n
      (restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
        siblingCutoff n))
    hmeas (ENNReal.ofReal (Real.exp (terminalLower - a)) *
      ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (oneStepWindow x y stepCutoff) ^ p * s)) second hfirst hsecond hsecond_top

/-- The marked-corridor entrance first moment, compared against the
`pathGeneration` first moment with the corridor test alone. Dropping the
reproductive cutoff only enlarges the payoff, so the marked capture bound
carries over to the unmarked field count. -/
theorem markedCorridorFirstMoment_le_pathGeneration
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {a x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p n : ℕ} (hp : p ≤ n) (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper))
    (d : ℝ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (hFG : ∀ (h : Fin (n + 1) → ℝ) (m : Fin n → ℝ),
      restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
        siblingCutoff n (h, m) ≤ G h) :
    ENNReal.ofReal (Real.exp (terminalLower - a)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
          (oneStepWindow x y stepCutoff) ^ p * s)
      ≤ ∫⁻ field, pathGeneration φ n G a field ∂offspringFieldLaw μ := by
  refine (lintegral_relativeMarkedPathCount_ge_of_markedCorridor φ μ hb hmark hp
    lower upper hprefix hrange s hs d).trans ?_
  exact lintegral_markedPathCount_le_pathGeneration φ μ a d
    (relativeSpinalWeight (ι := ι) realPotential) n
    (restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
      siblingCutoff n) hG hFG

/-- Final survival assembly: the marked-corridor entrance first moment together
with the exact spinal MRCA second moment bound gives a Paley--Zygmund lower
bound for the unmarked `pathGeneration` count. The second-moment input is the
right-hand side of `lintegral_generationPayoff_sq_le_spinal_mrca`, so no
per-generation decomposition is used. -/
theorem measure_pathGeneration_ne_zero_ge_of_markedCorridor_spinal
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {a x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p n : ℕ} (hp : p ≤ n) (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (a + k * x) (a + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (a + p * x) (a + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper))
    (d : ℝ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (hFG : ∀ (h : Fin (n + 1) → ℝ) (m : Fin n → ℝ),
      restartedCorridorPayoff (markedCorridorWindow n a terminalLower lower upper)
        siblingCutoff n (h, m) ≤ G h)
    (hmeas : Measurable (fun t => ∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G a u t))
    (second : ℝ≥0∞)
    (hsecond : (∫⁻ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G a u t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some a)) ≤ second)
    (hb0_top : second ≠ ∞) :
    (ENNReal.ofReal (Real.exp (terminalLower - a)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
          (oneStepWindow x y stepCutoff) ^ p * s)) ^ 2 / second ≤
      (offspringFieldLaw μ) {ω | pathGeneration φ n G a ω ≠ 0} := by
  have hfirst := markedCorridorFirstMoment_le_pathGeneration φ μ hb hmark hp
    lower upper hprefix hrange s hs d G hG hFG
  have hsum : ∀ ω : StepField ι E,
      (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G a u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) a ω))
        = pathGeneration φ n G a ω :=
    fun ω => tsum_stateTreePathPayoff_eq_pathGeneration φ n G a ω
  have hfirst' : ENNReal.ofReal (Real.exp (terminalLower - a)) *
      ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (oneStepWindow x y stepCutoff) ^ p * s)
      ≤ ∫⁻ ω, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G a u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) a ω))
        ∂offspringFieldLaw μ := by
    simpa only [hsum] using hfirst
  have hprob := measure_spinePayoffTree_ne_zero_ge φ μ n a
    (stateTreePathPayoff (ι := ι) (X := E) φ n G a) hmeas _ second hsecond hfirst' hb0_top
  simpa only [hsum] using hprob

theorem lintegral_stateTreePathPayoff_sq_le_spinal_mrca
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (hG1 : ∀ h, G h ≤ 1) (U : ℝ)
    (hGend : ∀ h, G h ≠ 0 → h ⟨n, Nat.lt_succ_self n⟩ ≤ U) :
    (∫⁻ t, (∑' u, stateTreePathPayoff φ n G 0 u t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp U) *
        ((∫⁻ t, stateTreePathPayoff φ n G 0
            (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val))
            ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
              (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
              (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
                measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
              (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) +
          ∑ k ∈ Finset.range n, ∫⁻ t,
            stateTreePathPayoff φ n G 0
              (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
              (fun v => (t v).map (Sum.elim id Subtype.val)) *
            (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
              ∑' v : List ι, stateTreePathPayoff φ n G 0
                ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
                (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
            ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
              (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
              (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
                measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
              (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) := by
  exact BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_sq_le_spinal_mrca
    (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
    (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ) measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y))
    ⟨0, weight_ne_zero 0, weight_ne_top 0⟩ defaultChild n
    (stateTreePathPayoff φ n G 0)
    (fun u => stateTreePathPayoff_measurable φ n G hG 0 u)
    (fun t u hu => by
      by_contra hlen
      exact hu (stateTreePathPayoff_eq_zero_of_length_ne φ n G 0 hlen t))
    (fun u t => stateTreePathPayoff_le_one φ n G 0 hG1 u t)
    (ENNReal.ofReal (Real.exp U))
    (ae_endpoint_density_budget φ μ U (stateTreePathPayoff φ n G 0)
      (fun u => (stateTreePathPayoff_measurable φ n G hG 0 u).mono
        (State.treeFiltration.le _) le_rfl)
      (fun t u hu => stateTreePathPayoff_ne_zero_imp_endpoint φ n G 0 hGend hu))

/-- The spinal MRCA bound of the **unmarked** `stateTreePathPayoff` count at the
base point `0`. It is finite only under a nontrivial integrability assumption;
the marked `markedPathCount` version is the one needed for Lemma 3.4. -/
noncomputable def spinalSecondMomentBound
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (U : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp U) *
    ((∫⁻ t, stateTreePathPayoff φ n G 0
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val))
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) +
      ∑ k ∈ Finset.range n, ∫⁻ t,
        stateTreePathPayoff φ n G 0
          (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
          (fun v => (t v).map (Sum.elim id Subtype.val)) *
        (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
          ∑' v : List ι, stateTreePathPayoff φ n G 0
            ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
            (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)))

theorem measure_pathGeneration_ne_zero_ge_of_markedCorridor_spinal_of_finiteSecondMoment
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    {x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p : ℕ} (hp : p ≤ n) (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (0 + k * x) (0 + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (0 + p * x) (0 + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper))
    (d : ℝ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (hG1 : ∀ h, G h ≤ 1) (U : ℝ)
    (hGend : ∀ h, G h ≠ 0 → h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (hFG : ∀ (h : Fin (n + 1) → ℝ) (m : Fin n → ℝ),
      restartedCorridorPayoff (markedCorridorWindow n 0 terminalLower lower upper)
        siblingCutoff n (h, m) ≤ G h)
    (hmeas : Measurable (fun t => ∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t))
    (hb0_top : spinalSecondMomentBound φ μ hboundary defaultChild n G U ≠ ∞) :
    (ENNReal.ofReal (Real.exp (terminalLower - 0)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
          (oneStepWindow x y stepCutoff) ^ p * s)) ^ 2 /
        spinalSecondMomentBound φ μ hboundary defaultChild n G U ≤
      (offspringFieldLaw μ) {ω | pathGeneration φ n G 0 ω ≠ 0} := by
  exact measure_pathGeneration_ne_zero_ge_of_markedCorridor_spinal φ μ hboundary hmark hp
    lower upper hprefix hrange s hs d G hG hFG hmeas
    (spinalSecondMomentBound φ μ hboundary defaultChild n G U)
    (lintegral_stateTreePathPayoff_sq_le_spinal_mrca φ μ hboundary defaultChild n G hG hG1 U hGend)
    hb0_top

/-- The spine-continuation integral of the state-tree payoff is at most one:
the tilted tree kernel is a probability measure and the payoff is bounded by
one. This is the first term of `spinalSecondMomentBound`. -/
theorem lintegral_stateTreePathPayoff_spinePrefix_le_one
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG1 : ∀ h, G h ≤ 1) :
    (∫⁻ t, stateTreePathPayoff φ n G 0
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val))
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) ≤ 1 := by
  calc
    _ ≤ ∫⁻ t, (1 : ℝ≥0∞)
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)) :=
      lintegral_mono (fun t => stateTreePathPayoff_le_one φ n G 0 hG1
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)))
    _ = 1 := by
      rw [lintegral_one, measure_univ]

/-- The tree-level payoff of the **real `ξ`-cutoff count**: the restarted
corridor and the per-generation relative-spine weight `ξ` recovered from the
state tree's parent/child position differences. The survival guard
`survive t u` is applied here, so the default `d` never fakes a surviving
path; the address sum is the marked `State.markedPathCount`.

`ξ = log (1 + Σ_(j ≠ selected) exp (V child - V sibling))`, i.e. the
`log (1 + exp R)` form, **not** the bare log sibling weight `log R` of
`Mallein` arXiv:1503.03762v2: cutoffs on the two differ and must not be
identified. -/
noncomputable def markedStateTreePathPayoff
    {ι : Type*} [Countable ι] [MeasurableSpace ι] (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ) :
    List ι → (List ι → Option ℝ) → ℝ≥0∞ :=
  fun u t => if h : u.length = n then
    if survive t u then
      restartedCorridorPayoff window siblingCutoff n
        (State.ancestralHistory d n u t,
          fun j : Fin n =>
            relativeSpinalWeight (ι := ι) (X := ℝ) realPotential
              (fun i => t (u.take j.1 ++ [i]), u.get ⟨j.1, by omega⟩))
    else 0
  else 0

/-- The marked tree payoff vanishes off generation `n`. -/
theorem markedStateTreePathPayoff_eq_zero_of_length_ne
    {ι : Type*} [Countable ι] [MeasurableSpace ι] (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ)
    {u : List ι} (hu : u.length ≠ n) (t : List ι → Option ℝ) :
    markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t = 0 := by
  unfold markedStateTreePathPayoff
  exact dif_neg hu

/-- The marked tree payoff is bounded by one. -/
theorem markedStateTreePathPayoff_le_one
    {ι : Type*} [Countable ι] [MeasurableSpace ι] (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ)
    (u : List ι) (t : List ι → Option ℝ) :
    markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t ≤ 1 := by
  unfold markedStateTreePathPayoff
  split_ifs with hu hs
  · unfold restartedCorridorPayoff
    split_ifs <;> simp
  · exact zero_le
  · exact zero_le

/-- The `ξ`-cutoff tree payoff is measurable at the tree filtration of its own
generation: the restart windows use the ancestral history, the relative-spine
weights use the sibling positions, and the survival guard is the tree test. -/
theorem markedStateTreePathPayoff_measurable
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ)
    (hwindow : ∀ k, MeasurableSet (window k)) (u : List ι) :
    Measurable[State.treeFiltration u.length]
      (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u) := by
  letI : MeasurableSpace (List ι → Option ℝ) := State.treeFiltration u.length
  unfold markedStateTreePathPayoff
  by_cases hu : u.length = n
  · simp only [hu, ↓reduceDIte]
    refine Measurable.ite ?_ ?_ measurable_const
    · have h := (State.measurable_tree_apply u le_rfl)
        (measurableSet_singleton (none : Option ℝ)).compl
      convert h using 1
      ext a
      simp [Combinatorics.Branching.survive_iff_ne_none]
    · unfold restartedCorridorPayoff
      have hpair : Measurable (fun t : List ι → Option ℝ =>
          (State.ancestralHistory d n u t,
            fun j : Fin n => relativeSpinalWeight (ι := ι) (X := ℝ) realPotential
              (fun i => t (u.take j.1 ++ [i]), u.get ⟨j.1, by omega⟩))) := by
        refine Measurable.prodMk (State.measurable_ancestralHistory d n u) ?_
        refine measurable_pi_iff.mpr (fun j => ?_)
        have hj : j.1 < u.length := by omega
        exact (relativeSpinalWeight_measurable (ι := ι) (X := ℝ) realPotential).comp
          (Measurable.prodMk
            (measurable_pi_iff.mpr (fun i => State.measurable_tree_apply
              (u.take j.1 ++ [i]) (by simp; omega)))
            measurable_const)
      have hset : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
          Process.Path.InRestartedWindows 0 window p.1 ∧
            ∀ j : Fin n, p.2 j ≤ siblingCutoff} := by
        have hA : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
            Process.Path.InRestartedWindows 0 window p.1} :=
          (Process.Path.measurableSet_inRestartedWindows 0 window hwindow).preimage measurable_fst
        have hB : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) |
            ∀ j : Fin n, p.2 j ≤ siblingCutoff} := by
          have h : MeasurableSet (⋂ j : Fin n,
              {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) | p.2 j ≤ siblingCutoff}) :=
            MeasurableSet.iInter (fun j : Fin n =>
              (measurableSet_le (measurable_pi_apply (X := fun _ : Fin n => ℝ) j)
                (measurable_const (a := siblingCutoff))).preimage measurable_snd)
          convert h using 1
          ext p
          simp [Set.mem_iInter]
        convert hA.inter hB using 1
        ext p
        simp [Set.mem_inter_iff]
      exact Measurable.ite (hset.preimage hpair) measurable_const measurable_const
  · simp only [hu, ↓reduceDIte]
    exact measurable_const

/-- A nonzero restarted corridor payoff carries the restart-window event and
the sibling cutoff. -/
theorem restartedCorridorPayoff_ne_zero_imp
    {n : ℕ} (window : ℕ → Set ℝ) (siblingCutoff : ℝ)
    (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) :
    restartedCorridorPayoff window siblingCutoff n p ≠ 0 →
      Process.Path.InRestartedWindows 0 window p.1 ∧
        ∀ j : Fin n, p.2 j ≤ siblingCutoff := by
  intro hne
  unfold restartedCorridorPayoff at hne
  split_ifs at hne with h
  · exact h
  · exact absurd rfl hne

/-- The terminal position of a nonzero restart-window path is bounded by the
terminal window through the restart anchor. -/
theorem inRestartedWindows_terminal_le
    {n : ℕ} (window : ℕ → Set ℝ) (path : Fin (n + 1) → ℝ)
    (h : Process.Path.InRestartedWindows 0 window path) {U : ℝ}
    (hU : ∀ z ∈ window n, z ≤ U) :
    path ⟨n, Nat.lt_succ_self n⟩ - path ⟨0, Nat.succ_pos n⟩ ≤ U := by
  have hk := h ⟨n, Nat.lt_succ_self n⟩
  have hanchor : Process.Path.restartAnchor 0 n = 0 := by
    simp [Process.Path.restartAnchor]
  simpa only [hanchor] using hU _ hk

/-- The corridor also bounds the increments from below: a point inside the
`k`-th window is at least the lower endpoint `L k`. -/
theorem inRestartedWindows_lower_le
    {n : ℕ} (window : ℕ → Set ℝ) (path : Fin (n + 1) → ℝ)
    (h : Process.Path.InRestartedWindows 0 window path) {L : ℝ} {k : ℕ} (hk : k ≤ n)
    (hL : ∀ z ∈ window k, L ≤ z) :
    L ≤ path ⟨k, by omega⟩ - path ⟨0, Nat.succ_pos n⟩ := by
  have hk' := h ⟨k, by omega⟩
  have hanchor : Process.Path.restartAnchor 0 k = 0 := by
    simp [Process.Path.restartAnchor]
  simpa only [hanchor] using hL _ hk'

/-- A nonzero `ξ`-cutoff tree payoff also forces every ancestral position to
respect the corridor's lower endpoint. This is the lower counterpart of
`markedStateTreePathPayoff_ne_zero_imp_endpoint`, and together they supply the
two cutoff hypotheses of the normal-root weighted sum. -/
theorem markedStateTreePathPayoff_ne_zero_imp_lower
    {ι : Type*} [Countable ι] [MeasurableSpace ι] (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ)
    (u : List ι) (t : List ι → Option ℝ) {L : ℕ → ℝ}
    (hL : ∀ k, k ≤ n → ∀ z ∈ window k, L k ≤ z)
    (hne : markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t ≠ 0)
    {k : ℕ} (hk : k ≤ n) :
    L k ≤ State.ancestralHistory d n u t ⟨k, by omega⟩ - (t []).getD d := by
  unfold markedStateTreePathPayoff at hne
  split_ifs at hne with hu hs
  · have hne' : restartedCorridorPayoff window siblingCutoff n
        (State.ancestralHistory d n u t,
          fun j : Fin n => relativeSpinalWeight (ι := ι) (X := ℝ) realPotential
            (fun i => t (u.take j.1 ++ [i]), u.get ⟨j.1, by omega⟩)) ≠ 0 := hne
    obtain ⟨hwin, _⟩ := restartedCorridorPayoff_ne_zero_imp window siblingCutoff _ hne'
    have hroot : State.ancestralHistory d n u t ⟨0, Nat.succ_pos n⟩ = (t []).getD d := by
      simp [State.ancestralHistory]
    have h := inRestartedWindows_lower_le window (State.ancestralHistory d n u t) hwin hk
      (hL k hk)
    rwa [hroot] at h
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- A nonzero `ξ`-cutoff tree payoff has a surviving terminal node whose
absolute position is bounded by the terminal window plus the root state. This
is the spinal `hend` hypothesis. -/
theorem markedStateTreePathPayoff_ne_zero_imp_endpoint
    {ι : Type*} [Countable ι] [MeasurableSpace ι] (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ)
    {U : ℝ} (hU : ∀ z ∈ window n, z ≤ U) (u : List ι) (t : List ι → Option ℝ) :
    markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t ≠ 0 →
    ∃ y, t u = some y ∧ y ≤ U + (t []).getD d := by
  intro hne
  unfold markedStateTreePathPayoff at hne
  split_ifs at hne with hu hs
  · have hne' : restartedCorridorPayoff window siblingCutoff n
        (State.ancestralHistory d n u t,
          fun j : Fin n => relativeSpinalWeight (ι := ι) (X := ℝ) realPotential
            (fun i => t (u.take j.1 ++ [i]), u.get ⟨j.1, by omega⟩)) ≠ 0 := hne
    obtain ⟨hwin, _⟩ := restartedCorridorPayoff_ne_zero_imp window siblingCutoff _ hne'
    have hne_none : t u ≠ none := (survive_iff_ne_none t u).1 hs
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hne_none
    refine ⟨y, hy.symm, ?_⟩
    have hroot : State.ancestralHistory d n u t ⟨0, Nat.succ_pos n⟩ = (t []).getD d := by
      simp [State.ancestralHistory]
    have hterm : State.ancestralHistory d n u t ⟨n, Nat.lt_succ_self n⟩ = y := by
      show (t (u.take n)).getD d = y
      rw [List.take_of_length_le (by omega), hy.symm]
      rfl
    have hbound := inRestartedWindows_terminal_le window (State.ancestralHistory d n u t)
      hwin hU
    rw [hterm, hroot] at hbound
    linarith
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- The address sum of the `ξ`-cutoff tree payoff reduces to a generation-`n`
sum over addresses `Fin n → ι`. -/
theorem tsum_markedStateTreePathPayoff_eq_tsum_fin
    {ι : Type*} [Countable ι] [MeasurableSpace ι] (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff : ℝ) (d : ℝ) (t : List ι → Option ℝ) :
    (∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t) =
      ∑' z : Fin n → ι,
        markedStateTreePathPayoff (ι := ι) n window siblingCutoff d (List.ofFn z) t := by
  refine tsum_list_eq_tsum_fin_of_length
    (fun u => markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t) n ?_
  intro u hu
  exact markedStateTreePathPayoff_eq_zero_of_length_ne n window siblingCutoff d hu t

/-- The address sum of the `ξ`-cutoff tree payoff is the marked
`State.markedPathCount`: same survival guard, same ancestral history and same
relative-spine marks, so the spinal MRCA bound applies to the actual marked
count. -/
theorem tsum_markedStateTreePathPayoff_eq_markedPathCount
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSpace E]
    (φ : Potential E) (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ)
    (field : StepField ι E) :
    (∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
      (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) d field))
      = State.markedPathCount d
          (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
          (restartedCorridorPayoff window siblingCutoff n)
          (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) d field) := by
  rw [tsum_markedStateTreePathPayoff_eq_tsum_fin]
  rw [State.markedPathCount_stateTree (fun y (e : E) => y + φ e) d d
    (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
    (restartedCorridorPayoff window siblingCutoff n) field]
  apply tsum_congr
  intro z
  simp only [markedStateTreePathPayoff, List.length_ofFn, ↓reduceDIte]
  by_cases hs : surviveAlong field [] (List.ofFn z)
  · have hs' : survive (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) d field)
        (List.ofFn z) := by
      simp [Combinatorics.Branching.stateTree, Combinatorics.Branching.stateAlong?, survive, hs]
    rw [ite_eq_left hs, ite_eq_left hs']
    congr 1
    apply Prod.ext
    · funext j
      have hp : surviveAlong field [] ((List.ofFn z).take j.1) := by
        apply surviveAlong_prefix field ((List.ofFn z).take j.1) ((List.ofFn z).drop j.1)
        simpa only [List.take_append_drop] using hs
      simp only [State.ancestralHistory, Combinatorics.Branching.stateTree,
        Combinatorics.Branching.stateAlong?, hp, ite_true, Option.getD_some]
    · funext j
      have hp : surviveAlong field [] ((List.ofFn z).take j.1) := by
        apply surviveAlong_prefix field ((List.ofFn z).take j.1) ((List.ofFn z).drop j.1)
        simpa only [List.take_append_drop] using hs
      have he : (fun i => Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) d field
            ((List.ofFn z).take j.1 ++ [i])) =
          (field ((List.ofFn z).take j.1)).map
            (fun e => Combinatorics.Branching.stateAlong (fun y (e : E) => y + φ e) field d []
              ((List.ofFn z).take j.1) + φ e) := by
        funext i
        rw [Combinatorics.Branching.stateTree_append_singleton]
        simp only [Combinatorics.Branching.stateTree, Combinatorics.Branching.stateAlong?,
          hp, ite_true, Option.bind_some]
        rfl
      simp only [List.get_ofFn]
      change relativeSpinalWeight (ι := ι) (X := ℝ) realPotential
        ((fun i => Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) d field
          ((List.ofFn z).take j.1 ++ [i])), z j) =
        relativeSpinalWeight (ι := ι) (X := ℝ) realPotential
          ((field ((List.ofFn z).take j.1)).map
            (fun e => Combinatorics.Branching.stateAlong (fun y (e : E) => y + φ e) field d []
              ((List.ofFn z).take j.1) + φ e), z j)
      rw [he]
  · have hs' : ¬survive (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) d field)
        (List.ofFn z) := by
      simp [Combinatorics.Branching.stateTree, Combinatorics.Branching.stateAlong?, survive, hs]
    rw [ite_eq_right hs, ite_eq_right hs']

/-- Tree-level version of the object identification: on any realized state
tree, the address sum of the `ξ`-cutoff payoff equals the marked
`State.markedPathCount`. This is the form used under `treeKernel`. -/
theorem tsum_markedStateTreePathPayoff_eq_markedPathCount_tree
    {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) (t : List ι → Option ℝ) :
    (∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t)
      = State.markedPathCount d
          (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
          (restartedCorridorPayoff window siblingCutoff n) t := by
  rw [tsum_markedStateTreePathPayoff_eq_tsum_fin]
  unfold State.markedPathCount
  apply tsum_congr
  intro z
  simp only [markedStateTreePathPayoff, List.length_ofFn, ↓reduceDIte,
    List.get_ofFn]
  by_cases hs : survive t (List.ofFn z)
  · simp only [hs, ite_true]
    congr 1
  · simp only [hs, ite_false]


/-- The spinal MRCA second moment of the real `ξ`-cutoff count
`State.markedPathCount d relativeSpinalWeight n (restartedCorridorPayoff …)`.
The outer factor of every off-diagonal term is `spinePrefix … n` (the payoff
vanishes off generation `n`); only the sibling-subtree addresses use `k`.
The endpoint hypothesis is supplied almost surely under the offspring field law
(`ae_endpoint_density_budget_ae`), where the root of `stateTree` is `some 0`. -/
theorem lintegral_markedPathCount_sq_le_spinal_mrca
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d U : ℝ) (hU : ∀ z ∈ window n, z ≤ U) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    (∫⁻ t, (State.markedPathCount d
        (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
        (restartedCorridorPayoff window siblingCutoff n) t) ^ 2
      ∂State.treeKernel Q (some s.1)) ≤
      ENNReal.ofReal (Real.exp U) *
        ((∫⁻ t, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
            (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val))
            ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) +
          ∑ k ∈ Finset.range n, ∫⁻ t,
            markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
              (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
              (fun v => (t v).map (Sum.elim id Subtype.val)) *
            (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
              ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
                ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
                (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
            ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s))) := by
  have hg : ∀ u, Measurable[State.treeFiltration u.length]
      (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u) :=
    fun u => markedStateTreePathPayoff_measurable n window siblingCutoff d hwindow u
  have hg_plain : ∀ u, Measurable
      (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u) :=
    fun u => (hg u).mono (State.treeFiltration.le _) le_rfl
  have hdepth : ∀ t u,
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t ≠ 0 → u.length = n := by
    intro t u hu
    by_contra h
    exact hu (markedStateTreePathPayoff_eq_zero_of_length_ne n window siblingCutoff d h t)
  have hunit : ∀ u t,
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t ≤ 1 :=
    fun u t => markedStateTreePathPayoff_le_one n window siblingCutoff d u t
  have hend_ae : ∀ᵐ field ∂offspringFieldLaw μ, ∀ u,
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field) ≠ 0 →
      ∃ y, Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field u = some y ∧
        y ≤ U := by
    filter_upwards with field u hu
    obtain ⟨y, hy, hle⟩ := markedStateTreePathPayoff_ne_zero_imp_endpoint n window
      siblingCutoff d hU u (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field) hu
    refine ⟨y, hy, ?_⟩
    have hroot : Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field
        ([] : List ι) = some 0 :=
      Combinatorics.Branching.stateTree_root _ _ _
    rw [hroot] at hle
    simpa using hle
  have hbudget := ae_endpoint_density_budget_ae φ μ U
    (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d) hg_plain hend_ae
  have heq : ∀ t, (State.markedPathCount d
        (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
        (restartedCorridorPayoff window siblingCutoff n) t) ^ 2 =
      (∑' u, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t) ^ 2 := by
    intro t
    rw [tsum_markedStateTreePathPayoff_eq_markedPathCount_tree]
  dsimp only
  rw [show (∫⁻ t, (State.markedPathCount d
        (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
        (restartedCorridorPayoff window siblingCutoff n) t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some 0))
      = ∫⁻ t, (∑' u, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t) ^ 2
        ∂State.treeKernel (offspringKernel φ μ) (some 0) from by
    simp_rw [heq]]
  simpa only [Subtype.coe_mk] using
    (BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_sq_le_spinal_mrca
      (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
      (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ) measurable_weight
        (fun y _ _ => harmonic_weight φ μ hboundary y))
      ⟨0, weight_ne_zero 0, weight_ne_top 0⟩ defaultChild n
      (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d) hg hdepth hunit
      (ENNReal.ofReal (Real.exp U)) hbudget)

/-- The spine-continuation integral of the real `ξ`-cutoff payoff is at most
one: the tilted tree kernel is a probability measure and the payoff is bounded
by one. This is the first summand `∫ A` of the MRCA envelope. -/
theorem lintegral_markedStateTreePathPayoff_spinePrefix_le_one
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) :
    (∫⁻ t, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val))
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) ≤ 1 := by
  calc
    (∫⁻ t, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val))
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)))
        ≤ ∫⁻ t, (1 : ℝ≥0∞)
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)) :=
      lintegral_mono (fun t => markedStateTreePathPayoff_le_one n window siblingCutoff d
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)))
    _ = 1 := by rw [lintegral_one, measure_univ]

/-- The spine-continuation term of the MRCA envelope is finite, so this half of
the envelope needs no separate integrability hypothesis. -/
theorem lintegral_markedStateTreePathPayoff_spinePrefix_ne_top
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) :
    (∫⁻ t, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val))
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (lintegral_markedStateTreePathPayoff_spinePrefix_le_one φ μ hboundary defaultChild n
      window siblingCutoff d)

/-- The address sum of the marked payoff is dominated by the generation mass of
the tilted tree, with the exponential endpoint weight `exp U` supplied by the
corridor bound. This is the step that makes the off-diagonal sibling sums
integrable: the only weight they carry comes from the corridor endpoint. -/
theorem tsum_markedStateTreePathPayoff_le_exp_mul_totalWeight
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d U : ℝ) (hU : ∀ z ∈ window n, z ≤ U) :
    ∀ᵐ t ∂State.treeKernel (offspringKernel φ μ) (some 0),
      (∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t) ≤
        ENNReal.ofReal (Real.exp U) *
          BranchingProcess.Spine.LocalBias.totalWeight
            (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight) n
            (State.treeHistory n t) := by
  have hg : ∀ u, Measurable (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u) :=
    fun u => (markedStateTreePathPayoff_measurable n window siblingCutoff d hwindow u).mono
      (State.treeFiltration.le _) le_rfl
  have hend : ∀ᵐ field ∂offspringFieldLaw μ, ∀ u,
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field) ≠ 0 →
      ∃ y, Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field u = some y ∧
        y ≤ U := by
    filter_upwards with field u hu
    obtain ⟨y, hy, hle⟩ := markedStateTreePathPayoff_ne_zero_imp_endpoint n window
      siblingCutoff d hU u (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field) hu
    refine ⟨y, hy, ?_⟩
    have hroot : Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 field
        ([] : List ι) = some 0 :=
      Combinatorics.Branching.stateTree_root _ _ _
    rw [hroot] at hle
    simpa using hle
  have hbudget := ae_endpoint_density_budget_ae φ μ U
    (markedStateTreePathPayoff (ι := ι) n window siblingCutoff d) hg hend
  filter_upwards [hbudget] with t ht
  refine BranchingProcess.Spine.LocalBias.StoppingLine.tsum_le_mul_totalWeight
    (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight) n t _ _ (fun u => ?_)
  by_cases hlen : u.length = n
  · rw [if_pos hlen]
    by_cases hzero : markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t = 0
    · rw [hzero]; exact bot_le
    · exact le_trans (markedStateTreePathPayoff_le_one n window siblingCutoff d u t) (ht u hzero)
  · rw [if_neg hlen, mul_zero]
    rw [markedStateTreePathPayoff_eq_zero_of_length_ne n window siblingCutoff d hlen t]

/-- The off-diagonal sibling sum of one generation is a sub-sum of the full
address sum, hence dominated by it.

The addresses reachable through a sibling of the spine at generation `k` are
`prefix_k ++ i :: v` with `i` off the spine ray; the map `(i, v) ↦ prefix_k ++ i :: v`
is injective, so the nested `tsum` is a sub-sum of the address `tsum`. This is
the combinatorial step that makes a bound for the total address sum available
for each off-diagonal term of the MRCA envelope. -/
theorem markedSiblingSum_le_tsum_markedStateTreePathPayoff
    {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) (defaultChild : ι) (k : ℕ)
    (t : List ι → Option (ℝ ⊕
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain)) :
    (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
        ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
          (fun w => (t w).map (Sum.elim id Subtype.val))
      else 0)
      ≤ ∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
          (fun w => (t w).map (Sum.elim id Subtype.val)) := by
  set w := List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) with hw
  calc (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
        ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          ((w ++ [i]) ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
      ≤ ∑' i : ι, ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          ((w ++ [i]) ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)) := by
        refine ENNReal.tsum_le_tsum (fun i => ?_)
        by_cases hi : i = BranchingProcess.Spine.spineRay defaultChild t k
        · simp [hi]
        · simp [hi]
    _ = ∑' p : ι × List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          (w ++ (p.1 :: p.2)) (fun w => (t w).map (Sum.elim id Subtype.val)) := by
        rw [← tsum_prod]
        exact tsum_congr (fun p => by rw [List.append_assoc, List.singleton_append])
    _ ≤ ∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
          (fun w => (t w).map (Sum.elim id Subtype.val)) := by
        refine ENNReal.tsum_comp_le_tsum_of_injective
          (f := fun p : ι × List ι => w ++ (p.1 :: p.2))
          (g := fun u : List ι => markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
            (fun w => (t w).map (Sum.elim id Subtype.val))) ?_
        rintro ⟨i, v⟩ ⟨i', v'⟩ h
        simp only at h
        have h2 : i :: v = i' :: v' := by
          have := congrArg (List.drop w.length) h
          simpa using this
        simpa using h2

/-- A present node of an almost-every tagged distinguished tree has present
ancestors. Transported from the ancestor-support theorem of the original state
tree kernel through the local-bias tree kernel, which is that kernel after the
reproduction kernel is biased. -/
theorem ae_tiltedSurvive_prefix
    {ι S : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace S]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : BranchingProcess.Spine.LocalBias S ι) (hB : B.IsAdmissible Q) (s : B.domain) :
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      ∀ u v : List ι, survive t (u ++ v) → survive t u := by
  letI := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
  have h := State.ae_treeKernel_survive_prefix
    (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) (some (Sum.inr s))
  simpa only [BranchingProcess.Spine.LocalBias.treeKernel] using h

/-- The endpoint density budget under the tagged, distinguished tree law: for
almost every marked tree, the inverse density of every marked address is at
least `exp(-U)`.

`endpoint_density_budget_tree` is the measure-free core. The almost-sure inputs
are only that the root of the tagged tree is the distinguished state and that a
present node has present ancestors; these are `ae_treeKernel_root` and
`ae_tiltedSurvive_prefix`. No integrability or moment assumption is used. -/
theorem ae_endpoint_density_budget_tilted
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d U : ℝ) (hU : ∀ z ∈ window n, z ≤ U) :
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
        (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
          measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
        (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)),
      ∀ u, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
        (fun v => (t v).map (Sum.elim id Subtype.val)) ≠ 0 →
        1 ≤ ENNReal.ofReal (Real.exp U) *
          BranchingProcess.Spine.LocalBias.addressWeight
            (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight) u.length u.get
            (State.treeHistory u.length
              (fun v => (t v).map (Sum.elim id Subtype.val))) := by
  letI := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel
    (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
    (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
      measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
  haveI : MeasurableSingletonClass
      (ℝ ⊕ (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) :=
    ⟨fun x => by
      cases x with
      | inl a =>
          have h : ({Sum.inl a} : Set (ℝ ⊕
              (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain)) =
              Sum.inl '' ({a} : Set ℝ) := by
            ext y
            cases y <;> simp
          rw [h]
          exact MeasurableSet.inl_image (measurableSet_singleton a)
      | inr b =>
          have h : ({Sum.inr b} : Set (ℝ ⊕
              (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain)) =
              Sum.inr '' ({b} : Set
                (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) := by
            ext y
            cases y <;> simp
          rw [h]
          exact MeasurableSet.inr_image (measurableSet_singleton b)⟩
  have hroot : ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
      (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
        measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
      (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)),
      t [] = some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩) := by
    have h := State.ae_treeKernel_root
      (BranchingProcess.Spine.LocalBias.reproductionKernel (offspringKernel φ μ)
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight))
      (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))
    simpa only [BranchingProcess.Spine.LocalBias.treeKernel] using h
  have hsurv := ae_tiltedSurvive_prefix (offspringKernel φ μ)
    (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
    (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
      measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
    ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
  filter_upwards [hroot, hsurv] with t htroot htsurv u hu
  have herase_root : (fun v => (t v).map (Sum.elim id Subtype.val)) ([] : List ι) = some 0 := by
    show (t []).map (Sum.elim id Subtype.val) = some 0
    rw [htroot]
    rfl
  have hsurv_u : survive (fun v => (t v).map (Sum.elim id Subtype.val)) u := by
    by_contra h
    exact hu (by simp only [markedStateTreePathPayoff]; simp [h])
  have hsurv_u_tag : survive t u := by
    obtain ⟨x, hx⟩ := hsurv_u
    have hx' : (t u).map (Sum.elim id Subtype.val) = some x := hx
    cases htu : t u with
    | none => rw [htu] at hx'; simp at hx'
    | some v => exact ⟨v, htu⟩
  obtain ⟨y, hy, hle⟩ := markedStateTreePathPayoff_ne_zero_imp_endpoint n window
    siblingCutoff d hU u (fun v => (t v).map (Sum.elim id Subtype.val)) hu
  have hle' : y ≤ U := by
    have h0 : ((fun v => (t v).map (Sum.elim id Subtype.val)) ([] : List ι)).getD d = 0 := by
      rw [herase_root]
      rfl
    rw [h0] at hle
    simpa using hle
  have hpresent : ∀ k : Fin u.length,
      ∃ v, (fun w => (t w).map (Sum.elim id Subtype.val)) (u.take k.1) = some v := by
    intro k
    have hk : survive t (u.take k.1) := by
      refine htsurv (u.take k.1) (u.drop k.1) ?_
      rw [List.take_append_drop]
      exact hsurv_u_tag
    obtain ⟨v, hv⟩ := hk
    refine ⟨Sum.elim id Subtype.val v, ?_⟩
    show (t (u.take k.1)).map (Sum.elim id Subtype.val) = some (Sum.elim id Subtype.val v)
    rw [hv]
    rfl
  exact endpoint_density_budget_tree
    (fun v => (t v).map (Sum.elim id Subtype.val)) u y U herase_root hpresent hy hle'

/-- The spine-sibling finite sum of the envelope is exactly the first-normal-root
sum of the payoff, for any payoff supported on generation `n` whose nonzero
addresses have surviving ancestors.

This is the reindexing `tsum_normalEntrance_eq_spineSiblings`: the first normal
roots are the present first departures from the distinguished ray, so the split
over generations `k < n` and off-spine children is the same family as the first
normal roots. The `spinePrefix`-form of the addresses is converted using the
supplied identification with the lineage prefixes of the ray. -/
theorem tsum_spineSibling_eq_normalRoot {ι : Type*} [MeasurableSpace ι] [Countable ι]
    (n : ℕ) (t : List ι → Option (ℝ ⊕
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain))
    (defaultChild : ι) (f : ℕ → ι)
    (hc : BranchingProcess.Spine.distinguishedNodes t =
      Set.range (Combinatorics.UlamHarris.lineagePrefix f))
    (hprefix : ∀ k, List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) =
      Combinatorics.UlamHarris.lineagePrefix f k)
    (g : List ι → ℝ≥0∞)
    (hgs : ∀ u, g u ≠ 0 → ∀ k, survive t (u.take k))
    (hgd : ∀ u, g u ≠ 0 → u.length ≤ n) :
    (∑ k ∈ Finset.range n, ∑' i : ι, if i ≠ f k then
        g (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) else 0)
      = ∑' u : Combinatorics.UlamHarris.RootIndexed.Line.firstEntrance
          {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, g u.1.2 := by
  simp only [hprefix]
  rw [← BranchingProcess.Spine.tsum_normalEntrance_eq_spineSiblings t f hc n g hgs hgd]


/-- Almost surely, the envelope's finite spine-sibling sums of the marked payoff
equal the first-normal-root descendant sums.

The support conditions of `tsum_spineSibling_eq_normalRoot` hold for the marked
payoff: a nonzero marked address sits at generation `n`, and its present
ancestors come from `ae_tiltedSurvive_prefix`. This is the exact reindexing that
puts the off-diagonal MRCA terms into the shape of
`ae_normalRoot_expWeight_sum_le`. -/
theorem ae_tsum_spineSibling_marked_eq_normalRoot
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) :
    letI := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel
      (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
      (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
        measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
        (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
          measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
        (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)),
      (∑ k ∈ Finset.range n, ∑' i : ι,
          if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
            ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
              ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
        = ∑' u : Combinatorics.UlamHarris.RootIndexed.Line.firstEntrance
            {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
            ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
              (u.1.2 ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)) := by
  haveI : MeasurableSingletonClass
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain :=
    Subtype.instMeasurableSingletonClass
  filter_upwards [BranchingProcess.Spine.LocalBias.ae_treeKernel_spineRay
      (offspringKernel φ μ) (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
      (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
        measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
      ⟨0, weight_ne_zero 0, weight_ne_top 0⟩ defaultChild,
    ae_tiltedSurvive_prefix (offspringKernel φ μ)
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
      (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
        measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
      ⟨0, weight_ne_zero 0, weight_ne_top 0⟩] with t hray hpre
  have hpre' (k : ℕ) : List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) =
      Combinatorics.UlamHarris.lineagePrefix (BranchingProcess.Spine.spineRay defaultChild t) k :=
    BranchingProcess.Spine.spinePrefix_eq_of_isRay defaultChild t _ hray.1 hray.2 k
  have hnonzero : ∀ u : List ι,
      (∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val))) ≠ 0 →
      ∃ v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)) ≠ 0 := by
    intro u hu
    by_contra h
    push_neg at h
    exact hu (tsum_eq_zero_iff.mpr h)
  refine tsum_spineSibling_eq_normalRoot n t defaultChild
    (BranchingProcess.Spine.spineRay defaultChild t) hray.2 hpre'
    (fun u => ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
      (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val))) ?_ ?_
  · intro u hu k
    obtain ⟨v, hv⟩ := hnonzero u hu
    have hsurv : survive (fun w => (t w).map (Sum.elim id Subtype.val)) (u ++ v) := by
      by_contra h
      by_cases hlen : (u ++ v).length = n
      · exact hv (by simp only [markedStateTreePathPayoff, hlen]; simp [h])
      · exact hv (markedStateTreePathPayoff_eq_zero_of_length_ne n window siblingCutoff d hlen (fun w => (t w).map (Sum.elim id Subtype.val)))
    have ht : survive t (u ++ v) := by
      obtain ⟨x, hx⟩ := hsurv
      have hx' : (t (u ++ v)).map (Sum.elim id Subtype.val) = some x := hx
      cases htw : t (u ++ v) with
      | none => rw [htw] at hx'; simp at hx'
      | some a => exact ⟨a, htw⟩
    have hu' : survive t u := hpre u v ht
    refine hpre (u.take k) (u.drop k) ?_
    rw [List.take_append_drop]
    exact hu'
  · intro u hu
    obtain ⟨v, hv⟩ := hnonzero u hu
    have hlen : (u ++ v).length = n := by
      by_contra h
      exact hv (markedStateTreePathPayoff_eq_zero_of_length_ne n window siblingCutoff d h (fun w => (t w).map (Sum.elim id Subtype.val)))
    have hle : u.length ≤ (u ++ v).length := by simp
    omega

/-- The whole sibling sum of the envelope is at most `n` times the total address
sum of the marked payoff: each of the `n` split generations contributes a
sub-sum of the same address sum. -/
theorem tsum_spineSibling_marked_le_mul_tsum
    {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) (defaultChild : ι)
    (t : List ι → Option (ℝ ⊕
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain)) :
    (∑ k ∈ Finset.range n, ∑' i : ι,
        if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
          ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
            ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
            (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
      ≤ (n : ℝ≥0∞) * ∑' u : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          u (fun w => (t w).map (Sum.elim id Subtype.val)) := by
  calc (∑ k ∈ Finset.range n, ∑' i : ι,
        if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
          ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
            ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
            (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
      ≤ ∑ _k ∈ Finset.range n, ∑' u : List ι,
          markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
            (fun w => (t w).map (Sum.elim id Subtype.val)) :=
        Finset.sum_le_sum (fun k _ =>
          markedSiblingSum_le_tsum_markedStateTreePathPayoff n window siblingCutoff d
            defaultChild k t)
    _ = (n : ℝ≥0∞) * ∑' u : List ι,
          markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u
            (fun w => (t w).map (Sum.elim id Subtype.val)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The spine payoff factor of an off-diagonal term is at most one, so the
product with the sibling sum is dominated by the sibling sum alone. -/
theorem markedStateTreePathPayoff_mul_siblingSum_le
    {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ)
    (u : List ι) (t : List ι → Option ℝ) (G : ℝ≥0∞) :
    markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t * G ≤ G := by
  calc
    markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t * G ≤ 1 * G := by
      gcongr
      exact markedStateTreePathPayoff_le_one n window siblingCutoff d u t
    _ = G := one_mul G

/-- The finite off-diagonal envelope sum is bounded by the finite sum of the
sibling expectations: each spine factor is at most one. -/
theorem lintegral_markedPathCount_offDiagonal_le_siblingSum
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) :
    (∑ k ∈ Finset.range n, ∫⁻ t,
        markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
          (fun v => (t v).map (Sum.elim id Subtype.val)) *
        (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
          ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
            ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
            (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)))
      ≤ ∑ k ∈ Finset.range n, ∫⁻ t,
        (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
          ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
            ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
            (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
        ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
          (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
          (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
            measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
          (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)) := by
  refine Finset.sum_le_sum (fun k _ => ?_)
  refine lintegral_mono (fun t => ?_)
  exact markedStateTreePathPayoff_mul_siblingSum_le n window siblingCutoff d _ _ _

/-- **Lemma 3.4 survival bound with the real `ξ`-cutoff second moment.**
Combines the marked-corridor entrance first moment with
`lintegral_markedPathCount_sq_le_spinal_mrca`: the Paley--Zygmund bound holds
with the envelope `exp U * (∫ A + ∑_k ∫ A * G_k)`, which is the actual MRCA
expression. Its finiteness stays an explicit hypothesis. -/
theorem measure_markedPathCount_ne_zero_ge_of_markedCorridor_xi
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    {x y stepCutoff zL zU terminalLower siblingCutoff : ℝ}
    (hmark : stepCutoff ≤ siblingCutoff)
    {p : ℕ} (hp : p ≤ n) (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (0 + k * x) (0 + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (0 + p * x) (0 + p * y) ⊆ Set.Icc zL zU)
    (s : ℝ≥0∞)
    (hs : ∀ z ∈ Set.Icc zL zU,
      s ≤ (Measure.pi (fun _ : Fin (n - p) =>
        tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
        (shiftedCorridor p n z terminalLower siblingCutoff lower upper))
    (d U : ℝ)
    (hU : ∀ z ∈ markedCorridorWindow n 0 terminalLower lower upper n, z ≤ U)
    (hmeas : Measurable (State.markedPathCount d
      (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
      (restartedCorridorPayoff (markedCorridorWindow n 0 terminalLower lower upper)
        siblingCutoff n)))
    (hb0_top : ENNReal.ofReal (Real.exp U) *
      ((∫⁻ t, markedStateTreePathPayoff (ι := ι) n
          (markedCorridorWindow n 0 terminalLower lower upper) siblingCutoff d
          (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
          (fun v => (t v).map (Sum.elim id Subtype.val))
          ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
            (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
            (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
              measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
            (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) +
        ∑ k ∈ Finset.range n, ∫⁻ t,
          markedStateTreePathPayoff (ι := ι) n
            (markedCorridorWindow n 0 terminalLower lower upper) siblingCutoff d
            (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
            ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n
              (markedCorridorWindow n 0 terminalLower lower upper) siblingCutoff d
              ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
            (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
            (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
              measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
            (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) ≠ ∞) :
    (ENNReal.ofReal (Real.exp (terminalLower - 0)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
          (oneStepWindow x y stepCutoff) ^ p * s)) ^ 2 /
        (ENNReal.ofReal (Real.exp U) *
          ((∫⁻ t, markedStateTreePathPayoff (ι := ι) n
              (markedCorridorWindow n 0 terminalLower lower upper) siblingCutoff d
              (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
              (fun v => (t v).map (Sum.elim id Subtype.val))
              ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
                (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
                (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
                  measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
                (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩))) +
            ∑ k ∈ Finset.range n, ∫⁻ t,
              markedStateTreePathPayoff (ι := ι) n
                (markedCorridorWindow n 0 terminalLower lower upper) siblingCutoff d
                (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t n))
                (fun v => (t v).map (Sum.elim id Subtype.val)) *
              (∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
                ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n
                  (markedCorridorWindow n 0 terminalLower lower upper) siblingCutoff d
                  ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
                  (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
              ∂BranchingProcess.Spine.LocalBias.treeKernel (offspringKernel φ μ)
                (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight)
                (BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible (offspringKernel φ μ)
                  measurable_weight (fun y _ _ => harmonic_weight φ μ hboundary y))
                (some (Sum.inr ⟨0, weight_ne_zero 0, weight_ne_top 0⟩)))) ≤
      (State.treeKernel (offspringKernel φ μ) (some 0))
        {t | State.markedPathCount d
          (relativeSpinalWeight (ι := ι) (X := ℝ) realPotential) n
          (restartedCorridorPayoff (markedCorridorWindow n 0 terminalLower lower upper)
            siblingCutoff n) t ≠ 0} := by
  exact measure_markedPathCount_ne_zero_ge_of_markedCorridor φ μ hboundary hmark hp
    lower upper hprefix hrange s hs d hmeas _
    (lintegral_markedPathCount_sq_le_spinal_mrca φ μ hboundary defaultChild n
      (markedCorridorWindow n 0 terminalLower lower upper)
      (measurableSet_markedCorridorWindow n 0 terminalLower lower upper)
      siblingCutoff d U hU) hb0_top

/-- The sibling sum `G_k` of an off-diagonal term is measurable on the marked
tree. -/
theorem measurable_markedSiblingSum
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d : ℝ) (defaultChild : ι) (k : ℕ) :
    Measurable (fun t : List ι → Option (ℝ ⊕
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) =>
      ∑' i : ι, if i ≠ BranchingProcess.Spine.spineRay defaultChild t k then
        ∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d
          ((List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v)
          (fun w => (t w).map (Sum.elim id Subtype.val)) else 0) := by
  let : MeasurableSpace (List ι) := ⊤
  let : MeasurableSingletonClass (List ι) := by infer_instance
  have hg (u : List ι) : Measurable (fun t : List ι → Option ℝ =>
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d u t) :=
    (markedStateTreePathPayoff_measurable n window siblingCutoff d hwindow u).mono
      (State.treeFiltration.le _) le_rfl
  have hj : Measurable (fun p : (List ι → Option ℝ) × List ι =>
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d p.2 p.1) :=
    measurable_from_prod_countable_left (fun u => hg u)
  have herase : Measurable (fun t : List ι → Option (ℝ ⊕
      (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) =>
      fun w => (t w).map (Sum.elim id Subtype.val)) :=
    Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  refine Measurable.tsum (fun i => ?_)
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [show {a : List ι → Option (ℝ ⊕
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) |
          i ≠ BranchingProcess.Spine.spineRay defaultChild a k}
        = ((fun f : ℕ → ι => f k) ∘ BranchingProcess.Spine.spineRay defaultChild) ⁻¹' {i}ᶜ by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_comm]
    exact (measurableSet_singleton i).compl.preimage
      ((measurable_pi_apply k).comp
        (BranchingProcess.Spine.measurable_spineRay (S := ℝ)
          (T := (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) defaultChild))
  · refine Measurable.tsum (fun v => ?_)
    have hu : Measurable (fun t : List ι → Option (ℝ ⊕
        (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) =>
        (List.ofFn (BranchingProcess.Spine.spinePrefix defaultChild t k) ++ [i]) ++ v) :=
      (measurable_of_countable (fun l : List ι => l ++ [i] ++ v)).comp
        ((measurable_of_countable List.ofFn).comp
          (BranchingProcess.Spine.measurable_spinePrefix (S := ℝ)
            (T := (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain) defaultChild k))
    exact hj.comp (herase.prodMk hu)

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end
