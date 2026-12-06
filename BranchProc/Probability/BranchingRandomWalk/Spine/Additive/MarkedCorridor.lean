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
    (hsecond_pos : 0 < second) (hsecond_top : second ≠ ∞) :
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
        (oneStepWindow x y stepCutoff) ^ p * s)) second hfirst hsecond hsecond_pos hsecond_top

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
    (hb0 : 0 < second) (hb0_top : second ≠ ∞) :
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
    (stateTreePathPayoff (ι := ι) (X := E) φ n G a) hmeas _ second hsecond hfirst' hb0 hb0_top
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
    (hb0 : 0 < spinalSecondMomentBound φ μ hboundary defaultChild n G U)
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
    hb0 hb0_top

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

/-- Spinal second moment for a **weighted** corridor test: if `G ≤ exp D`, the
unweighted count scales out by `exp (2D)` and the weighted payoff
`exp(-D) · G` (bounded by one) enters
`lintegral_stateTreePathPayoff_sq_le_spinal_mrca`. This is the bridge to the
marked `exp(-cV)` payoff of Mallein arXiv:1503.03762v2, Lemma 3.4. -/
theorem lintegral_stateTreePathPayoff_weighted_sq_le_spinal_mrca
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G)
    {D : ℝ} (hD : ∀ h, G h ≤ ENNReal.ofReal (Real.exp D))
    (U : ℝ) (hGend : ∀ h, G h ≠ 0 → h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (hmeasG : Measurable (fun t => ∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t)) :
    (∫⁻ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp (2 * D)) *
        spinalSecondMomentBound φ μ hboundary defaultChild n
          (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) U := by
  have hexp : ENNReal.ofReal (Real.exp D) * ENNReal.ofReal (Real.exp (-D)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp
  have hexp' : ENNReal.ofReal (Real.exp (-D)) * ENNReal.ofReal (Real.exp D) = 1 := by
    rw [mul_comm, hexp]
  have hD2 : (ENNReal.ofReal (Real.exp D)) ^ 2 = ENNReal.ofReal (Real.exp (2 * D)) := by
    rw [pow_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    ring_nf
  have hG' : Measurable (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) :=
    measurable_const.mul hG
  have hG1' : ∀ h, (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) h ≤ 1 := by
    intro h
    calc
      ENNReal.ofReal (Real.exp (-D)) * G h ≤
          ENNReal.ofReal (Real.exp (-D)) * ENNReal.ofReal (Real.exp D) := by
        gcongr
        exact hD h
      _ = 1 := by rw [mul_comm, hexp]
  have hGend' : ∀ h, (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) h ≠ 0 →
      h ⟨n, Nat.lt_succ_self n⟩ ≤ U := by
    intro h hne
    revert hne
    change ENNReal.ofReal (Real.exp (-D)) * G h ≠ 0 → h ⟨n, Nat.lt_succ_self n⟩ ≤ U
    intro hne
    exact hGend h (fun h0 => hne (by rw [h0]; exact mul_zero _))
  have hsecond := lintegral_stateTreePathPayoff_sq_le_spinal_mrca φ μ hboundary
    defaultChild n (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) hG' hG1' U hGend'
  have hpoint : ∀ t u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t =
      ENNReal.ofReal (Real.exp D) *
        stateTreePathPayoff (ι := ι) (X := E) φ n
          (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) 0 u t := by
    intro t u
    unfold stateTreePathPayoff
    split_ifs with hu hs
    · change G _ = ENNReal.ofReal (Real.exp D) *
        (ENNReal.ofReal (Real.exp (-D)) * G _)
      rw [← mul_assoc, hexp, one_mul]
    · rw [mul_zero]
    · rw [mul_zero]
  have hsum : ∀ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t) =
      ENNReal.ofReal (Real.exp D) *
        (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
          (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) 0 u t) := by
    intro t
    simp only [hpoint]
    exact ENNReal.tsum_mul_left
  have hnorm : ∀ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
        (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) 0 u t) =
      ENNReal.ofReal (Real.exp (-D)) *
        (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t) := by
    intro t
    rw [hsum t, ← mul_assoc, hexp', one_mul]
  have hmeasN : Measurable (fun t => ∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) 0 u t) := by
    simp only [hnorm]
    exact measurable_const.mul hmeasG
  have hsquare : ∀ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t) ^ 2 =
      ENNReal.ofReal (Real.exp (2 * D)) *
        (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
          (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) 0 u t) ^ 2 := by
    intro t
    rw [hsum t, mul_pow, hD2]
  calc
    (∫⁻ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n G 0 u t) ^ 2
        ∂State.treeKernel (offspringKernel φ μ) (some 0))
        = ENNReal.ofReal (Real.exp (2 * D)) *
          (∫⁻ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
            (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) 0 u t) ^ 2
            ∂State.treeKernel (offspringKernel φ μ) (some 0)) := by
          simp_rw [hsquare]
          exact lintegral_const_mul _ (hmeasN.pow_const 2)
    _ ≤ ENNReal.ofReal (Real.exp (2 * D)) *
          spinalSecondMomentBound φ μ hboundary defaultChild n
            (fun h => ENNReal.ofReal (Real.exp (-D)) * G h) U := by
      gcongr
      exact hsecond

/-- The marked `exp(-cV)` corridor payoff has a finite, explicit spinal second
moment. With the corridor lower bound `lower` and terminal upper bound `U`,
  `∫ (Σ_u exp(-c V(u)) 1{corridor})^2 <= exp (-2 c lower) * envelope`.
`D = -c lower` and `U` are proved from the corridor inequalities, not assumed. -/
theorem lintegral_stateTreeMarkedPathPayoff_sq_le_spinal_mrca
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    {c : ℝ} (hc : 0 < c) (corridor : Set (Fin (n + 1) → ℝ)) (hcorr : MeasurableSet corridor)
    {lower U : ℝ}
    (hlower : ∀ h ∈ corridor, lower ≤ h ⟨n, Nat.lt_succ_self n⟩)
    (hupper : ∀ h ∈ corridor, h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (hmeasG : Measurable (fun t => ∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        corridor.indicator (fun _ => 1) h) 0 u t)) :
    (∫⁻ t, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
        (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          corridor.indicator (fun _ => 1) h) 0 u t) ^ 2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp (2 * (-c * lower))) *
        spinalSecondMomentBound φ μ hboundary defaultChild n
          (fun h => ENNReal.ofReal (Real.exp (-(-c * lower))) *
            (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
              corridor.indicator (fun _ => 1) h)) U := by
  have hD : ∀ h, (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
      corridor.indicator (fun _ => 1) h) ≤ ENNReal.ofReal (Real.exp (-c * lower)) := by
    intro h
    by_cases hin : h ∈ corridor
    · have hle : -c * h ⟨n, Nat.lt_succ_self n⟩ ≤ -c * lower := by
        nlinarith [hlower h hin, hc]
      calc
        ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            corridor.indicator (fun _ => 1) h
            = ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) := by
          rw [Set.indicator_of_mem hin, mul_one]
        _ ≤ ENNReal.ofReal (Real.exp (-c * lower)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)
    · rw [Set.indicator_of_notMem hin, mul_zero]
      exact zero_le
  have hGend : ∀ h, (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
      corridor.indicator (fun _ => 1) h) ≠ 0 → h ⟨n, Nat.lt_succ_self n⟩ ≤ U := by
    intro h hne
    have hin : h ∈ corridor := by
      by_contra hcon
      exact hne (by rw [Set.indicator_of_notMem hcon, mul_zero])
    exact hupper h hin
  have hweight : Measurable (fun h : Fin (n + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_pi_apply _)))
  have hG : Measurable (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
      corridor.indicator (fun _ => 1) h) :=
    hweight.mul (measurable_const.indicator hcorr)
  exact lintegral_stateTreePathPayoff_weighted_sq_le_spinal_mrca φ μ hboundary
    defaultChild n (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
      corridor.indicator (fun _ => 1) h) hG hD U hGend hmeasG

/-- The unweighted corridor indicator is dominated by `exp (c U)` times the
marked weight `exp (-c V)`, because the corridor terminal satisfies `V ≤ U`.
This is the comparison that aligns the first-moment count (unweighted) with the
second-moment count (marked `exp(-cV)`) of Mallein arXiv:1503.03762v2
Lemma 3.4. -/
theorem corridor_indicator_le_weighted
    {c U : ℝ} (_hc : 0 < c) {n : ℕ} (corridor : Set (Fin (n + 1) → ℝ))
    (hupper : ∀ h ∈ corridor, h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (h : Fin (n + 1) → ℝ) :
    corridor.indicator (fun _ => 1) h ≤
      ENNReal.ofReal (Real.exp (c * U)) *
        (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          corridor.indicator (fun _ => 1) h) := by
  by_cases hin : h ∈ corridor
  · rw [Set.indicator_of_mem hin, mul_one,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) from by simp]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    nlinarith [hupper h hin]
  · rw [Set.indicator_of_notMem hin]
    exact zero_le

/-- Pointwise comparison of the unweighted and marked corridor counts: the
unweighted `pathGeneration` is dominated by `exp (c U)` times the marked
`exp(-cV)` count. This is the first-moment / second-moment object alignment. -/
theorem pathGeneration_le_weighted_pathGeneration
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (n : ℕ) {c U a : ℝ} (hc : 0 < c)
    (corridor : Set (Fin (n + 1) → ℝ))
    (hupper : ∀ h ∈ corridor, h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (t : StepField ι E) :
    pathGeneration φ n (corridor.indicator (fun _ => 1)) a t ≤
      ENNReal.ofReal (Real.exp (c * U)) *
        pathGeneration φ n (fun h =>
          ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            corridor.indicator (fun _ => 1) h) a t := by
  rw [← tsum_stateTreePathPayoff_eq_pathGeneration φ n (corridor.indicator (fun _ => 1)) a,
    ← tsum_stateTreePathPayoff_eq_pathGeneration φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        corridor.indicator (fun _ => 1) h) a, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun u => ?_)
  unfold stateTreePathPayoff
  split_ifs with hu hs
  · exact corridor_indicator_le_weighted hc corridor hupper _
  · rw [mul_zero]
  · rw [mul_zero]

/-- Integral form of the first-moment / second-moment alignment: with the
entrance first moment `a₀ ≤ ∫ (unweighted corridor count)`, the marked count
`M_w = ∫ exp(-cV) 1{corridor}` satisfies `exp (-cU) · a₀ ≤ ∫ M_w`. -/
theorem lintegral_pathGeneration_weighted_ge_firstMoment
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (n : ℕ) {c U a : ℝ} (hc : 0 < c)
    (corridor : Set (Fin (n + 1) → ℝ)) (hcorr : MeasurableSet corridor)
    (hupper : ∀ h ∈ corridor, h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (a₀ : ℝ≥0∞)
    (ha : a₀ ≤ ∫⁻ t, pathGeneration φ n (corridor.indicator (fun _ => 1)) a t
      ∂offspringFieldLaw μ) :
    ENNReal.ofReal (Real.exp (-c * U)) * a₀ ≤
      ∫⁻ t, pathGeneration φ n (fun h =>
        ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          corridor.indicator (fun _ => 1) h) a t ∂offspringFieldLaw μ := by
  have hexp'' : ENNReal.ofReal (Real.exp (-c * U)) * ENNReal.ofReal (Real.exp (c * U)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp
  have hweight : Measurable (fun h : Fin (n + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_pi_apply _)))
  have hG : Measurable (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
      corridor.indicator (fun _ => 1) h) :=
    hweight.mul (measurable_const.indicator hcorr)
  have hpoint : (∫⁻ t, pathGeneration φ n (corridor.indicator (fun _ => 1)) a t
        ∂offspringFieldLaw μ) ≤
      ENNReal.ofReal (Real.exp (c * U)) *
        (∫⁻ t, pathGeneration φ n (fun h =>
          ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            corridor.indicator (fun _ => 1) h) a t ∂offspringFieldLaw μ) := by
    calc
      (∫⁻ t, pathGeneration φ n (corridor.indicator (fun _ => 1)) a t
          ∂offspringFieldLaw μ)
          ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (c * U)) *
              pathGeneration φ n (fun h =>
                ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
                  corridor.indicator (fun _ => 1) h) a t ∂offspringFieldLaw μ :=
        lintegral_mono (fun t => pathGeneration_le_weighted_pathGeneration φ n hc corridor hupper t)
      _ = ENNReal.ofReal (Real.exp (c * U)) *
            (∫⁻ t, pathGeneration φ n (fun h =>
              ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
                corridor.indicator (fun _ => 1) h) a t ∂offspringFieldLaw μ) :=
        lintegral_const_mul _ (pathGeneration_measurable φ n hG a)
  calc
    ENNReal.ofReal (Real.exp (-c * U)) * a₀
        ≤ ENNReal.ofReal (Real.exp (-c * U)) *
            (ENNReal.ofReal (Real.exp (c * U)) *
              (∫⁻ t, pathGeneration φ n (fun h =>
                ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
                  corridor.indicator (fun _ => 1) h) a t ∂offspringFieldLaw μ)) := by
          gcongr
          exact ha.trans hpoint
    _ = (∫⁻ t, pathGeneration φ n (fun h =>
          ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            corridor.indicator (fun _ => 1) h) a t ∂offspringFieldLaw μ) := by
          rw [← mul_assoc, hexp'', one_mul]

/-- A nonzero marked payoff term is a nonzero unweighted corridor payoff term:
the marked weight `exp(-cV)` is strictly positive. -/
theorem stateTreePathPayoff_marked_ne_zero_imp_corridor
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (n : ℕ) {c a : ℝ} (corridor : Set (Fin (n + 1) → ℝ))
    (u : List ι) (t : List ι → Option ℝ) :
    stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        corridor.indicator (fun _ => 1) h) a u t ≠ 0 →
    stateTreePathPayoff (ι := ι) (X := E) φ n
      (corridor.indicator (fun _ => 1)) a u t ≠ 0 := by
  intro hu
  unfold stateTreePathPayoff at hu ⊢
  split_ifs at hu ⊢ with hl hs
  · intro h0
    exact hu (by simp only []; rw [h0, mul_zero])
  · exact absurd rfl hu
  · exact absurd rfl hu

/-- The marked count's support is contained in the unweighted corridor count's
support: `M_w ≠ 0 → M ≠ 0`, hence `P(M_w ≠ 0) ≤ P(M ≠ 0)`. -/
theorem tsum_stateTreePathPayoff_marked_ne_zero_imp
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (φ : Potential E) (n : ℕ) {c a : ℝ} (corridor : Set (Fin (n + 1) → ℝ))
    (t : List ι → Option ℝ) :
    (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        corridor.indicator (fun _ => 1) h) a u t) ≠ 0 →
    (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
      (corridor.indicator (fun _ => 1)) a u t) ≠ 0 := by
  intro hne h0
  have hex : ∃ u, stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        corridor.indicator (fun _ => 1) h) a u t ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (tsum_eq_zero_iff.mpr h)
  obtain ⟨u, hu⟩ := hex
  exact (stateTreePathPayoff_marked_ne_zero_imp_corridor φ n corridor u t hu)
    (tsum_eq_zero_iff.mp h0 u)

/-- Final marked Paley--Zygmund survival bound, with all three ingredients on
the *same* marked count `M_w = Σ_u exp(-cV) 1{corridor}`: the entrance first
moment (`ha`), the first/second-moment alignment, the finite spinal second
moment, and the support inclusion. The finiteness of the second moment remains
a separate obligation `hb_top`. -/
theorem measure_pathGeneration_ne_zero_ge_of_markedCorridor_marked
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    {c lower U : ℝ} (hc : 0 < c)
    (G : Set (Fin (n + 1) → ℝ)) (hGm : MeasurableSet G)
    (hlower : ∀ h ∈ G, lower ≤ h ⟨n, Nat.lt_succ_self n⟩)
    (hupper : ∀ h ∈ G, h ⟨n, Nat.lt_succ_self n⟩ ≤ U)
    (hmeasG : Measurable (fun t => ∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        G.indicator (fun _ => 1) h) 0 u t))
    (a₀ : ℝ≥0∞)
    (ha : a₀ ≤ ∫⁻ ω, pathGeneration φ n (G.indicator (fun _ => 1)) 0 ω
      ∂offspringFieldLaw μ)
    (hb0 : 0 < ENNReal.ofReal (Real.exp (2 * (-c * lower))) *
      spinalSecondMomentBound φ μ hboundary defaultChild n
        (fun h => ENNReal.ofReal (Real.exp (-(-c * lower))) *
          (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            G.indicator (fun _ => 1) h)) U)
    (hb0_top : ENNReal.ofReal (Real.exp (2 * (-c * lower))) *
      spinalSecondMomentBound φ μ hboundary defaultChild n
        (fun h => ENNReal.ofReal (Real.exp (-(-c * lower))) *
          (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            G.indicator (fun _ => 1) h)) U ≠ ∞) :
    (ENNReal.ofReal (Real.exp (-c * U)) * a₀) ^ 2 /
        (ENNReal.ofReal (Real.exp (2 * (-c * lower))) *
          spinalSecondMomentBound φ μ hboundary defaultChild n
            (fun h => ENNReal.ofReal (Real.exp (-(-c * lower))) *
              (ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
                G.indicator (fun _ => 1) h)) U) ≤
      (offspringFieldLaw μ) {ω | pathGeneration φ n (G.indicator (fun _ => 1)) 0 ω ≠ 0} := by
  have hfirst := lintegral_pathGeneration_weighted_ge_firstMoment φ μ n hc G hGm
    hupper a₀ ha
  have hfirst' : ENNReal.ofReal (Real.exp (-c * U)) * a₀ ≤
      ∫⁻ ω, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
        (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          G.indicator (fun _ => 1) h) 0 u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 ω))
        ∂offspringFieldLaw μ := by
    have heq : (∫⁻ ω, (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
        (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          G.indicator (fun _ => 1) h) 0 u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 ω)) ∂offspringFieldLaw μ)
        = ∫⁻ ω, pathGeneration φ n (fun h =>
          ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
            G.indicator (fun _ => 1) h) 0 ω ∂offspringFieldLaw μ :=
      lintegral_congr (fun ω => tsum_stateTreePathPayoff_eq_pathGeneration φ n
        (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          G.indicator (fun _ => 1) h) 0 ω)
    rw [heq]
    exact hfirst
  have hsecond := lintegral_stateTreeMarkedPathPayoff_sq_le_spinal_mrca φ μ hboundary
    defaultChild n hc G hGm hlower hupper hmeasG
  have hprob := measure_spinePayoffTree_ne_zero_ge φ μ n 0
    (stateTreePathPayoff (ι := ι) (X := E) φ n
      (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
        G.indicator (fun _ => 1) h) 0) hmeasG _ _ hsecond hfirst' hb0 hb0_top
  have hmono : (offspringFieldLaw μ) {ω | (∑' u, stateTreePathPayoff (ι := ι) (X := E) φ n
        (fun h => ENNReal.ofReal (Real.exp (-c * h ⟨n, Nat.lt_succ_self n⟩)) *
          G.indicator (fun _ => 1) h) 0 u
        (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 ω)) ≠ 0} ≤
      (offspringFieldLaw μ) {ω | pathGeneration φ n (G.indicator (fun _ => 1)) 0 ω ≠ 0} := by
    refine measure_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [← tsum_stateTreePathPayoff_eq_pathGeneration φ n (G.indicator (fun _ => 1)) 0 ω]
    exact tsum_stateTreePathPayoff_marked_ne_zero_imp (ι := ι) (E := E) φ n G
      (Combinatorics.Branching.stateTree (fun y (e : E) => y + φ e) 0 ω) hω
  exact hprob.trans hmono

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end
