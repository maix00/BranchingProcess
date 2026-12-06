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
  is the absolute source corridor `V(w_k) ∈ [lower k, upper k]` for `k ≤ n`
  together with the relative sibling budget `ξ(w_k) ≤ budget` for `k < n`.
  Under `terminalLower ≤ lower n` this is the source marked event; the
  terminal window is then enforced by the corridor at time `n`.
- `prefixBox` is the one-step box `[x,y] × (-∞,markBound]`.
- `restartedMarkedPayoff` is the payoff of the marked path count on the
  restarted-window event with the sibling budget.
- `tailBlockEntrance` is the uniform tail block: for every restart position
  `z ∈ [zL,zU]`, the shifted corridor `z + S_j ∈ [lower (p+j), upper (p+j)]`,
  the sibling budget, and the terminal window.
- `markedEntranceProbability_ge` is the floor-restart estimate
  `ν([x,y]×(-∞,markBound])^p · P(tailBlockEntrance) ≤ P(sourceMarkedEntrance)`
  for `p ≤ n`, when every prefix increment in `[x,y]` keeps the prefix in the
  corridor and puts the restart position in `[zL,zU]`.
- `lintegral_relativeMarkedPathCount_ge_of_markedEntrance` is the resulting
  first-moment lower estimate, obtained by combining the probability estimate
  with the marked many-to-one exponential bound
  `lintegral_relativeMarkedPathCount_ge`.

These formalize the floor-restart probability estimate in the proof of
B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 3.4, pp. 9–10, in the reflected `exp(-V)` orientation. The source's
`inf_z` over the absolute restart position is replaced by the probability of
the uniform tail block, which is contained in every shifted tail event; this
is a conservative lower bound. The source's one-step positivity
`P̂(V(w_1)∈[x,y], ξ(w_1)≤A)>0` and the sharp uniform tail estimate are not
assumed here; they can be supplied separately.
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
corridor at every time `k ≤ n` and the relative sibling budget at every strict
ancestor `k < n`. When `terminalLower ≤ lower n`, the corridor at time `n`
also enforces the source terminal window `terminalLower ≤ V(w_n)`. -/
def sourceMarkedEntrance (n : ℕ) (x budget : ℝ)
    (lower upper : ℕ → ℝ) : Set (ℕ → ℝ × ℝ) :=
  {s | (∀ k ≤ n, x + AdditivePath.displacement k (fun i => (s i).1) ∈
        Set.Icc (lower k) (upper k)) ∧
      (∀ k < n, (s k).2 ≤ budget)}

/-- The one-step prefix box `[x,y] × (-∞, markBound]`. -/
def prefixBox (x y markBound : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x y ×ˢ Set.Iic markBound

/-- The restarted marked payoff of the many-to-one count: the indicator of the
restarted-window event together with the sibling budget. -/
noncomputable def restartedMarkedPayoff (window : ℕ → Set ℝ) (budget : ℝ) (n : ℕ) :
    (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
  fun p => if Process.Path.InRestartedWindows 0 window p.1 ∧
    ∀ j : Fin n, p.2 j ≤ budget then 1 else 0

/-- The uniform tail block at the restart: every restart position in
`[zL,zU]` keeps the shifted corridor, the sibling budget holds, and the
terminal window holds. -/
def tailBlockEntrance (p n : ℕ) (zL zU terminalLower budget : ℝ)
    (lower upper : ℕ → ℝ) : Set (Fin (n - p) → ℝ × ℝ) :=
  {t | (∀ j : Fin (n - p),
        blockFirstSum t (j.val + 1) ∈
          Set.Icc (lower (p + (j.val + 1)) - zL)
            (upper (p + (j.val + 1)) - zU)) ∧
      (∀ j : Fin (n - p), (t j).2 ≤ budget) ∧
      terminalLower - zL ≤ blockFirstSum t (n - p)}

/-- The tail block event is measurable. -/
theorem measurableSet_tailBlockEntrance (p n : ℕ) (zL zU terminalLower budget : ℝ)
    (lower upper : ℕ → ℝ) :
    MeasurableSet (tailBlockEntrance p n zL zU terminalLower budget lower upper) := by
  have hEq : tailBlockEntrance p n zL zU terminalLower budget lower upper =
      (⋂ j : Fin (n - p), {t : Fin (n - p) → ℝ × ℝ |
          blockFirstSum t (j.val + 1) ∈
            Set.Icc (lower (p + (j.val + 1)) - zL)
              (upper (p + (j.val + 1)) - zU)}) ∩
        ((⋂ j : Fin (n - p), {t : Fin (n - p) → ℝ × ℝ | (t j).2 ≤ budget}) ∩
          {t : Fin (n - p) → ℝ × ℝ |
            terminalLower - zL ≤ blockFirstSum t (n - p)}) := by
    ext t
    simp only [tailBlockEntrance, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [hEq]
  have h1 : MeasurableSet (⋂ j : Fin (n - p), {t : Fin (n - p) → ℝ × ℝ |
      blockFirstSum t (j.val + 1) ∈
        Set.Icc (lower (p + (j.val + 1)) - zL)
          (upper (p + (j.val + 1)) - zU)}) :=
    MeasurableSet.iInter fun j =>
      measurableSet_Icc.preimage (measurable_blockFirstSum (j.val + 1))
  have h2 : MeasurableSet (⋂ j : Fin (n - p), {t : Fin (n - p) → ℝ × ℝ |
      (t j).2 ≤ budget}) :=
    MeasurableSet.iInter fun j =>
      measurableSet_le (measurable_snd.comp (measurable_pi_apply j)) measurable_const
  have h3 : MeasurableSet {t : Fin (n - p) → ℝ × ℝ |
      terminalLower - zL ≤ blockFirstSum t (n - p)} :=
    measurableSet_le measurable_const (measurable_blockFirstSum (n - p))
  exact h1.inter (h2.inter h3)

/-- The prefix box event is measurable in the first `p` coordinates. -/
private theorem measurableSet_prefixBox_coordinates (p : ℕ) (x y markBound : ℝ) :
    MeasurableSet (Set.pi Set.univ (fun _ : Fin p => prefixBox x y markBound)) :=
  MeasurableSet.pi Set.countable_univ fun _ _ =>
    measurableSet_Icc.prod measurableSet_Iic

/-- Floor-restart marked probability estimate. -/
theorem markedEntranceProbability_ge
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {x y markBound zL zU terminalLower budget : ℝ}
    (hmark : markBound ≤ budget)
    {p n : ℕ} (hp : p ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (x + k * x) (x + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (x + p * x) (x + p * y) ⊆ Set.Icc zL zU) :
    (ν (prefixBox x y markBound)) ^ p *
        (Measure.pi (fun _ : Fin (n - p) => ν))
          (tailBlockEntrance p n zL zU terminalLower budget lower upper)
      ≤ iidSequenceLaw ν (sourceMarkedEntrance n x budget lower upper) := by
  let box := prefixBox x y markBound
  let pre : Set (ℕ → ℝ × ℝ) := {s | ∀ k < p, s k ∈ box}
  let blockPre := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 p
  let block0 := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 (n - p)
  let block := Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) p (n - p)
  let tail := tailBlockEntrance p n zL zU terminalLower budget lower upper
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Iic
  have hpre : MeasurableSet pre := by
    rw [show pre = blockPre ⁻¹' Set.pi Set.univ (fun _ : Fin p => box) by
      ext s
      simp [pre, blockPre, Combinatorics.Sequence.blockCoordinates, Fin.forall_iff]]
    exact (measurableSet_prefixBox_coordinates p x y markBound).preimage
      (measurable_blockCoordinates 0 p)
  have hpreMass : iidSequenceLaw ν pre = (ν box) ^ p := by
    simpa [pre, box] using iidSequenceLaw_measure_forall_lt ν box hbox p
  have htail : MeasurableSet tail :=
    measurableSet_tailBlockEntrance p n zL zU terminalLower budget lower upper
  have hpreFiltration : MeasurableSet[sequencePrefixFiltration (E := ℝ × ℝ) p] pre := by
    rw [sequencePrefixFiltration_eq_comap_blockCoordinates p]
    exact (MeasurableSpace.measurableSet_comap).2
      ⟨Set.pi Set.univ (fun _ : Fin p => box),
        measurableSet_prefixBox_coordinates p x y markBound, by
          ext s
          simp [pre, Combinatorics.Sequence.blockCoordinates, Fin.forall_iff]⟩
  have hfactor := iidSequenceLaw_measure_prefix_inter_block_eq_mul
    ν p (n - p) pre hpreFiltration tail htail
  have hblockMass :
      (iidSequenceLaw ν) (block0 ⁻¹' tail) =
        (Measure.pi (fun _ : Fin (n - p) => ν)) tail :=
    iidSequenceLaw_measure_blockCoordinates_preimage_eq_pi ν 0 (n - p) tail htail
  have hsubset : pre ∩ block ⁻¹' tail ⊆
      sourceMarkedEntrance n x budget lower upper := by
    rintro s ⟨hs, ht⟩
    let z := x + AdditivePath.displacement p (fun i => (s i).1)
    have hstep (k : ℕ) (hk : k < p) : (s k).1 ∈ Set.Icc x y := (hs k hk).1
    have hmarkStep (k : ℕ) (hk : k < p) : (s k).2 ≤ markBound := (hs k hk).2
    have hsumBounds (k : ℕ) (hk : k ≤ p) :
        (k : ℝ) * x ≤ AdditivePath.displacement k (fun i => (s i).1) ∧
          AdditivePath.displacement k (fun i => (s i).1) ≤ (k : ℝ) * y := by
      constructor
      · calc (k : ℝ) * x = ∑ _i ∈ Finset.range k, x := by
              simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ i ∈ Finset.range k, (s i).1 :=
              Finset.sum_le_sum fun i hi => (hstep i (by
                have := Finset.mem_range.mp hi; omega)).1
          _ = AdditivePath.displacement k (fun i => (s i).1) := rfl
      · calc AdditivePath.displacement k (fun i => (s i).1)
              = ∑ i ∈ Finset.range k, (s i).1 := rfl
          _ ≤ ∑ _i ∈ Finset.range k, y :=
              Finset.sum_le_sum fun i hi => (hstep i (by
                have := Finset.mem_range.mp hi; omega)).2
          _ = (k : ℝ) * y := by simp [Finset.sum_const, mul_comm]
    have hzMem : z ∈ Set.Icc zL zU :=
      hrange ⟨by dsimp [z]; linarith [(hsumBounds p le_rfl).1],
        by dsimp [z]; linarith [(hsumBounds p le_rfl).2]⟩
    have hblockEqAux (m : ℕ) (hm : m ≤ n - p) :
        blockFirstSum (block s) m = AdditivePath.blockSum p m (fun i => (s i).1) := by
      rw [blockFirstSum, AdditivePath.displacement,
        AdditivePath.blockSum_eq_displacement_natAdd, AdditivePath.displacement]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n - p := by
        have := Finset.mem_range.mp hi
        omega
      simp [block, Combinatorics.Sequence.blockCoordinates, hi']
    have hdispAux (m : ℕ) (hm : m ≤ n - p) :
        AdditivePath.displacement (p + m) (fun i => (s i).1) =
          AdditivePath.displacement p (fun i => (s i).1) +
            AdditivePath.blockSum p m (fun i => (s i).1) := by
      rw [AdditivePath.displacement_add, AdditivePath.blockSum_eq_displacement_natAdd]
    have hcorridor (k : ℕ) (hk : k ≤ n) :
        x + AdditivePath.displacement k (fun i => (s i).1) ∈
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
        have htTail : block s ∈ tail := ht
        dsimp [tail] at htTail
        have htailMem : blockFirstSum (block s) m ∈
            Set.Icc (lower k - zL) (upper k - zU) := by
          have h := htTail.1 j
          rw [hjval, hkEq] at h
          exact h
        have hblockEq := hblockEqAux m hmn
        have hdisp : AdditivePath.displacement k (fun i => (s i).1) =
            AdditivePath.displacement p (fun i => (s i).1) +
              AdditivePath.blockSum p m (fun i => (s i).1) := by
          rw [show k = p + m by omega]
          exact hdispAux m hmn
        rw [hblockEq] at htailMem
        rw [hdisp, ← add_assoc]
        change z + AdditivePath.blockSum p m (fun i => (s i).1) ∈
          Set.Icc (lower k) (upper k)
        constructor <;> linarith [htailMem.1, htailMem.2, hzMem.1, hzMem.2]
    refine ⟨hcorridor, ?_⟩
    intro k hk
    by_cases hkp : k < p
    · exact (hmarkStep k hkp).trans hmark
    · have hpk : p ≤ k := Nat.le_of_not_gt hkp
      let j : Fin (n - p) := ⟨k - p, by omega⟩
      have htTail : block s ∈ tail := ht
      dsimp [tail] at htTail
      have h := htTail.2.1 j
      have hj : (j : ℕ) = k - p := rfl
      have hkEq : p + (k - p) = k := by omega
      simpa [block, Combinatorics.Sequence.blockCoordinates, hj, hkEq] using h
  calc
    (ν box) ^ p * (Measure.pi (fun _ : Fin (n - p) => ν)) tail
        = (iidSequenceLaw ν) pre * (iidSequenceLaw ν) (block0 ⁻¹' tail) := by
          rw [hpreMass, ← hblockMass]
    _ = (iidSequenceLaw ν) (pre ∩ block ⁻¹' tail) := hfactor.symm
    _ ≤ (iidSequenceLaw ν) (sourceMarkedEntrance n x budget lower upper) :=
      measure_mono hsubset

/-- Source first-moment lower estimate at the floor restart: combine the
floor-restart probability estimate with the marked many-to-one exponential
bound. The right side is the actual marked path-count first moment on the
restarted corridor event. -/
theorem lintegral_relativeMarkedPathCount_ge_of_markedEntrance
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {x y markBound zL zU terminalLower budget : ℝ}
    (hmark : markBound ≤ budget)
    {p n : ℕ} (hp : p ≤ n)
    (lower upper : ℕ → ℝ)
    (hprefix : ∀ k ≤ p, Set.Icc (x + k * x) (x + k * y) ⊆
      Set.Icc (lower k) (upper k))
    (hrange : Set.Icc (x + p * x) (x + p * y) ⊆ Set.Icc zL zU)
    (hterminalCorridor : terminalLower ≤ lower n)
    (d : ℝ) :
    ENNReal.ofReal (Real.exp (terminalLower - x)) *
        ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
            (prefixBox x y markBound) ^ p *
          (Measure.pi (fun _ : Fin (n - p) =>
            tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)))
            (tailBlockEntrance p n zL zU terminalLower budget lower upper))
      ≤ ∫⁻ t, State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedMarkedPayoff
            (fun k => {y | x + y ∈ Set.Icc (lower k) (upper k)}) budget n) t
          ∂State.treeKernel (offspringKernel φ μ) (some x) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let window : ℕ → Set ℝ := fun k => {y | x + y ∈ Set.Icc (lower k) (upper k)}
  have hwindow : ∀ k, MeasurableSet (window k) := fun k =>
    measurableSet_Icc.preimage (by fun_prop : Measurable (fun y : ℝ => x + y))
  have hterminal : ∀ s : ℕ → ℝ × ℝ,
      Process.Path.InRestartedWindows 0 window
          (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) →
        terminalLower ≤ ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)
          ⟨n, Nat.lt_succ_self n⟩ := by
    intro s hs
    have h := hs ⟨n, Nat.lt_succ_self n⟩
    have hanchor : Process.Path.restartAnchor 0 n = 0 := by
      simp [Process.Path.restartAnchor]
    simp only [hanchor, window, Set.mem_ofPred_eq,
      ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
      add_zero, add_sub_cancel_left] at h
    rw [ProbabilityTheory.RandomWalk.history_apply]
    exact hterminalCorridor.trans h.1
  have hEventEq : sourceMarkedEntrance n x budget lower upper =
      {s : ℕ → ℝ × ℝ |
        Process.Path.InRestartedWindows 0 window
            (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) ∧
          ∀ j : Fin n, (s j).2 ≤ budget} := by
    ext s
    constructor
    · rintro ⟨hcorr, hmark⟩
      refine ⟨?_, ?_⟩
      · intro k
        have h := hcorr k.val (by omega)
        have hanchor : Process.Path.restartAnchor 0 (k : ℕ) = 0 := by
          simp [Process.Path.restartAnchor]
        simp only [hanchor, window, Set.mem_ofPred_eq,
          ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
          add_zero, add_sub_cancel_left]
        simpa [ProbabilityTheory.RandomWalk.history_apply] using h
      · intro j
        exact hmark j.val j.isLt
    · rintro ⟨hcorr, hmark⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        have h := hcorr ⟨k, by omega⟩
        have hanchor : Process.Path.restartAnchor 0 (k : ℕ) = 0 := by
          simp [Process.Path.restartAnchor]
        simp only [hanchor, window, Set.mem_ofPred_eq,
          ProbabilityTheory.RandomWalk.history_apply, AdditivePath.displacement_zero,
          add_zero, add_sub_cancel_left] at h
        simpa [ProbabilityTheory.RandomWalk.history_apply] using h
      · intro k hk
        exact hmark ⟨k, hk⟩
  have hexp := lintegral_relativeMarkedPathCount_ge φ μ hb x d n 0 window hwindow
    terminalLower budget hterminal
  have hprob : (ν (prefixBox x y markBound)) ^ p *
        (Measure.pi (fun _ : Fin (n - p) => ν))
          (tailBlockEntrance p n zL zU terminalLower budget lower upper)
      ≤ iidSequenceLaw ν (sourceMarkedEntrance n x budget lower upper) :=
    @markedEntranceProbability_ge ν
      (tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ))
      x y markBound zL zU terminalLower budget hmark p n hp lower upper hprefix hrange
  calc
    ENNReal.ofReal (Real.exp (terminalLower - x)) *
        (ν (prefixBox x y markBound) ^ p *
          (Measure.pi (fun _ : Fin (n - p) => ν))
            (tailBlockEntrance p n zL zU terminalLower budget lower upper))
        ≤ ENNReal.ofReal (Real.exp (terminalLower - x)) *
            (iidSequenceLaw ν)
              (sourceMarkedEntrance n x budget lower upper) := by
          gcongr
    _ = ENNReal.ofReal (Real.exp (terminalLower - x)) *
            (iidSequenceLaw ν) {s : ℕ → ℝ × ℝ |
              Process.Path.InRestartedWindows 0 window
                  (ProbabilityTheory.RandomWalk.history n x (fun j => (s j).1)) ∧
                ∀ j : Fin n, (s j).2 ≤ budget} := by
          rw [hEventEq]
    _ ≤ ∫⁻ t, State.markedPathCount d
          (relativeSpinalWeight (ι := ι) realPotential) n
          (restartedMarkedPayoff
            (fun k => {y | x + y ∈ Set.Icc (lower k) (upper k)}) budget n) t
          ∂State.treeKernel (offspringKernel φ μ) (some x) := hexp

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end
