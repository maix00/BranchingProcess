/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedCorridor
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Concatenation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Immigration.Observation

namespace BranchProc

/-!
# Finiteness of the marked-corridor MRCA envelope

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine.Additive`:

* `markedSpinalData` is the ancestral data of a length-`n` spinal candidate:
  the corridor membership of its positions, its terminal window and the exact
  sibling cutoffs `ξ ≤ siblingCutoff` at its strict ancestors.
* `markedSpinalEvent` is the event that some length-`n` ancestral path is
  spinal and carries that data.
* `measurableSet_markedSpinalEvent` observes it in the stopped information at
  the first normal entrance.
* `lintegral_markedStateTreePathPayoff_sibling_le_exp_mul_totalWeight` bounds
  the actual off-diagonal marked payoff sum over one sibling family by the
  terminal exponential weight times the remaining normal generation mass.
* `lintegral_markedPathCount_envelope_ne_top` proves the finiteness of the
  MRCA envelope `exp U * (spine term + sibling sum)` from the exact sibling
  cutoff and a finite lower bound of the lower corridor.
* `measure_markedPathCount_ne_zero_ge_of_markedCorridor_xi` is the Lemma 3.4
  survival bound with the real `ξ`-cutoff second moment and no separate
  finiteness hypothesis.

The envelope proof conditions the sibling descendant payoff on the stopped
information at the first normal entrance and on the sibling root. That
conditional law is the original `Q`-tree, so the endpoint exponential weight
of each sibling contribution integrates to its stopped coefficient; the
remaining numerical sum is the sibling summation of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2, proof of
Lemma 3.4, p.11, in the reflected `exp(-position)` convention. No ordinary
first moment under the spine measure is used.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal _root_.Classical

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive

set_option backward.isDefEq.respectTransparency false

/-- Ancestral data of a length-`n` spinal candidate: the positions along the
path stay in the marked corridor, and the exact relative spinal weight at every
strict ancestor is at most `siblingCutoff`. -/
noncomputable def markedSpinalData {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) (u : List ι) :
    Set ((Fin (u.length + 1) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) ×
      (Fin u.length → Step ι (ℝ ⊕ (ofWeight (ι := ι) weight).domain))) :=
  {p | u.length = n ∧
    Process.Path.InRestartedWindows 0 window (fun k : Fin (u.length + 1) =>
      (p.1 k).elim d (Sum.elim id Subtype.val)) ∧
    ∀ k : Fin u.length,
      relativeSpinalWeight realPotential
        ((fun i => (p.2 k i).map (Sum.elim id Subtype.val)), u.get k) ≤ siblingCutoff}

/-- The event that some length-`n` ancestral path is spinal and carries the
marked-corridor ancestral data. -/
noncomputable def markedSpinalEvent {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ) :
    Set (Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) :=
  {x | ∃ u : List ι, u.length = n ∧
    (∀ k : Fin (u.length + 1), (State.stateAt ((), u.take k.1) x).any Sum.isRight = true) ∧
    ((fun k : Fin (u.length + 1) => State.stateAt ((), u.take k.1) x),
      (fun k : Fin u.length => State.offspringStates ((), u.take k.1) x)) ∈
        markedSpinalData n window siblingCutoff d u}

/-- The role-valued realized tree read from a generation path. -/
noncomputable def pathTree {ι : Type*}
    (x : Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) :
    List ι → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain) :=
  fun w => x w.length ((), w.get)

/-- A length-`n` path that is spinal and carries the marked-corridor data. -/
def markedSpinalPath {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ)
    (t : List ι → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) (w : List ι) : Prop :=
  w.length = n ∧
  (∀ k : Fin (w.length + 1), ∃ a, t (w.take k.1) = some (Sum.inr a)) ∧
  Process.Path.InRestartedWindows 0 window (fun k : Fin (w.length + 1) =>
    (t (w.take k.1)).elim d (Sum.elim id Subtype.val)) ∧
  ∀ k : Fin w.length,
    relativeSpinalWeight realPotential
      ((fun i => (t (w.take k.1 ++ [i])).map (Sum.elim id Subtype.val)), w.get k) ≤ siblingCutoff

/-- The spinal event is exactly the existence of a length-`n` spinal path with
the marked-corridor data. -/
theorem markedSpinalEvent_iff_exists_path {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (n : ℕ) (window : ℕ → Set ℝ) (siblingCutoff d : ℝ)
    (x : Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) :
    x ∈ markedSpinalEvent (ι := ι) n window siblingCutoff d ↔
      ∃ w : List ι, markedSpinalPath (ι := ι) n window siblingCutoff d (pathTree x) w := by
  constructor
  · rintro ⟨u, hlen, hspinal, hdata⟩
    refine ⟨u, hlen, ?_, hdata.2.1, hdata.2.2⟩
    intro k
    have h := hspinal k
    rw [show State.stateAt ((), u.take k.1) x = pathTree x (u.take k.1) from rfl] at h
    obtain ⟨y, hy, hright⟩ := Option.any_eq_true Sum.isRight _ |>.mp h
    cases y with
    | inl b => simp [Sum.isRight] at hright
    | inr a => exact ⟨a, hy⟩
  · rintro ⟨u, hlen, hspinal, hcorr, hmark⟩
    refine ⟨u, hlen, ?_, ?_⟩
    · intro k
      obtain ⟨a, ha⟩ := hspinal k
      show (State.stateAt ((), u.take k.1) x).any Sum.isRight = true
      rw [show State.stateAt ((), u.take k.1) x = pathTree x (u.take k.1) from rfl, ha]
      rfl
    · exact ⟨hlen, hcorr, hmark⟩

/-- The ancestral data set of a spinal candidate is measurable. -/
theorem measurableSet_markedSpinalData {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (n : ℕ) (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d : ℝ) (u : List ι) :
    MeasurableSet (markedSpinalData (ι := ι) n window siblingCutoff d u) := by
  classical
  have hpos : Measurable (fun o : Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain) =>
      o.elim d (Sum.elim id Subtype.val)) :=
    measurable_option_elim d (measurable_id.sumElim measurable_subtype_coe)
  have hcorr : MeasurableSet
      {p : (Fin (u.length + 1) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) ×
          (Fin u.length → Step ι (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) |
        Process.Path.InRestartedWindows 0 window
          (fun k : Fin (u.length + 1) => (p.1 k).elim d (Sum.elim id Subtype.val))} := by
    have he : {p : (Fin (u.length + 1) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) ×
          (Fin u.length → Step ι (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) |
        Process.Path.InRestartedWindows 0 window
          (fun k : Fin (u.length + 1) => (p.1 k).elim d (Sum.elim id Subtype.val))} =
        ⋂ k : Fin (u.length + 1), {p | (p.1 k).elim d (Sum.elim id Subtype.val) -
          (p.1 ⟨0, Nat.succ_pos u.length⟩).elim d (Sum.elim id Subtype.val) ∈ window k} := by
      ext p
      simp only [Process.Path.InRestartedWindows, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h k
        convert h k using 2
        simp only [Process.Path.restartAnchor]
        split_ifs <;> rfl
      · intro h k
        convert h k using 2
        simp only [Process.Path.restartAnchor]
        split_ifs <;> rfl
    rw [he]
    exact MeasurableSet.iInter fun k =>
      (hwindow k).preimage (((hpos.comp ((measurable_pi_apply k).comp measurable_fst)).sub
        (hpos.comp ((measurable_pi_apply (⟨0, Nat.succ_pos u.length⟩ : Fin (u.length + 1))).comp
          measurable_fst))))
  have hmark : MeasurableSet
      {p : (Fin (u.length + 1) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) ×
          (Fin u.length → Step ι (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) |
        ∀ k : Fin u.length,
          relativeSpinalWeight realPotential
            ((fun i => (p.2 k i).map (Sum.elim id Subtype.val)), u.get k) ≤ siblingCutoff} := by
    have he : {p : (Fin (u.length + 1) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) ×
          (Fin u.length → Step ι (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) |
        ∀ k : Fin u.length,
          relativeSpinalWeight realPotential
            ((fun i => (p.2 k i).map (Sum.elim id Subtype.val)), u.get k) ≤ siblingCutoff} =
        ⋂ k : Fin u.length, {p | relativeSpinalWeight realPotential
            ((fun i => (p.2 k i).map (Sum.elim id Subtype.val)), u.get k) ≤ siblingCutoff} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [he]
    refine MeasurableSet.iInter fun k => measurableSet_le ?_ measurable_const
    refine (relativeSpinalWeight_measurable (ι := ι) realPotential).comp ?_
    refine Measurable.prodMk ?_ measurable_const
    exact measurable_pi_iff.mpr fun i =>
      (measurable_option_map (measurable_id.sumElim measurable_subtype_coe)).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))
  have hlen : MeasurableSet
      {p : (Fin (u.length + 1) → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) ×
          (Fin u.length → Step ι (ℝ ⊕ (ofWeight (ι := ι) weight).domain)) | u.length = n} := by
    by_cases h : u.length = n <;> simp [h]
  rw [markedSpinalData]
  exact hlen.inter (hcorr.inter hmark)

/-- The spinal marked-corridor event is observed at the first normal entrance. -/
theorem measurableSet_markedSpinalEvent {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (n : ℕ) (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d : ℝ) :
    MeasurableSet[(isOptionalLine_normalEntranceLine
      (Root := Unit) (ofWeight (ι := ι) weight)).measurableSpace]
      (markedSpinalEvent (ι := ι) n window siblingCutoff d) := by
  classical
  simpa only [markedSpinalEvent] using
    (measurableSet_exists_spinalAncestralEvent
      (B := ofWeight (ι := ι) weight) () n (markedSpinalData (ι := ι) n window siblingCutoff d)
      (fun u => measurableSet_markedSpinalData n window hwindow siblingCutoff d u))

/-- The address weight along a realized spinal ray telescopes to the endpoint
exponential weight. -/
private theorem addressWeight_lineage_eq_exp {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (t : List ι → Option ℝ) (f : ℕ → ι) (y : ℕ → ℝ)
    (hroot : t [] = some 0) (hspinal : ∀ k, t (lineagePrefix f k) = some (y k)) (k : ℕ) :
    (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).addressWeight k
        (fun i : Fin k => f i) (State.treeHistory k t) =
      ENNReal.ofReal (Real.exp (-(y k))) := by
  induction k with
  | zero =>
    have hy0 : y 0 = 0 := by
      have h := hspinal 0
      rw [lineagePrefix_zero, hroot] at h
      exact (Option.some.inj h).symm
    rw [hy0]
    simp [BranchingProcess.Spine.LocalBias.addressWeight]
  | succ k ih =>
    have hsnoc : (fun i : Fin (k + 1) => f i) =
        Fin.snoc (fun i : Fin k => f i) (f k) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp
    rw [hsnoc, BranchingProcess.Spine.LocalBias.addressWeight_tree_snoc]
    have hparent : t (List.ofFn (fun i : Fin k => f i)) = some (y k) := by
      rw [← lineagePrefix_eq_ofFn]; exact hspinal k
    have hchild : t (List.ofFn (fun i : Fin k => f i) ++ [f k]) = some (y (k + 1)) := by
      rw [← lineagePrefix_eq_ofFn, ← lineagePrefix_succ]; exact hspinal (k + 1)
    have hmem : y k ∈ (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain :=
      ⟨weight_ne_zero (y k), weight_ne_top (y k)⟩
    have hstep : (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).stepWeight
        (t (List.ofFn (fun i : Fin k => f i)))
        (fun j => t (List.ofFn (fun i : Fin k => f i) ++ [j])) (f k) =
        ENNReal.ofReal (Real.exp (-(y (k + 1)))) /
          ENNReal.ofReal (Real.exp (-(y k))) := by
      rw [BranchingProcess.Spine.LocalBias.stepWeight]
      simp only [hparent, Option.elim_some]
      rw [ite_eq_left hmem]
      simp only [BranchingProcess.Spine.LocalBias.ofWeight, BranchingProcess.Spine.LocalBias.weighted,
        hparent, hchild, Option.elim_some, weight]
    rw [hstep, ih]
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos (-(y k))),
      ← ENNReal.ofReal_mul (Real.exp_pos (-(y k))).le]
    congr 1
    have hne : Real.exp (-(y k)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp

/-- The one-step address weight from a realized spinal prefix to an arbitrary
child is the child's exponential endpoint weight. -/
private theorem addressWeight_lineage_snoc_eq_weight {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (t : List ι → Option ℝ) (f : ℕ → ι) (y : ℕ → ℝ)
    (hroot : t [] = some 0) (hspinal : ∀ k, t (lineagePrefix f k) = some (y k))
    (k : ℕ) (i : ι) :
    (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).addressWeight (k + 1)
        (Fin.snoc (fun j : Fin k => f j) i) (State.treeHistory (k + 1) t) =
      (t (lineagePrefix f k ++ [i])).elim 0 weight := by
  rw [BranchingProcess.Spine.LocalBias.addressWeight_tree_snoc, lineagePrefix_eq_ofFn,
    addressWeight_lineage_eq_exp t f y hroot hspinal k]
  have hparent : t (lineagePrefix f k) = some (y k) := hspinal k
  have hparent' : t (List.ofFn (fun j : Fin k => f j)) = some (y k) := by
    rw [← lineagePrefix_eq_ofFn]; exact hparent
  have hmem : y k ∈ (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain :=
    ⟨weight_ne_zero (y k), weight_ne_top (y k)⟩
  rw [BranchingProcess.Spine.LocalBias.stepWeight]
  simp only [hparent', Option.elim_some]
  rw [ite_eq_left hmem]
  simp only [BranchingProcess.Spine.LocalBias.ofWeight, BranchingProcess.Spine.LocalBias.weighted,
    hparent', Option.elim_some, weight]
  -- goal: ofReal (exp (-y k)) * ((t (prefix ++ [i])).elim 0 (ofReal exp) / ofReal (exp (-y k)))
  --       = (t (prefix ++ [i])).elim 0 (ofReal exp)
  rw [← lineagePrefix_eq_ofFn]
  cases h : t (lineagePrefix f k ++ [i]) with
  | none =>
    rw [Option.elim_none]
    simp
  | some z =>
    rw [Option.elim_some]
    simp only [weight]
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos (-(y k))),
      ← ENNReal.ofReal_mul (Real.exp_pos (-(y k))).le]
    congr 1
    have hne : Real.exp (-(y k)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp

/-- The descendant payoff sum at any address is dominated by the endpoint
exponential weight of the address times the remaining generation mass. -/
theorem ae_markedStateTreePathPayoff_tsum_le_exp_mul_totalWeight
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d U : ℝ) (hU : ∀ z ∈ window n, z ≤ U) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      ∀ u : List ι, u.length ≤ n →
        (∑' v : List ι, markedStateTreePathPayoff (ι := ι) n window siblingCutoff d (u ++ v)
            (fun w => (t w).map (Sum.elim id Subtype.val)))
          ≤ ENNReal.ofReal (Real.exp U) *
              BranchingProcess.Spine.LocalBias.addressWeight B u.length u.get
                (State.treeHistory u.length (fun w => (t w).map (Sum.elim id Subtype.val))) *
              BranchingProcess.Spine.LocalBias.totalWeight B (n - u.length)
                (State.treeHistory (n - u.length)
                  (fun w => (fun w => (t w).map (Sum.elim id Subtype.val)) (u ++ w))) := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
  let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hboundary y)
  let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
  filter_upwards [ae_endpoint_density_budget_tilted φ μ hboundary n window hwindow
    siblingCutoff d U hU] with t hbudget u hu
  set t' : List ι → Option ℝ := fun w => (t w).map (Sum.elim id Subtype.val) with ht'
  have hg : ∀ v : List ι,
      markedStateTreePathPayoff (ι := ι) n window siblingCutoff d (u ++ v) t' ≤
        (ENNReal.ofReal (Real.exp U) *
            BranchingProcess.Spine.LocalBias.addressWeight B u.length u.get
              (State.treeHistory u.length t')) *
          (if v.length = n - u.length then
            BranchingProcess.Spine.LocalBias.addressWeight B v.length v.get
              (State.treeHistory v.length (fun w => t' (u ++ w)))
          else 0) := by
    intro v
    by_cases hv : v.length = n - u.length
    · by_cases hp : markedStateTreePathPayoff (ι := ι) n window siblingCutoff d (u ++ v) t' = 0
      · simp only [hp, ite_eq_left hv]
        exact zero_le
      · have hlen : (u ++ v).length = n := by
          simp only [List.length_append]
          omega
        have hb := hbudget (u ++ v) hp
        rw [BranchingProcess.Spine.LocalBias.addressWeight_tree_append] at hb
        rw [ite_eq_left hv]
        refine (markedStateTreePathPayoff_le_one n window siblingCutoff d (u ++ v) t').trans ?_
        simpa only [mul_assoc] using hb
    · have hlen : (u ++ v).length ≠ n := by
        simp only [List.length_append]
        omega
      rw [ite_eq_right hv, mul_zero]
      exact le_of_eq (markedStateTreePathPayoff_eq_zero_of_length_ne n window siblingCutoff d hlen t')
  simpa only [mul_assoc] using
    (BranchingProcess.Spine.LocalBias.StoppingLine.tsum_le_mul_totalWeight
      B (n - u.length) (fun w => t' (u ++ w))
      (fun v => markedStateTreePathPayoff (ι := ι) n window siblingCutoff d (u ++ v) t')
      (ENNReal.ofReal (Real.exp U) *
        BranchingProcess.Spine.LocalBias.addressWeight B u.length u.get
          (State.treeHistory u.length t')) hg)

/-- The one-sibling root-mean summand is the terminal exponential weight of the
sibling child. -/
private theorem rootMean_lineage_eq_exp_mul_addressWeight
    {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (t : List ι → Option (ℝ ⊕ (ofWeight (ι := ι) weight).domain))
    (t' : List ι → Option ℝ) (ht' : ∀ w, t' w = (t w).map (Sum.elim id Subtype.val))
    (f : ℕ → ι) (y : ℕ → ℝ) (U : ℝ) (n : ℕ)
    (hroot : t' [] = some 0) (hspinal : ∀ j, t' (lineagePrefix f j) = some (y j))
    (hray : distinguishedNodes t = Set.range (lineagePrefix f))
    (k : ℕ) (i : ι) (hi : i ≠ f k) (hkn : k < n) :
    (if (lineagePrefix f k ++ [i]).length ≤ n then
      ((t (lineagePrefix f k ++ [i])).bind (Sum.elim some (fun _ => none))).elim 0
        (fun z => ENNReal.ofReal (Real.exp (U - z)) * 1) else 0) =
      ENNReal.ofReal (Real.exp U) *
        (ofWeight (ι := ι) weight).addressWeight (k + 1)
          (Fin.snoc (fun j : Fin k => f j) i) (State.treeHistory (k + 1) t') := by
  have hlen : (lineagePrefix f k ++ [i]).length = k + 1 := by
    simp only [List.length_append, length_lineagePrefix, List.length_singleton]
  rw [if_pos (by omega)]
  have haw := addressWeight_lineage_snoc_eq_weight t' f y hroot hspinal k i
  rw [haw]
  cases he : t (lineagePrefix f k ++ [i]) with
  | none =>
    simp only [he, Option.bind_none, Option.elim_none, ht', Option.map_none, mul_zero]
  | some a =>
    cases a with
    | inr b =>
      exfalso
      have hm : lineagePrefix f k ++ [i] ∈ distinguishedNodes t := by
        simp only [distinguishedNodes, Set.mem_ofPred_eq, he]
        rfl
      rw [hray] at hm
      obtain ⟨m, hm⟩ := hm
      have hmlen : m = k + 1 := by
        have hl := congrArg List.length hm
        simp only [length_lineagePrefix, List.length_append, List.length_singleton] at hl
        omega
      rw [hmlen, lineagePrefix_succ] at hm
      exact hi (List.singleton_inj.mp (List.append_cancel_left hm)).symm
    | inl z =>
      have ht'u : t' (lineagePrefix f k ++ [i]) = some z := by
        rw [ht', he]; rfl
      rw [Option.bind_some, Sum.elim_inl, Option.elim_some, mul_one,
        ht'u, Option.elim_some, weight, ← ENNReal.ofReal_mul (Real.exp_pos U).le,
        ← Real.exp_add]
      simp only [sub_eq_add_neg]

/-- On the spinal event, the sibling exponential-weight sum of one split
generation is bounded by the sharp sibling cutoff and the lower corridor. -/
theorem ae_spineSibling_expWeight_sum_le
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (defaultChild : ι) (n : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (siblingCutoff d U : ℝ) (lower : ℕ → ℝ) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      (∀ k < n, relativeSpinalWeight realPotential
        ((fun i => (t (List.ofFn (spinePrefix defaultChild t k) ++ [i])).map
          (Sum.elim id Subtype.val)), spineRay defaultChild t k) ≤
          Real.log (1 + Real.exp siblingCutoff)) →
      (∀ k < n, lower (k + 1) ≤
        ((t (List.ofFn (spinePrefix defaultChild t (k + 1)))).map
          (Sum.elim id Subtype.val)).getD 0) →
      (∑ k ∈ Finset.range n, ∑' i : ι,
          if i ≠ spineRay defaultChild t k then
            ENNReal.ofReal (Real.exp U) *
              BranchingProcess.Spine.LocalBias.addressWeight B (k + 1)
                (Fin.snoc (spinePrefix defaultChild t k) i)
                (State.treeHistory (k + 1) (fun w => (t w).map (Sum.elim id Subtype.val)))
          else 0)
      ≤ ∑ k ∈ Finset.range n,
          ENNReal.ofReal (Real.exp (U - lower (k + 1) + siblingCutoff)) := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
  let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hboundary y)
  let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
  haveI : MeasurableSingletonClass (ℝ ⊕ B.domain) :=
    ⟨fun x => by
      cases x with
      | inl a =>
          have h : ({Sum.inl a} : Set (ℝ ⊕ B.domain)) = Sum.inl '' ({a} : Set ℝ) := by
            ext y; cases y <;> simp
          rw [h]
          exact MeasurableSet.inl_image (measurableSet_singleton a)
      | inr b =>
          have h : ({Sum.inr b} : Set (ℝ ⊕ B.domain)) = Sum.inr '' ({b} : Set B.domain) := by
            ext y; cases y <;> simp
          rw [h]
          exact MeasurableSet.inr_image (measurableSet_singleton b)⟩
  letI : IsMarkovKernel (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) :=
    BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
  filter_upwards [ae_normalRoot_expWeight_sum_le (defaultChild := defaultChild) (initial := 0)
      φ μ hboundary n U siblingCutoff lower (fun _ => 1),
    ae_treeKernel_spineRay Q B hB s defaultChild,
    ae_tiltedSurvive_prefix Q B hB s,
    State.ae_treeKernel_root (BranchingProcess.Spine.LocalBias.reproductionKernel Q B)
      (some (Sum.inr s))] with t hbase hray hsurv hroot hcut hlo
  let t' : List ι → Option ℝ := fun w => (t w).map (Sum.elim id Subtype.val)
  let f : ℕ → ι := spineRay defaultChild t
  have ht' : ∀ w, t' w = (t w).map (Sum.elim id Subtype.val) := fun w => rfl
  have hroot' : t' [] = some 0 := by
    have h : t [] = some (Sum.inr s) := hroot
    change (t []).map (Sum.elim id Subtype.val) = some 0
    rw [h]
    rfl
  have hspinal : ∀ j, ∃ z, t' (lineagePrefix f j) = some z := by
    intro j
    have hj : (t (lineagePrefix f j)).any Sum.isRight = true := hray.1 j
    obtain ⟨a, ha, hright⟩ := Option.any_eq_true Sum.isRight _ |>.mp hj
    cases a with
    | inl b => simp [Sum.isRight] at hright
    | inr b => exact ⟨b.1, by simp only [t', ha, Option.map_some, Sum.elim_inr]⟩
  choose y hy using hspinal
  have hsupp (u : List ι) (hu : (if u.length ≤ n then
      ((t u).bind (Sum.elim some (fun _ => none))).elim 0
        (fun z => ENNReal.ofReal (Real.exp (U - z)) * 1) else 0) ≠ 0) :
      u.length ≤ n ∧ survive t u := by
    by_cases hlen : u.length ≤ n
    · rw [if_pos hlen] at hu
      refine ⟨hlen, ?_⟩
      cases he : t u with
      | none => exact absurd (by simp [he]) hu
      | some a =>
        cases a with
        | inr b => exact absurd (by simp [he]) hu
        | inl z => exact ⟨Sum.inl z, he⟩
    · exact absurd (by simp [hlen]) hu
  have hsuppk (u : List ι) (hu : (if u.length ≤ n then
      ((t u).bind (Sum.elim some (fun _ => none))).elim 0
        (fun z => ENNReal.ofReal (Real.exp (U - z)) * 1) else 0) ≠ 0) (k : ℕ) :
      survive t (u.take k) := hsurv (u.take k) (u.drop k) (by
        simpa only [List.take_append_drop] using (hsupp u hu).2)
  have hreindex := tsum_normalEntrance_eq_spineSiblings t f hray.2 n
    (fun u => if u.length ≤ n then ((t u).bind (Sum.elim some (fun _ => none))).elim 0
      (fun z => ENNReal.ofReal (Real.exp (U - z)) * 1) else 0)
    hsuppk (fun u hu => (hsupp u hu).1)
  have hbound := hbase hcut hlo
  rw [hreindex] at hbound
  have hpre'_all (m : ℕ) : spinePrefix defaultChild t m = (fun j : Fin m => f j) := by
    rw [← List.ofFn_inj, spinePrefix_eq_of_isRay defaultChild t f hray.1 hray.2 m,
      lineagePrefix_eq_ofFn]
  have hgoal : (∑ k ∈ Finset.range n, ∑' i : ι,
        if i ≠ spineRay defaultChild t k then
          ENNReal.ofReal (Real.exp U) * B.addressWeight (k + 1)
            (Fin.snoc (spinePrefix defaultChild t k) i)
            (State.treeHistory (k + 1) t') else 0) =
      ∑ k ∈ Finset.range n, ∑' i : ι,
        if i ≠ f k then
          (if (lineagePrefix f k ++ [i]).length ≤ n then
            ((t (lineagePrefix f k ++ [i])).bind (Sum.elim some (fun _ => none))).elim 0
              (fun z => ENNReal.ofReal (Real.exp (U - z)) * 1) else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hrayk : spineRay defaultChild t k = f k := by
      change spinePrefix defaultChild t (k + 1) (Fin.last k) = f k
      rw [hpre'_all (k + 1)]
      simp only [Fin.val_last]
    have hpre' : spinePrefix defaultChild t k = (fun j : Fin k => f j) := hpre'_all k
    have hkn : k < n := Finset.mem_range.mp hk
    rw [hpre', hrayk]
    refine tsum_congr fun i => ?_
    by_cases hi : i = f k
    · simp only [hi, ne_eq, not_true_eq_false, ite_false]
    · simp only [hi, ne_eq, not_false_eq_true, ite_true]
      exact (rootMean_lineage_eq_exp_mul_addressWeight t t' ht' f y U n
        hroot' hy hray.2 k i hi hkn).symm
  rw [hgoal]
  simpa only [mul_one] using hbound

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias

/-- The normal-subtree continuation bound integrated against a stopped event. -/
theorem setLIntegral_immigrationAddressContinuation_le
    {Root S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Countable Root]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (r : Root) (n m : ℕ) (z : Fin n → α)
    (E : Set (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)))
    (hE : MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace] E) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x in E, {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator
        (fun x => B.addressWeight n z
            (fun k p => (x k.1 (r, p.2)).map (Sum.elim id Subtype.val)) *
          B.totalWeight m (State.treeHistory m (fun v =>
            (State.descendantTree (r, List.ofFn z) x v).map (Sum.elim id Subtype.val)))) x
      ∂State.generationPathLaw (reproductionKernel Q B) initial) ≤
      ∫⁻ x in E, {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator
        (fun x => B.addressWeight n z
          (fun k p => (x k.1 (r, p.2)).map (Sum.elim id Subtype.val))) x
      ∂State.generationPathLaw (reproductionKernel Q B) initial := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Root) B
  have hE' : MeasurableSet E := hL.measurableSpace_le E hE
  let f : S ⊕ B.domain → S := Sum.elim id Subtype.val
  have hf : Measurable f := measurable_id.sumElim measurable_subtype_coe
  let X : (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)) → ℝ≥0∞ :=
    fun x => if (r, List.ofFn z) ∈ normalEntranceLine B x then
      B.addressWeight n z (fun k p => (x k.1 (r, p.2)).map f) *
        B.totalWeight m (State.treeHistory m (fun v =>
          (State.descendantTree (r, List.ofFn z) x v).map f)) else 0
  let Y : (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)) → ℝ≥0∞ :=
    fun x => if (r, List.ofFn z) ∈ normalEntranceLine B x then
      B.addressWeight n z (fun k p => (x k.1 (r, p.2)).map f) else 0
  have hY : Measurable Y := by
    have hi := StoppingLine.measurable_boundaryWeight (B.comap f)
      (measurableSet_domain_comap B hf hB.measurableSet_domain)
      (measurable_density_comap B hf hB.measurable_density)
      hL r n z
    have hi' : Measurable (fun x : (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)) =>
        if (r, List.ofFn z) ∈ B.normalEntranceLine x then
          B.addressWeight n z (fun k p => (x k.1 (r, p.2)).map f) else 0) := by
      simpa only [addressWeight_comap] using (hi.mono hL.measurableSpace_le le_rfl)
    simpa only [Y] using hi'
  have h := condLExp_immigrationAddressContinuation_le Q B hB initial r n z
    (fun _ => m) measurable_const
  change (∫⁻ x in E, X x ∂State.generationPathLaw (reproductionKernel Q B) initial) ≤
    ∫⁻ x in E, Y x ∂State.generationPathLaw (reproductionKernel Q B) initial
  have hEq : (∫⁻ x in E, X x ∂State.generationPathLaw (reproductionKernel Q B) initial) =
      ∫⁻ x in E, (State.generationPathLaw (reproductionKernel Q B) initial)⁻[X | hL.measurableSpace] x
        ∂State.generationPathLaw (reproductionKernel Q B) initial := by
    rw [setLIntegral_condLExp (s := E) hL.measurableSpace_le
      (State.generationPathLaw (reproductionKernel Q B) initial) X hE]
  rw [hEq]
  exact le_trans (setLIntegral_mono_ae hY.aemeasurable.restrict (h.mono fun x hx _ => hx)) le_rfl

end ProbabilityTheory.BranchingProcess.Spine.LocalBias

end

end BranchProc
