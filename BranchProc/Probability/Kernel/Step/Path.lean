/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.MeasurableSpace.Option
public import BranchProc.Probability.Sequence.Block

namespace BranchProc

/-!
# Paths of partial random steps

## Public declarations

- `runPartialSteps` consumes a finite noise history and returns `none` at
  the first killed step or `some` of the terminal state.
- `Survives` and `EndsIn` define the finite-history survival and target
  events; `SurvivesPrefix` and `EndsInPrefix` are their first-$n$-coordinate
  versions on an infinite noise sequence.
- `survives_zero` and `survivesPrefix_succ_iff` give the zero-time and
  head-tail identities.
- `runPartialSteps_measurable`, `measurableSet_survives`,
  `measurableSet_endsIn`, `measurableSet_survivesPrefix`, and
  `measurableSet_endsInPrefix` establish measurability under a measurable
  step function.

These definitions are independent of finiteness, countability, and any
particular noise law.  They record how an option-valued step consumes a finite
noise history and whether that history survives.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Set

namespace ProbabilityTheory.Kernel

variable {α ξ : Type*}

/-- Endpoint obtained by consuming a finite noise history, or `none` when one
of its partial steps is killed. -/
def runPartialSteps (step : α → ξ → Option α) :
    (n : ℕ) → α → (Fin n → ξ) → Option α
  | 0, a, _ => some a
  | n + 1, a, history =>
      (step a (history 0)).bind fun b =>
        runPartialSteps step n b (Fin.tail history)

/-- A finite noise history survives every partial step. -/
def Survives (step : α → ξ → Option α) (n : ℕ)
    (a : α) (history : Fin n → ξ) : Prop :=
  (runPartialSteps step n a history).isSome

/-- A finite partial-step history survives and ends in `target`. -/
def EndsIn (step : α → ξ → Option α) (target : Set α) (n : ℕ)
    (a : α) (history : Fin n → ξ) : Prop :=
  runPartialSteps step n a history ∈ Option.some '' target

@[simp] theorem survives_zero (step : α → ξ → Option α) (a : α)
    (history : Fin 0 → ξ) : Survives step 0 a history := by
  simp [Survives, runPartialSteps]

/-- An infinite noise sequence survives its first `n` partial steps. -/
def SurvivesPrefix (step : α → ξ → Option α) (n : ℕ)
    (a : α) (sequence : ℕ → ξ) : Prop :=
  Survives step n a (Combinatorics.Sequence.blockCoordinates 0 n sequence)

/-- The first `n` partial steps of an infinite noise sequence survive and end
in `target`. -/
def EndsInPrefix (step : α → ξ → Option α) (target : Set α) (n : ℕ)
    (a : α) (sequence : ℕ → ξ) : Prop :=
  EndsIn step target n a (Combinatorics.Sequence.blockCoordinates 0 n sequence)

/-- Prefix survival decomposes into the first partial step and survival of
the shifted noise sequence. -/
theorem survivesPrefix_succ_iff
    (step : α → ξ → Option α) (n : ℕ) (a : α) (sequence : ℕ → ξ) :
    SurvivesPrefix step (n + 1) a sequence ↔
      (step a (sequence 0)).elim False fun b =>
        SurvivesPrefix step n b (fun k => sequence (k + 1)) := by
  have htail : Fin.tail (Combinatorics.Sequence.blockCoordinates 0 (n + 1) sequence) =
      Combinatorics.Sequence.blockCoordinates 0 n (fun k => sequence (k + 1)) := by
    funext k
    rfl
  simp only [SurvivesPrefix, Survives, runPartialSteps,
    Combinatorics.Sequence.blockCoordinates,
    htail]
  cases h : step a (sequence 0) <;> simp [h]

/-- Executing a finite partial-step history is jointly measurable in the
initial state and the history. -/
theorem runPartialSteps_measurable [MeasurableSpace α] [MeasurableSpace ξ]
    [Nonempty α] (step : α → ξ → Option α)
    (hstep : Measurable (Function.uncurry step)) (n : ℕ) :
    Measurable (fun p : α × (Fin n → ξ) =>
      runPartialSteps step n p.1 p.2) := by
  induction n with
  | zero =>
      change Measurable (some ∘ (Prod.fst : α × (Fin 0 → ξ) → α))
      exact measurable_option_some.comp measurable_fst
  | succ n ih =>
      let default : α := Classical.choice ‹Nonempty α›
      have hfirst : Measurable
          (fun p : α × (Fin (n + 1) → ξ) => step p.1 (p.2 0)) :=
        hstep.comp (measurable_fst.prodMk
          ((measurable_pi_apply (0 : Fin (n + 1))).comp measurable_snd))
      have htail : Measurable
          (fun history : Fin (n + 1) → ξ => Fin.tail history) := by
        rw [measurable_pi_iff]
        exact fun k => measurable_pi_apply k.succ
      have hrest : Measurable
          (fun p : α × (Fin (n + 1) → ξ) =>
            runPartialSteps step n
              ((step p.1 (p.2 0)).getD default) (Fin.tail p.2)) :=
        ih.comp (((measurable_optionGetD default).comp hfirst).prodMk
          (htail.comp measurable_snd))
      rw [show (fun p : α × (Fin (n + 1) → ξ) =>
          runPartialSteps step (n + 1) p.1 p.2) =
          fun p => if (step p.1 (p.2 0)).isSome then
            runPartialSteps step n
              ((step p.1 (p.2 0)).getD default) (Fin.tail p.2)
          else none by
        funext p
        simp only [runPartialSteps]
        cases step p.1 (p.2 0) <;> simp]
      exact hrest.ite
        (measurableSet_option_isSome.preimage hfirst) measurable_const

/-- Survival of a fixed initial state is a measurable finite-history event. -/
theorem measurableSet_survives [MeasurableSpace α] [MeasurableSpace ξ]
    (step : α → ξ → Option α)
    (hstep : Measurable (Function.uncurry step)) (n : ℕ) (a : α) :
    MeasurableSet {history : Fin n → ξ | Survives step n a history} := by
  let _ : Nonempty α := ⟨a⟩
  exact measurableSet_option_isSome.preimage
    ((runPartialSteps_measurable step hstep n).comp
      (measurable_const.prodMk measurable_id))

/-- Ending in a measurable target is a measurable finite-history event. -/
theorem measurableSet_endsIn [MeasurableSpace α] [MeasurableSpace ξ]
    (step : α → ξ → Option α)
    (hstep : Measurable (Function.uncurry step))
    {target : Set α} (htarget : MeasurableSet target) (n : ℕ) (a : α) :
    MeasurableSet {history : Fin n → ξ |
      EndsIn step target n a history} := by
  let _ : Nonempty α := ⟨a⟩
  exact (measurableSet_option_some_image htarget).preimage
    ((runPartialSteps_measurable step hstep n).comp
      (measurable_const.prodMk measurable_id))

/-- Prefix survival is measurable on the canonical infinite noise space. -/
theorem measurableSet_survivesPrefix
    [MeasurableSpace α] [MeasurableSpace ξ]
    (step : α → ξ → Option α)
    (hstep : Measurable (Function.uncurry step)) (n : ℕ) (a : α) :
    MeasurableSet {sequence : ℕ → ξ | SurvivesPrefix step n a sequence} :=
  (measurableSet_survives step hstep n a).preimage
    (measurable_blockCoordinates 0 n)

/-- Ending in a measurable target is measurable on the canonical infinite
noise space. -/
theorem measurableSet_endsInPrefix
    [MeasurableSpace α] [MeasurableSpace ξ]
    (step : α → ξ → Option α)
    (hstep : Measurable (Function.uncurry step))
    {target : Set α} (htarget : MeasurableSet target) (n : ℕ) (a : α) :
    MeasurableSet {sequence : ℕ → ξ |
      EndsInPrefix step target n a sequence} :=
  (measurableSet_endsIn step hstep htarget n a).preimage
    (measurable_blockCoordinates 0 n)

end ProbabilityTheory.Kernel

end
