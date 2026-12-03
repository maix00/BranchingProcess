/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Martingale.Basic
public import BranchProc.Probability.Kernel.Markov

namespace BranchProc

/-!
# Markov processes

This file states the Markov property for a process in the standard
`Time → Ω → State` order.  The transition law is expressed through mathlib's
`Kernel`; conditional probabilities are expressed through conditional
expectations of indicators.  This avoids introducing a second notion of
transition kernel.

## Public declarations

- `BranchProc.ProbabilityTheory.IsTransitionFunction`: $K_{s,s}=\mathrm{id}$ and
  $K_{s,u}=K_{t,u}\circ K_{s,t}$ whenever $s\le t\le u$.
- `BranchProc.ProbabilityTheory.IsTransitionFunction.refl` and
  `BranchProc.ProbabilityTheory.IsTransitionFunction.comp`: the two transition-family
  identities.
- `BranchProc.ProbabilityTheory.IsMarkovProcess`: $X$ is adapted and, for measurable
  $A$ under the probability measure $P$ and $s\le t$,
  $\mathbb E_P[\mathbf 1_{\{X_t\in A\}}\mid\mathcal F_s]
  =K_{s,t}(X_s,A)$ almost surely.
- `BranchProc.ProbabilityTheory.IsMarkovProcess.adapted` and
  `BranchProc.ProbabilityTheory.IsMarkovProcess.condExp_preimage_ae_eq`: projections of
  adaptedness and the conditional-expectation identity.
- `BranchProc.ProbabilityTheory.IsMarkovChain`: the discrete-time specialization with
  transition kernel $K^{n-m}$ from time $m$ to time $n$.
- `BranchProc.ProbabilityTheory.isTransitionFunction_pow`: these kernel powers form a
  transition function.
- `BranchProc.ProbabilityTheory.IsMarkovChain.isMarkovProcess`,
  `BranchProc.ProbabilityTheory.IsMarkovChain.adapted`, and
  `BranchProc.ProbabilityTheory.IsMarkovChain.condExp_preimage_ae_eq`: the transition,
  adaptedness, and conditional-expectation interfaces for a Markov chain.
-/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.ENNReal _root_.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {Time Omega State : Type*} [Preorder Time]
  [MeasurableSpace Omega] [MeasurableSpace State]

/-- A family of Markov kernels is a transition function when the transition
over a zero time interval is the identity and transitions compose through
every intermediate time.  This is the kernel form of the
Chapman--Kolmogorov equations; it does not impose countability on the state
space. -/
def IsTransitionFunction (transition : Time → Time → Kernel State State) : Prop :=
  (∀ t, transition t t = Kernel.id) ∧
    ∀ s t u, s ≤ t → t ≤ u →
      transition s u = transition t u ∘ₖ transition s t

namespace IsTransitionFunction
open _root_.ProbabilityTheory

variable {transition : Time → Time → Kernel State State}

theorem refl (h : IsTransitionFunction transition) (t : Time) :
    transition t t = Kernel.id :=
  h.1 t

theorem comp (h : IsTransitionFunction transition)
    {s t u : Time} (hst : s ≤ t) (htu : t ≤ u) :
    transition s u = transition t u ∘ₖ transition s t :=
  h.2 s t u hst htu

end IsTransitionFunction

/-- A process is Markov with transition kernels `transition s t` under a
probability measure `P` when it is adapted and, conditionally on the
information at time `s`, the law at every later time `t` is `transition s t`
started from the current state.

The definition is meaningful for discrete and continuous time.  Compatibility
of the supplied two-time kernels, such as Chapman--Kolmogorov, is kept as a
separate property of the transition family. -/
def IsMarkovProcess (X : Time → Omega → State)
    (F : Filtration Time (inferInstance : MeasurableSpace Omega))
    (P : Measure Omega) [IsProbabilityMeasure P]
    (transition : Time → Time → Kernel State State)
    [∀ s t, IsMarkovKernel (transition s t)] : Prop :=
  Adapted F X ∧
    (∀ s t, s ≤ t → ∀ A, MeasurableSet A →
      condExp (F s) P (Set.indicator (X t ⁻¹' A) fun _ ↦ (1 : ℝ)) =ᵐ[P]
        fun omega ↦ (transition s t (X s omega) A).toReal)

namespace IsMarkovProcess
open _root_.ProbabilityTheory

variable {X : Time → Omega → State}
  {F : Filtration Time (inferInstance : MeasurableSpace Omega)}
  {P : Measure Omega} [IsProbabilityMeasure P]
  {transition : Time → Time → Kernel State State}
  [∀ s t, IsMarkovKernel (transition s t)]

theorem adapted (h : IsMarkovProcess X F P transition) : Adapted F X :=
  h.1

theorem condExp_preimage_ae_eq (h : IsMarkovProcess X F P transition)
    {s t : Time} (hst : s ≤ t) {A : Set State} (hA : MeasurableSet A) :
    condExp (F s) P (Set.indicator (X t ⁻¹' A) fun _ ↦ (1 : ℝ)) =ᵐ[P]
      fun omega ↦ (transition s t (X s omega) A).toReal :=
  h.2 s t hst A hA

end IsMarkovProcess

/-- A time-homogeneous discrete-time Markov process.  Its transition from
time `m` to time `n` is the `(n - m)`-th power of one kernel. -/
def IsMarkovChain (X : ℕ → Omega → State)
    (F : Filtration ℕ (inferInstance : MeasurableSpace Omega))
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Kernel State State) [IsMarkovKernel K] : Prop :=
  IsMarkovProcess X F P (fun m n ↦ K ^ (n - m))

/-- The powers of one kernel form a time-homogeneous transition function. -/
theorem isTransitionFunction_pow (K : Kernel State State) :
    IsTransitionFunction (fun m n : ℕ ↦ K ^ (n - m)) := by
  constructor
  · intro n
    change K ^ (n - n) = Kernel.id
    rw [Nat.sub_self, pow_zero]
    rfl
  · intro l m n hlm hmn
    have hsub : n - l = (n - m) + (m - l) := by omega
    change K ^ (n - l) = (K ^ (n - m)) ∘ₖ (K ^ (m - l))
    rw [hsub, Kernel.pow_add]

namespace IsMarkovChain
open _root_.ProbabilityTheory

variable {X : ℕ → Omega → State}
  {F : Filtration ℕ (inferInstance : MeasurableSpace Omega)}
  {P : Measure Omega} [IsProbabilityMeasure P]
  {K : Kernel State State} [IsMarkovKernel K]

theorem isMarkovProcess (h : IsMarkovChain X F P K) :
    IsMarkovProcess X F P (fun m n ↦ K ^ (n - m)) :=
  h

theorem adapted (h : IsMarkovChain X F P K) : Adapted F X :=
  h.1

theorem condExp_preimage_ae_eq (h : IsMarkovChain X F P K)
    {m n : ℕ} (hmn : m ≤ n) {A : Set State} (hA : MeasurableSet A) :
    condExp (F m) P (Set.indicator (X n ⁻¹' A) fun _ ↦ (1 : ℝ)) =ᵐ[P]
      fun omega ↦ ((K ^ (n - m)) (X m omega) A).toReal :=
  h.2 m n hmn A hA

end IsMarkovChain

end ProbabilityTheory
