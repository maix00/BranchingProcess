/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Basic

namespace BranchProc

/-!
# Markov kernels

With `Ω` the state space, the unit row-mass condition for a kernel and its
iterates is:

\[
K(x,\Omega)=1\quad\Longrightarrow\quad (K^n)(x,\Omega)=1
\qquad(x\in X,\ n\in\mathbb N).
\]

## Public declarations

- `IsMarkovKernel.pow`: if `K` is a Markov transition kernel on a measurable
  state space, every iterate `K ^ n` is Markov.

Small closure results for mathlib's `Kernel` API.
-/

public section

open _root_.MeasureTheory

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {State : Type*} [MeasurableSpace State]

/-- Every iterate of a Markov transition kernel remains Markov. -/
instance IsMarkovKernel.pow (K : Kernel State State) [IsMarkovKernel K]
    (n : ℕ) : IsMarkovKernel (K ^ n) := by
  induction n with
  | zero =>
      simp only [pow_zero]
      refine ⟨fun a ↦ ?_⟩
      change IsProbabilityMeasure (Kernel.id a)
      rw [Kernel.id_apply]
      infer_instance
  | succ n ih =>
      rw [pow_succ]
      change IsMarkovKernel ((K ^ n) ∘ₖ K)
      infer_instance

end ProbabilityTheory

end
