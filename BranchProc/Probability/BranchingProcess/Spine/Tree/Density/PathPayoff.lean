/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.AdaptedPayoff
import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Path
public import BranchProc.Probability.BranchingProcess.Spine.Tree.PathLaw
public import BranchProc.Probability.BranchingProcess.State.Observation.Ancestral

namespace BranchProc

/-!
# Ancestral-path many-to-one from adapted node compensation

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `lintegral_pathPayoff_eq` proves
  `E[∑_(|u|=n) W_u g(X_(u|0),…,X_u)] = E_spine[g(X_(ξ_0),…,X_(ξ_n))]`
  for every nonnegative measurable path payoff and the existing state-dependent
  offspring kernel. Missing states are read with an explicit eligible default;
  the spinal states are the actual unique realized ray.

This generalizes the path form in Zhan Shi, *Branching Random Walks* (2015),
Theorems 1.1 and 4.4(ii), DOI 10.1007/978-3-319-25372-5. The general local-bias path theorem follows from adapted-node compensation
and uniqueness of the realized spine; this module specializes its density
to `h(child)/h(parent)`. There is no second induction on reproduction.
State spaces are arbitrary measurable spaces and child slots are countable
with measurable singletons. Mean harmonicity is needed only where the weight
is positive and finite; no other moment or integrability hypothesis is used.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris
open scoped _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- The actual ancestral-path formula is a fixed-generation specialization
of the adapted-node compensation identity. -/
theorem lintegral_pathPayoff_eq {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ)
    {g : (Fin (n + 1) → S) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, ∑' u : List ι, if u.length = n then
      addressWeight h u.length u.get (State.treeHistory u.length t) *
        g (State.ancestralHistory d.1 n u t) else 0
      ∂State.treeKernel Q (some s.1)) =
    ∫⁻ t, g (fun k => (statePath d t k).1)
      ∂treeKernel Q hh harmonic (some (Sum.inr s)) := by
  exact LocalBias.lintegral_pathPayoff_eq Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) d s n hg

end ProbabilityTheory.BranchingProcess.Spine
