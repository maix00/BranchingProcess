/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation
public import BranchProc.Probability.BranchingProcess.Spine.StateChain
public import BranchProc.Probability.Process.Markov.Trajectory
public import BranchProc.Probability.Kernel.IonescuTulcea.Map
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StateChain.PathLaw

namespace BranchProc

/-!
# The complete state-path law of the realized spine

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `ae_treeKernel_statePath`: almost surely, the existing unique distinguished
  ray `ξ` satisfies `t(ξₙ) = some(inr(statePath d t n))` at every depth.
* `treeKernel_statePath`: for any eligible initial state `s` and any
  eligible default `d`, the observed complete path has the canonical Doob
  Markov law `Law_h(s)`: `P_tree(s).map (statePath d) = Law_h(s)`.
* `statePath_isMarkovChain`: this observed path law is Markov under its
  coordinate filtration, with transitions `(Kʰ|E)^(n-m)`.

This proves Zhan Shi, *Branching Random Walks* (2015), Chapter 4, §4.4,
Theorem 4.4(ii), (4.10), DOI 10.1007/978-3-319-25372-5, for arbitrary
measurable states and countable child slots. `h` denotes the full mean-harmonic
reproductive weight. The proof specializes the general local-bias path-law theorem after identifying
its state projection with the existing Doob kernel. There is one production
one-generation/path-law proof, and the harmonic source route is preserved
independently under `LiteratureProofTest/Shi2015`.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- The observed states are exactly those on the actual unique realized ray. -/
theorem ae_treeKernel_statePath (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    ∀ᵐ t ∂treeKernel Q hh harmonic (some (Sum.inr s)),
      ∃! f, IsRay (distinguishedNodes t) f ∧
        distinguishedNodes t = Set.range (lineagePrefix f) ∧
        ∀ n, t (lineagePrefix f n) = some (Sum.inr (statePath d t n)) := by
  exact LocalBias.ae_treeKernel_statePath Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) d s

/-- Reading the realized spine gives the complete canonical Doob-chain path law. -/
theorem treeKernel_statePath (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    letI := eligibleStateKernel_isMarkovKernel Q hh harmonic
    (treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d) =
      Kernel.traj (X := fun _ => {s // h s ≠ 0 ∧ h s ≠ ∞})
        (Kernel.historyKernel (eligibleStateKernel Q hh)) 0 (fun _ => s) := by
  let := eligibleStateKernel_isMarkovKernel Q hh harmonic
  let hB := LocalBias.ofWeight_isAdmissible Q hh harmonic
  let := LocalBias.stateKernel_isMarkovKernel Q (LocalBias.ofWeight h) hB
  have hi := LocalBias.treeKernel_statePath Q (LocalBias.ofWeight h) hB d s
  change (treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d) =
    Kernel.traj (X := fun _ => {s // h s ≠ 0 ∧ h s ≠ ∞})
      (Kernel.historyKernel (LocalBias.stateKernel Q (LocalBias.ofWeight h)
        hB.measurableSet_domain)) 0 (fun _ => s) at hi
  have he := eligibleStateKernel_eq_stateKernel Q hh harmonic
  simp only [LocalBias.ofWeight, LocalBias.weighted] at he hi
  simpa only [← he] using hi

/-- The identified path law satisfies the generic Doob-chain Markov property. -/
theorem statePath_isMarkovChain (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    letI := eligibleStateKernel_isMarkovKernel Q hh harmonic
    IsMarkovChain (fun n (x : ℕ → {s // h s ≠ 0 ∧ h s ≠ ∞}) => x n)
      Filtration.piLE ((treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d))
      (eligibleStateKernel Q hh) := by
  let := eligibleStateKernel_isMarkovKernel Q hh harmonic
  let hB := LocalBias.ofWeight_isAdmissible Q hh harmonic
  let := LocalBias.stateKernel_isMarkovKernel Q (LocalBias.ofWeight h) hB
  have hi := LocalBias.statePath_isMarkovChain Q (LocalBias.ofWeight h) hB d s
  change IsMarkovChain (fun n (x : ℕ → {s // h s ≠ 0 ∧ h s ≠ ∞}) => x n)
    Filtration.piLE ((treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d))
    (LocalBias.stateKernel Q (LocalBias.ofWeight h) hB.measurableSet_domain) at hi
  have he := eligibleStateKernel_eq_stateKernel Q hh harmonic
  simp only [LocalBias.ofWeight, LocalBias.weighted] at he hi
  simpa only [← he] using hi

end ProbabilityTheory.BranchingProcess.Spine

end
