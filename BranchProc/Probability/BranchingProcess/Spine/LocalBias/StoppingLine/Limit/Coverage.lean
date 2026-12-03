/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Optional
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Limit
public import BranchProc.Combinatorics.UlamHarris.Line.Coverage

namespace BranchProc

/-!
# Mean preservation at ray-covering optional lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `lintegral_mass_eq_one_of_uniformIntegrable_of_meetsEveryRay`: if the ordinary
  density martingale is UI and an optional line meets every realized infinite
  ray almost surely under the original law, its expected mass is one.

This supplies the mean-preservation step in A. E. Kyprianou, *Martingale
convergence and the stopped branching random walk* (2000), Theorem 9, p. 414,
DOI 10.1007/s004409900036. Ray coverage is weaker than eventual coverage of
all realized generation nodes. No finite offspring, generation observability,
homogeneity or logarithmic moment is needed here. The existing RN criterion
transfers original-law coverage to the biased marginal, and the existing unique
spine and optional-line entrance formula complete the proof. Ordinary coverage
alone, without UI or another absolute-continuity argument, is insufficient.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter
open scoped _root_.ENNReal
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
set_option backward.isDefEq.respectTransparency false

/-- Under ordinary density UI, original-law ray coverage ensures expected
mass one at an arbitrary optional line. This does not assume weighted dissection. -/
theorem lintegral_mass_eq_one_of_uniformIntegrable_of_meetsEveryRay
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance))
      (fun x => L (fun u => State.stateAt ((), u) x)))
    (hui : UniformIntegrable (fun n t => (totalWeight B n
      (State.treeHistory n t)).toReal) 1 (State.treeKernel Q (some s.1)))
    (hcover : ∀ᵐ t ∂State.treeKernel Q (some s.1),
      MeetsEveryRay {u | t u ≠ none} {u | ((), u) ∈ L t}) :
    (∫⁻ t, mass B L t ∂State.treeKernel Q (some s.1)) = 1 := by
  let erase : (List α → Option (S ⊕ B.domain)) → List α → Option S :=
    fun t u => (t u).map (Sum.elim id Subtype.val)
  have he : Measurable erase :=
    Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hac := (uniformIntegrable_totalWeight_iff Q B hB s).mp hui
  have hc := ae_of_ae_map he.aemeasurable (hac.ae_le hcover)
  have hh : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), t ∈ spineHit L := by
    filter_upwards [hc, ae_treeKernel_unique_spine Q B hB s] with t ht hf
    obtain ⟨f, hfr, _⟩ := hf
    have hr : IsRay {u | erase t u ≠ none} f := by
      intro n
      have hn := hfr.1 n
      change (t (lineagePrefix f n)).any Sum.isRight = true at hn
      cases ho : t (lineagePrefix f n) with
      | none => simp [ho] at hn
      | some a => simp [erase, ho]
    obtain ⟨n, hn⟩ := ht f hr
    exact ⟨lineagePrefix f n, hn, hfr.1 n⟩
  rw [lintegral_optionalMass_eq Q B hB s hL]
  have heq : spineHit L =ᵐ[treeKernel Q B hB (some (Sum.inr s))] Set.univ :=
    hh.mono fun _ ht => by simp [ht]
  rw [measure_congr heq, measure_univ]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
