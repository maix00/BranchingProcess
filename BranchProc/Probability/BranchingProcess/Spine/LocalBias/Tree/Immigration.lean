/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Normal
public import BranchProc.Probability.BranchingProcess.State.StrongBranching
public import BranchProc.Probability.BranchingProcess.State.Observation.FirstEntrance
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Conditional
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Comap

namespace BranchProc

/-!
# Conditional laws of normal immigration subtrees

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `normalEntranceLine B` is first entrance into a present normal state in the
  existing role-valued generation process.
* `isOptionalLine_normalEntranceLine` proves its optionality, without coverage.
* `condLExp_normalSubtree` gives the original complete-tree conditional law
  at any normal boundary node of an arbitrary optional line:
  `E_hat[1_(u∈L) g(ω,erase(T_u)) | F_L] =
   1_(u∈L) ∫ g(ω,t) P^Q_(state(u))(dt)`.
* `condLExp_immigrationSubtree` specializes this identity to the actual first
  normal entrance line, without assuming normality separately.
* `condLExp_immigrationContinuation_le` bounds each coefficient-weighted
  original-density continuation by its stopped-observable coefficient.
* `condLExp_immigrationAddressContinuation_le` derives that bound for the
  actual ancestral density after erasing roles; no support or coefficient
  measurability assumption is added.

The conditioning is the full stopped information of the role-valued tree,
not just the erased generation history. Offspring of normal nodes are not
observed there; the spine and its offspring families remain outside their
strict descendant subtrees. No moment, harmonicity, uniform integrability,
finite family or generation-observability hypothesis is imposed. The payoff
may depend measurably on all stopped information and need not be bounded.

This is the conditional normal-subtree step in Russell Lyons, *A Simple Path
to Biggins' Martingale Convergence for Branching Random Walk* (1997), proof of
(iv) ⇒ (iii), p. 5 of the corrected author version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. It derives the conditional law
from the existing state strong branching theorem and `treeKernel_normal_map`;
it does not assert the remaining density-series convergence criterion.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal

variable {Root S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]

local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Root) (α := α)) inferInstance
local notation "reproductionInformation" => fun u : RootIndexed.TreeNode Root α =>
  MeasurableSpace.comap (State.offspringStates u) inferInstance

/-- First birth of a normal particle on each path, in the existing state process. -/
def normalEntranceLine (B : LocalBias S α) :=
  State.firstEntranceLine (Root := Root) (α := α)
    (Set.range (Sum.inl : S → S ⊕ B.domain))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Normal immigration is a birth-state optional line. In particular the
spinal infinite path need not intersect this line. -/
theorem isOptionalLine_normalEntranceLine [Countable Root] (B : LocalBias S α) :
    Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (normalEntranceLine (Root := Root) B) := by
  apply State.isOptionalLine_firstEntranceLine
  exact measurableSet_range_inl

set_option backward.isDefEq.respectTransparency false

/-- The original normal subtree law remains valid after conditioning on all
information outside the strict descendants of an arbitrary optional line. -/
theorem condLExp_normalSubtree
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    {L : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) →
      Set (RootIndexed.TreeNode Root α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation) L)
    (u : RootIndexed.TreeNode Root α)
    (hnormal : ∀ x, u ∈ L x → ∃ s, State.stateAt u x = some (Sum.inl s))
    (g : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) ×
      (List α → Option S) → ℝ≥0∞)
    (hg : Measurable[hL.measurableSpace.prod inferInstance] g) :
    let := reproductionKernel_isMarkovKernel Q B hB
    (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
      {x | u ∈ L x}.indicator (fun x => g (x, fun v =>
        (State.descendantTree u x v).map (Sum.elim id Subtype.val))) | hL.measurableSpace]
      =ᵐ[State.generationPathLaw (reproductionKernel Q B) initial]
      {x | u ∈ L x}.indicator (fun x => ∫⁻ t, g (x,t) ∂State.treeKernel Q
        ((State.stateAt u x).bind (Sum.elim some (fun _ => none)))) := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have hm : Measurable (fun t : List α → Option (S ⊕ B.domain) =>
      fun v => (t v).map (Sum.elim id Subtype.val)) :=
    Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hi := State.condLExp_on_optionalLine (reproductionKernel Q B) initial hL u
    (fun p => g (p.1, fun v => (p.2 v).map (Sum.elim id Subtype.val)))
    (hg.comp (measurable_fst.prodMk (hm.comp measurable_snd)))
  refine hi.trans (Filter.Eventually.of_forall fun x => ?_)
  by_cases hu : u ∈ L x
  · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ L x} from hu)]
    obtain ⟨s, hs⟩ := hnormal x hu
    rw [hs]
    change (∫⁻ t, g (x, fun v => (t v).map (Sum.elim id Subtype.val))
      ∂treeKernel Q B hB ((some s).map Sum.inl)) =
      ∫⁻ t, g (x,t) ∂State.treeKernel Q (some s)
    rw [← treeKernel_normal_map Q B hB (some s)]
    exact (lintegral_map (hg.comp (measurable_const.prodMk measurable_id)) hm).symm
  · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ L x} from hu)]

/-- Actual first-normal immigration roots require no separate support premise. -/
theorem condLExp_immigrationSubtree [Countable Root]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Root α)
    (g : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) ×
      (List α → Option S) → ℝ≥0∞)
    (hg : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace.prod
      inferInstance] g) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    let := reproductionKernel_isMarkovKernel Q B hB
    (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
      {x | u ∈ normalEntranceLine B x}.indicator (fun x => g (x, fun v =>
        (State.descendantTree u x v).map (Sum.elim id Subtype.val))) | hL.measurableSpace]
      =ᵐ[State.generationPathLaw (reproductionKernel Q B) initial]
      {x | u ∈ normalEntranceLine B x}.indicator (fun x => ∫⁻ t, g (x,t) ∂State.treeKernel Q
        ((State.stateAt u x).bind (Sum.elim some (fun _ => none)))) := by
  apply condLExp_normalSubtree Q B hB initial (isOptionalLine_normalEntranceLine B) u ?_ g hg
  intro x hu
  obtain ⟨s, ⟨a, rfl⟩, hs⟩ := State.mem_firstEntranceLine_state hu
  exact ⟨a, hs⟩


/-- A stopped-observable weight keeps the *exact* original descendant law, so an
`ξ`-free uniform bound on the descendant continuation passes through unchanged.

The coefficient is any `hL.measurableSpace`-measurable functional, hence it may
be the full spinal corridor indicator that
`measurableSet_spinalAncestralEvent` observes at the first normal entrance. The
whole spine event therefore survives with its own weight instead of being
replaced by a first-window probability. The continuation bound is the descendant
estimate of the many-to-one and `ChildContinuation` modules; it is stated on the
original tree law and so carries no spine factor.

This is the conditional-subtree step of B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.4, pp. 10–11, with the
conditioning σ-algebra generated by the entire spine and the sibling birth
information. -/
theorem lintegral_immigrationSubtree_weight_mul_le [Countable Root]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Root α)
    (coefficient : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) → ℝ≥0∞)
    (hc : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      coefficient)
    (continuation : (List α → Option S) → ℝ≥0∞) (hcont : Measurable continuation)
    (bound : ℝ≥0∞)
    (hbound : ∀ o : Option S, ∫⁻ t, continuation t ∂State.treeKernel Q o ≤ bound) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
      ∂State.generationPathLaw (reproductionKernel Q B) initial) ≤
      ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator
        (fun x => coefficient x * bound) x
        ∂State.generationPathLaw (reproductionKernel Q B) initial := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Root) B
  have hg : Measurable[hL.measurableSpace.prod inferInstance]
      (fun p : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) ×
        (List α → Option S) => coefficient p.1 * continuation p.2) :=
    (hc.comp measurable_fst).mul (hcont.comp measurable_snd)
  have hi := condLExp_immigrationSubtree Q B hB initial u
    (fun p => coefficient p.1 * continuation p.2) hg
  have hstep : (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
      {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) | hL.measurableSpace]
      ≤ᵐ[State.generationPathLaw (reproductionKernel Q B) initial]
      {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x * bound) := by
    filter_upwards [hi] with x hx
    rw [hx]
    by_cases hu : u ∈ normalEntranceLine B x
    · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hu)]
      rw [lintegral_const_mul _ hcont]
      exact mul_le_mul_right (hbound _) (coefficient x)
    · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ normalEntranceLine B x} from hu),
        le_refl]
  calc (∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
        ∂State.generationPathLaw (reproductionKernel Q B) initial)
      = ∫⁻ x, (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
          {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
            continuation (fun v =>
              (State.descendantTree u x v).map (Sum.elim id Subtype.val))) |
          hL.measurableSpace] x
          ∂State.generationPathLaw (reproductionKernel Q B) initial :=
        (lintegral_condLExp hL.measurableSpace_le _ _).symm
    _ ≤ ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator
          (fun x => coefficient x * bound) x
          ∂State.generationPathLaw (reproductionKernel Q B) initial := lintegral_mono_ae hstep

/-- Event form of `lintegral_immigrationSubtree_weight_mul_le`: a
stopped-observable set keeps its own mass against the `ξ`-free descendant bound.

`E` is any set observable at the first normal entrance — in particular the whole
spinal corridor event that `measurableSet_spinalAncestralEvent` provides. The
conclusion is `∫ 1_{u∈L} 1_E · continuation(T_u) ≤ ∫ 1_{u∈L} 1_E · bound`, so
the event's exact mass is retained and no first-window probability replaces it. -/
theorem lintegral_immigrationSubtree_event_le [Countable Root]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Root α)
    (E : Set (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)))
    (hE : MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace] E)
    (continuation : (List α → Option S) → ℝ≥0∞) (hcont : Measurable continuation)
    (bound : ℝ≥0∞)
    (hbound : ∀ o : Option S, ∫⁻ t, continuation t ∂State.treeKernel Q o ≤ bound) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, ({x | u ∈ normalEntranceLine B x} ∩ E).indicator (fun x =>
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
      ∂State.generationPathLaw (reproductionKernel Q B) initial) ≤
      ∫⁻ x, ({x | u ∈ normalEntranceLine B x} ∩ E).indicator
        (fun _ => bound) x
        ∂State.generationPathLaw (reproductionKernel Q B) initial := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Root) B
  let coefficient : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) → ℝ≥0∞ :=
    E.indicator (fun _ => 1)
  have hc : Measurable[hL.measurableSpace] coefficient :=
    Measurable.indicator measurable_const hE
  have hmain := lintegral_immigrationSubtree_weight_mul_le (Root := Root) Q B hB initial u
    coefficient hc continuation hcont bound hbound
  have hstep1 : ∀ x, ({x | u ∈ normalEntranceLine B x} ∩ E).indicator (fun x =>
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x =
      {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x := by
    intro x
    by_cases h1 : x ∈ {x | u ∈ normalEntranceLine B x}
    · by_cases h2 : x ∈ E
      · have hx : x ∈ {x | u ∈ normalEntranceLine B x} ∩ E := ⟨h1, h2⟩
        simp only [Set.indicator_of_mem hx, coefficient, Set.indicator_of_mem h2,
          Set.indicator_of_mem h1, one_mul]
      · have hx : x ∉ {x | u ∈ normalEntranceLine B x} ∩ E := fun h => h2 h.2
        simp only [Set.indicator_of_notMem hx, coefficient, Set.indicator_of_notMem h2,
          Set.indicator_of_mem h1, zero_mul]
    · have hx : x ∉ {x | u ∈ normalEntranceLine B x} ∩ E := fun h => h1 h.1
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem h1]
  have hstep2 : ∀ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
        coefficient x * bound) x =
      ({x | u ∈ normalEntranceLine B x} ∩ E).indicator (fun _ => bound) x := by
    intro x
    by_cases h1 : x ∈ {x | u ∈ normalEntranceLine B x}
    · by_cases h2 : x ∈ E
      · have hx : x ∈ {x | u ∈ normalEntranceLine B x} ∩ E := ⟨h1, h2⟩
        simp only [Set.indicator_of_mem hx, coefficient, Set.indicator_of_mem h2,
          Set.indicator_of_mem h1, one_mul]
      · have hx : x ∉ {x | u ∈ normalEntranceLine B x} ∩ E := fun h => h2 h.2
        simp only [Set.indicator_of_notMem hx, coefficient, Set.indicator_of_notMem h2,
          Set.indicator_of_mem h1, zero_mul]
    · have hx : x ∉ {x | u ∈ normalEntranceLine B x} ∩ E := fun h => h1 h.1
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem h1]
  calc (∫⁻ x, ({x | u ∈ normalEntranceLine B x} ∩ E).indicator (fun x =>
        continuation (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
        ∂State.generationPathLaw (reproductionKernel Q B) initial)
      = ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
          continuation (fun v =>
            (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
          ∂State.generationPathLaw (reproductionKernel Q B) initial :=
        lintegral_congr hstep1
    _ ≤ ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator
          (fun x => coefficient x * bound) x
          ∂State.generationPathLaw (reproductionKernel Q B) initial := hmain
    _ = ∫⁻ x, ({x | u ∈ normalEntranceLine B x} ∩ E).indicator (fun _ => bound) x
          ∂State.generationPathLaw (reproductionKernel Q B) initial :=
        lintegral_congr hstep2

/-- Every original-weight continuation from a normal immigration root has
conditional mean at most its stopped-observable coefficient. The root need
not be eligible: outside the domain its positive-generation weight is zero. -/
theorem condLExp_immigrationContinuation_le [Countable Root]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Root α)
    (coefficient : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) → ℝ≥0∞)
    (hc : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      coefficient)
    (depth : (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) → ℕ)
    (hd : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      depth) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    letI := reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ x ∂State.generationPathLaw (reproductionKernel Q B) initial,
      (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
        {x | u ∈ normalEntranceLine B x}.indicator (fun x => coefficient x *
          totalWeight B (depth x) (State.treeHistory (depth x) (fun v =>
            (State.descendantTree u x v).map (Sum.elim id Subtype.val)))) |
          hL.measurableSpace] x ≤
        {x | u ∈ normalEntranceLine B x}.indicator coefficient x := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have hW (n : ℕ) : Measurable (fun t : List α → Option S =>
      totalWeight B n (State.treeHistory n t)) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hWjoint : Measurable (fun p : (List α → Option S) × ℕ =>
      totalWeight B p.2 (State.treeHistory p.2 p.1)) :=
    measurable_from_prod_countable_left hW
  have hi := condLExp_immigrationSubtree Q B hB initial u
    (fun p => coefficient p.1 * totalWeight B (depth p.1) (State.treeHistory (depth p.1) p.2))
    ((hc.comp measurable_fst).mul
      (hWjoint.comp (measurable_snd.prodMk (hd.comp measurable_fst))))
  filter_upwards [hi] with x hx
  rw [hx]
  by_cases hu : u ∈ normalEntranceLine B x
  · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hu)]
    rw [lintegral_const_mul _ (hW (depth x))]
    calc
      _ ≤ coefficient x * 1 := by
        gcongr
        exact lintegral_totalWeight_le_one Q B hB _ (depth x)
      _ = coefficient x := mul_one _
  · simp only [Set.indicator_of_notMem
      (show x ∉ {x | u ∈ normalEntranceLine B x} from hu), le_refl]

/-- Actual ancestral coefficients are stopped-observable after role erasure.
Consequently the normal-subtree bound applies to the genuine weighted
immigration term, without an extra coefficient-measurability or root-support
premise. -/
theorem condLExp_immigrationAddressContinuation_le [Countable Root]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (r : Root) (n : ℕ) (z : Fin n → α)
    (depth : (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)) → ℕ)
    (hd : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      depth) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    letI := reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ x ∂State.generationPathLaw (reproductionKernel Q B) initial,
      (State.generationPathLaw (reproductionKernel Q B) initial)⁻[
        {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator (fun x =>
          addressWeight B n z (fun k p => (x k.1 (r,p.2)).map (Sum.elim id Subtype.val)) *
          totalWeight B (depth x) (State.treeHistory (depth x) (fun v =>
            (State.descendantTree (r, List.ofFn z) x v).map (Sum.elim id Subtype.val)))) |
          hL.measurableSpace] x ≤
        {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator (fun x =>
          addressWeight B n z (fun k p => (x k.1 (r,p.2)).map (Sum.elim id Subtype.val))) x := by
  classical
  let := reproductionKernel_isMarkovKernel Q B hB
  let f : S ⊕ B.domain → S := Sum.elim id Subtype.val
  have hf : Measurable f := measurable_id.sumElim measurable_subtype_coe
  let c := fun x : Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain) =>
    if (r, List.ofFn z) ∈ normalEntranceLine B x then
      addressWeight B n z (fun k p => (x k.1 (r,p.2)).map f) else 0
  have hc : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace] c := by
    have hi := StoppingLine.measurable_boundaryWeight (B.comap f)
      (measurableSet_domain_comap B hf hB.measurableSet_domain)
      (measurable_density_comap B hf hB.measurable_density)
      (isOptionalLine_normalEntranceLine (Root := Root) B) r n z
    simpa only [addressWeight_comap] using hi
  have hi := condLExp_immigrationContinuation_le Q B hB initial (r, List.ofFn z) c hc depth hd
  have he (x) : {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator
      (fun x => c x * totalWeight B (depth x) (State.treeHistory (depth x) (fun v =>
        (State.descendantTree (r, List.ofFn z) x v).map f))) x =
      {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator
      (fun x => addressWeight B n z (fun k p => (x k.1 (r,p.2)).map f) *
        totalWeight B (depth x) (State.treeHistory (depth x) (fun v =>
          (State.descendantTree (r, List.ofFn z) x v).map f))) x := by
    by_cases hu : (r, List.ofFn z) ∈ normalEntranceLine B x <;> simp [hu,c]
  have hec (x) : {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator c x =
      {x | (r, List.ofFn z) ∈ normalEntranceLine B x}.indicator
        (fun x => addressWeight B n z (fun k p => (x k.1 (r,p.2)).map f)) x := by
    by_cases hu : (r, List.ofFn z) ∈ normalEntranceLine B x <;> simp [hu,c]
  dsimp only [f] at he hec hi
  simpa only [funext he, funext hec] using hi

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
