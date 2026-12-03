/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.State.StrongBranching
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Ancestral
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.FiniteGeneration

namespace BranchProc

/-!
# Conditional local-bias mass at arbitrary optional lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `condLExp_continuationWeight` proves that the weighted continuation density
  at a fixed member of an arbitrary optional line has conditional mean equal
  to its boundary coefficient. The coefficient and continuation depth are
  observable in the stopped information; nonzero coefficients belong to
  present eligible states. No generation-observability assumption is used.

* `condLExp_tsum_continuationWeight` sums the conditional identity over any
  countable tested family, without assuming injectivity or a line enumeration.
* `measurable_boundaryWeight` derives stopped observability of the actual
  ancestral density on boundary membership.
* `condLExp_addressContinuation` specializes to actual ancestral densities in
  the eligible-root tree, deriving endpoint support and boundary measurability.
* `condLExp_lineContinuation` proves the full conditional boundary sum
  `E[∑_(u∈L) R_u W_(m_u)(T_u) | F_L] = ∑_(u∈L) R_u`, with random
  stopped-observable depths `m_u`, without generation observability of `L`.

The ordinary offspring kernel is state-dependent. The coefficient interfaces
allow any joint initial root law; the actual-density corollaries use one
eligible initial root. Local family-dependent densities have the existing
`IsAdmissible` normalization and support. Coefficients may be infinite and the
random continuation depth need not be bounded. No moment, standard Borel,
line enumeration or coverage assumption is added.

This is the conditional subtree normalization step in J. D. Biggins and
A. E. Kyprianou, *Measure change in multitype branching* (2004), Lemma 14.2,
p. 578, DOI 10.1239/aap/1086957585, generalized from harmonic weights to
local density products. It directly applies the existing arbitrary-optional-line
strong branching theorem; no conditional law or branching proof is repeated.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal

variable {Root α S : Type*} [MeasurableSpace S]
  [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Root) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" =>
  fun u : RootIndexed.TreeNode Root α =>
    MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance

set_option backward.isDefEq.respectTransparency false

/-- Arbitrary optional-line conditional normalization of a boundary-weighted
continuation. The original tree's strong branching property is the only
conditional-law input; local density normalization supplies the remaining mean. -/
theorem condLExp_continuationWeight
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (bias : LocalBias S α) (hbias : bias.IsAdmissible Q)
    (initial : Measure (Root → Option S)) [IsProbabilityMeasure initial]
    {L : (Π n : ℕ, (Root × (Fin n → α)) → Option S) → Set (RootIndexed.TreeNode Root α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation) L)
    (u : RootIndexed.TreeNode Root α)
    (coefficient : (Π n : ℕ, (Root × (Fin n → α)) → Option S) → ℝ≥0∞) (hc : Measurable[hL.measurableSpace] coefficient)
    (depth : (Π n : ℕ, (Root × (Fin n → α)) → Option S) → ℕ) (hd : Measurable[hL.measurableSpace] depth)
    (hsupport : ∀ᵐ x ∂State.generationPathLaw Q initial, u ∈ L x → coefficient x ≠ 0 →
      ∃ s, State.stateAt u x = some s ∧ s ∈ bias.domain) :
    (State.generationPathLaw Q initial)⁻[{x | u ∈ L x}.indicator
      (fun x => coefficient x * totalWeight bias (depth x)
        (State.treeHistory (depth x) (State.descendantTree u x))) | hL.measurableSpace]
      =ᵐ[State.generationPathLaw Q initial]
      {x | u ∈ L x}.indicator coefficient := by
  have hW (n : ℕ) : Measurable (fun t : List α → Option S =>
      totalWeight bias n (State.treeHistory n t)) :=
    (measurable_totalWeight bias hbias.measurableSet_domain hbias.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hWjoint : Measurable (fun p : (List α → Option S) × ℕ =>
      totalWeight bias p.2 (State.treeHistory p.2 p.1)) :=
    measurable_from_prod_countable_left hW
  have hg : Measurable[hL.measurableSpace.prod inferInstance]
      (fun p : (Π n : ℕ, (Root × (Fin n → α)) → Option S) × (List α → Option S) =>
        coefficient p.1 * totalWeight bias (depth p.1)
          (State.treeHistory (depth p.1) p.2)) :=
    (hc.comp measurable_fst).mul
      (hWjoint.comp (measurable_snd.prodMk (hd.comp measurable_fst)))
  have hi := State.condLExp_on_optionalLine Q initial hL u _ hg
  refine hi.trans ?_
  filter_upwards [hsupport] with x hsupport
  by_cases hu : u ∈ L x
  · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ L x} from hu)]
    rw [lintegral_const_mul _ (hW (depth x))]
    by_cases hz : coefficient x = 0
    · simp [hz]
    · obtain ⟨s, hs, hD⟩ := hsupport hu hz
      rw [hs]
      have hn : (∫⁻ t, totalWeight bias (depth x) (State.treeHistory (depth x) t)
          ∂State.treeKernel Q (some s)) = 1 :=
        lintegral_totalWeight Q bias hbias ⟨s, hD⟩ (depth x)
      rw [hn, mul_one]
  · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ L x} from hu)]

/-- Conditional compensation for a countable family of weighted continuations
on any optional line. Repeated tested addresses are allowed, since both sides
sum the same coefficients; no enumeration of the realized line is required. -/
theorem condLExp_tsum_continuationWeight {I : Type*} [Countable I]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (bias : LocalBias S α) (hbias : bias.IsAdmissible Q)
    (initial : Measure (Root → Option S)) [IsProbabilityMeasure initial]
    {L : (Π n : ℕ, (Root × (Fin n → α)) → Option S) →
      Set (RootIndexed.TreeNode Root α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation) L)
    (nodes : I → RootIndexed.TreeNode Root α)
    (coefficient : I → (Π n : ℕ, (Root × (Fin n → α)) → Option S) → ℝ≥0∞)
    (hc : ∀ i, Measurable[hL.measurableSpace] (coefficient i))
    (depth : I → (Π n : ℕ, (Root × (Fin n → α)) → Option S) → ℕ)
    (hd : ∀ i, Measurable[hL.measurableSpace] (depth i))
    (hsupport : ∀ i, ∀ᵐ x ∂State.generationPathLaw Q initial,
      nodes i ∈ L x → coefficient i x ≠ 0 →
        ∃ s, State.stateAt (nodes i) x = some s ∧ s ∈ bias.domain) :
    (State.generationPathLaw Q initial)⁻[
      (fun x => ∑' i, {x | nodes i ∈ L x}.indicator
        (fun x => coefficient i x * totalWeight bias (depth i x)
          (State.treeHistory (depth i x) (State.descendantTree (nodes i) x))) x) |
      hL.measurableSpace] =ᵐ[State.generationPathLaw Q initial]
      fun x => ∑' i, {x | nodes i ∈ L x}.indicator (coefficient i) x := by
  have hW (n : ℕ) : Measurable (fun t : List α → Option S =>
      totalWeight bias n (State.treeHistory n t)) :=
    (measurable_totalWeight bias hbias.measurableSet_domain hbias.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hWjoint : Measurable (fun p : (List α → Option S) × ℕ =>
      totalWeight bias p.2 (State.treeHistory p.2 p.1)) :=
    measurable_from_prod_countable_left hW
  have hm (i : I) : Measurable (fun x => {x | nodes i ∈ L x}.indicator
      (fun x => coefficient i x * totalWeight bias (depth i x)
        (State.treeHistory (depth i x) (State.descendantTree (nodes i) x))) x) :=
    (((hc i).mono hL.measurableSpace_le le_rfl).mul
      (hWjoint.comp ((State.descendantTree_measurable (nodes i)).prodMk
        ((hd i).mono hL.measurableSpace_le le_rfl)))).indicator
      (hL.toIsRandomLine.measurableSet_mem (nodes i))
  have hi := condLExp_tsum (P := State.generationPathLaw Q initial) hL.measurableSpace (fun i => (hm i).aemeasurable)
  let X (i : I) := fun x => {x | nodes i ∈ L x}.indicator
    (fun x => coefficient i x * totalWeight bias (depth i x)
      (State.treeHistory (depth i x) (State.descendantTree (nodes i) x))) x
  have hsum : (∑' i, X i) = (fun x => ∑' i, X i x) :=
    funext (fun _ => ENNReal.tsum_apply)
  change (State.generationPathLaw Q initial)⁻[(fun x => ∑' i, X i x) |
    hL.measurableSpace] =ᵐ[State.generationPathLaw Q initial] _
  rw [← hsum]
  refine hi.trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => condLExp_continuationWeight Q bias hbias
    initial hL (nodes i) (coefficient i) (hc i) (depth i) (hd i) (hsupport i))] with x hx
  rw [ENNReal.tsum_apply]
  exact tsum_congr (fun i => hx i)

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
/-- The actual ancestral density, censored off the optional boundary, is
observable at that boundary; generation observability is unnecessary. -/
theorem measurable_boundaryWeight
    (bias : LocalBias S α) (hD : MeasurableSet bias.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => bias.density s ξ i)))
    {L : (Π k : ℕ, (Root × (Fin k → α)) → Option S) →
      Set (RootIndexed.TreeNode Root α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation) L)
    (r : Root) (n : ℕ) (z : Fin n → α) :
    Measurable[hL.measurableSpace] (fun x =>
      if (r, List.ofFn z) ∈ L x then
        addressWeight bias n z (fun k p => x k.1 (r, p.2)) else 0) :=
  hL.measurable_boundary_state initialInformation reproductionInformation
    State.rootStates_measurable.comap_le (fun v => (State.offspringStates_measurable v).comap_le)
    (r, List.ofFn z) _ (measurable_addressWeight_ancestralPast bias hD hr r n z) 0

/-- Conditional decomposition for the actual ancestral density at a fixed
member of an arbitrary optional line in the single-root tree. All support and
boundary measurability are derived; neither is an extra caller assumption. -/
theorem condLExp_addressContinuation
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (bias : LocalBias S α) (hbias : bias.IsAdmissible Q) (s : bias.domain)
    {L : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) →
      Set (RootIndexed.TreeNode Unit α)}
    (hL : Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance)) L)
    (n : ℕ) (z : Fin n → α)
    (depth : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℕ)
    (hd : Measurable[hL.measurableSpace] depth) :
    (State.pathKernel Q (some s.1))⁻[
      {x | ((), List.ofFn z) ∈ L x}.indicator
        (fun x => addressWeight bias n z (fun k p => x k.1 ((), p.2)) *
          totalWeight bias (depth x) (State.treeHistory (depth x)
            (State.descendantTree ((), List.ofFn z) x))) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)]
      fun x => if ((), List.ofFn z) ∈ L x then
        addressWeight bias n z (fun k p => x k.1 ((), p.2)) else 0 := by
  let c := fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
    if ((), List.ofFn z) ∈ L x then
      addressWeight bias n z (fun k p => x k.1 ((), p.2)) else 0
  have hc : Measurable[hL.measurableSpace] c :=
    measurable_boundaryWeight bias hbias.measurableSet_domain hbias.measurable_density hL () n z
  have hs := ae_addressWeight_supported Q bias hbias s n z
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)] at hs
  have ha := ae_of_ae_map (μ := State.pathKernel Q (some s.1))
    (show AEMeasurable (fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
      fun u : List α => x u.length ((), u.get)) (State.pathKernel Q (some s.1)) from
        (by fun_prop : Measurable _).aemeasurable) hs
  have hsupport : ∀ᵐ x ∂State.generationPathLaw Q
      (Measure.dirac (fun _ : Unit => some s.1)),
      ((), List.ofFn z) ∈ L x → c x ≠ 0 →
        ∃ v, State.stateAt ((), List.ofFn z) x = some v ∧ v ∈ bias.domain := by
    rw [← State.pathKernel_eq_generationPathLaw]
    filter_upwards [ha] with x hx hu hnonzero
    have hweight : addressWeight bias n z (fun k p => x k.1 ((), p.2)) ≠ 0 := by
      simpa only [c, hu, ↓reduceIte] using hnonzero
    have hread : State.treeHistory n (fun u : List α => x u.length ((), u.get)) =
        (fun k p => x k.1 ((), p.2)) := by
      funext k p
      exact State.stateAt_ofFn x k.1 p
    rw [hread] at hx
    obtain ⟨v, hv, hD⟩ := hx hweight
    exact ⟨v, hv, hD⟩
  have hi := condLExp_continuationWeight Q bias hbias
    (Measure.dirac (fun _ : Unit => some s.1)) hL ((), List.ofFn z) c hc depth hd hsupport
  rw [← State.pathKernel_eq_generationPathLaw] at hi
  have hleft : {x | ((), List.ofFn z) ∈ L x}.indicator
      (fun x => c x * totalWeight bias (depth x) (State.treeHistory (depth x)
        (State.descendantTree ((), List.ofFn z) x))) =
    {x | ((), List.ofFn z) ∈ L x}.indicator
      (fun x => addressWeight bias n z (fun k p => x k.1 ((), p.2)) *
        totalWeight bias (depth x) (State.treeHistory (depth x)
          (State.descendantTree ((), List.ofFn z) x))) := by
    funext x
    by_cases hu : ((), List.ofFn z) ∈ L x <;> simp [c, Set.indicator, hu]
  have hright : {x | ((), List.ofFn z) ∈ L x}.indicator c = c := by
    funext x
    by_cases hu : ((), List.ofFn z) ∈ L x <;> simp [c, Set.indicator, hu]
  rw [hleft, hright] at hi
  exact hi

/-- Full conditional boundary-mass decomposition for an arbitrary optional
line. Continuations can have different random depths known at the line.
The weights are the actual ancestral local-density products, not caller-supplied
conditional-expectation hypotheses. The line may be empty or non-exhaustive. -/
theorem condLExp_lineContinuation
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (bias : LocalBias S α) (hbias : bias.IsAdmissible Q) (s : bias.domain)
    {L : (Π k : ℕ, (Unit × (Fin k → α)) → Option S) →
      Set (RootIndexed.TreeNode Unit α)}
    (hL : Tree.IsOptionalLine (Tree.linePast
      (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance)
      (fun u => MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance)) L)
    (depth : List α → (Π k : ℕ, (Unit × (Fin k → α)) → Option S) → ℕ)
    (hd : ∀ u, Measurable[hL.measurableSpace] (depth u)) :
    (State.pathKernel Q (some s.1))⁻[
      (fun x => ∑' u : List α, {x | ((), u) ∈ L x}.indicator
        (fun x => addressWeight bias u.length u.get (fun k p => x k.1 ((), p.2)) *
          totalWeight bias (depth u x) (State.treeHistory (depth u x)
            (State.descendantTree ((), u) x))) x) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)]
      fun x => ∑' u : List α, if ((), u) ∈ L x then
        addressWeight bias u.length u.get (fun k p => x k.1 ((), p.2)) else 0 := by
  let X (u : List α) := fun x => {x | ((), u) ∈ L x}.indicator
    (fun x => addressWeight bias u.length u.get (fun k p => x k.1 ((), p.2)) *
      totalWeight bias (depth u x) (State.treeHistory (depth u x)
        (State.descendantTree ((), u) x))) x
  have hW (n : ℕ) : Measurable (fun t : List α → Option S =>
      totalWeight bias n (State.treeHistory n t)) :=
    (measurable_totalWeight bias hbias.measurableSet_domain hbias.measurable_density n).comp
      (State.measurable_treeHistory n)
  have hWjoint : Measurable (fun p : (List α → Option S) × ℕ =>
      totalWeight bias p.2 (State.treeHistory p.2 p.1)) :=
    measurable_from_prod_countable_left hW
  have hm (u : List α) : Measurable (X u) :=
    (((measurable_addressWeight bias hbias.measurableSet_domain hbias.measurable_density
      u.length u.get).comp (by fun_prop)).mul
      (hWjoint.comp ((State.descendantTree_measurable ((), u)).prodMk
        ((hd u).mono hL.measurableSpace_le le_rfl)))).indicator
      (hL.toIsRandomLine.measurableSet_mem ((), u))
  have hi := condLExp_tsum (P := State.pathKernel Q (some s.1))
    hL.measurableSpace (fun u => (hm u).aemeasurable)
  have hsum : (∑' u, X u) = (fun x => ∑' u, X u x) :=
    funext (fun _ => ENNReal.tsum_apply)
  change (State.pathKernel Q (some s.1))⁻[(fun x => ∑' u, X u x) |
    hL.measurableSpace] =ᵐ[State.pathKernel Q (some s.1)] _
  rw [← hsum]
  refine hi.trans ?_
  have ha (u : List α) := condLExp_addressContinuation Q bias hbias s hL
    u.length u.get (depth u) (hd u)
  simp only [List.ofFn_get] at ha
  filter_upwards [ae_all_iff.mpr ha] with x hx
  rw [ENNReal.tsum_apply]
  exact tsum_congr (fun u => hx u)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
