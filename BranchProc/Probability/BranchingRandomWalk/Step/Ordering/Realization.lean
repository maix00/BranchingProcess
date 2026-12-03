/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Presentation.Basic
public import BranchProc.Probability.BranchingRandomWalk.Step.PointMeasure.Basic
public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.MeasureInvariance
public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.ByPotential
public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.Ranked

import BranchProc.MeasureTheory.Selection.NSelection.Admissible
import BranchProc.MeasureTheory.Selection.NSelection.ByValue

namespace BranchProc

/-!
# Measurable ordering of a random branching step

The raw random input is realized as an optional-slot step. A measurably
orderable random step admits a measurable ordered realization. A deterministic
rule carries a measurable legal domain: orderedness, child coverage and complete
point-measure preservation are required on that domain only. The ordered
realization still has the ordinary deterministic `Step ι X` type;
`orderedSteps` is its property, not a wrapper type.

The slot type is abstract. A least slot is required only when reading the
leftmost displacement. Pointwise existence of an ordering is insufficient:
the ordered realization itself must be measurable.

This module only orders one step at a time. Its `covers` field and point
measure identity on the domain do not identify which raw slot supplies an ordered slot when
marks coincide, so they are not a lineage transport. The deterministic
combinatorial transport is
`BranchProc.Combinatorics.Branching.StepField.orderingAddress` and
`BranchProc.Combinatorics.UlamHarris.MarkedTree.orderingTransport`; these recursively
move descendants along the actual support-covering relabelings. A measurable
random whole-tree ordering additionally needs a jointly measurable family of
maps `f_{ω,v} : κ → ι` indexed by the sample and each old parent, with
injectivity, support coverage, and the exact slot identity
`orderedStep(ω,u,i) = rawStep(ω,Tω(u),f_{ω,Tω(u)}(i))`. Its address map must
satisfy `Tω([]) = []` and
`Tω(u ++ [i]) = Tω(u) ++ [f_{ω,Tω(u)}(i)]`, and the resulting map on marked
trees must be measurable. Neither this local structure (which supplies only
child values and point measures) nor pointwise `Step.IsOrderable` supplies
that measurable lineage selection.

For the measurable step ordering \(O\) and its ordered realization,

\[\begin{aligned}
O&:\operatorname{Step}(\iota,X)\to\operatorname{Step}(\kappa,X),\\
\xi(j)=\operatorname{some}(y)&\Longrightarrow
  \exists i,\ O(\xi)(i)=\operatorname{some}(y),\\
\operatorname{stepPointMeasure}(O(\xi))
  &=\operatorname{stepPointMeasure}(\xi).
\end{aligned}\]

These identities and orderedness hold for \(\xi\) in the legal domain.
The map \(O\) is measurable on the whole raw space; the canonical ranked
rule returns the empty step outside its lower-finite domain.

## Public declarations

* `MeasurableStepOrdering` is a measurable map from raw steps to ordered
  steps with a measurable legal domain; orderedness, child coverage and equality
  of point measures hold there. `MeasurableStepOrdering.ranked` constructs it
  from the complete lower-finite rank enumeration. `MeasurableStepOrdering.first?`
  reads its least-slot displacement, and `first?_measurable` proves the
  resulting `Option X`-valued map measurable.
* `StepPresentation.IsMeasurablyOrderable` expresses the same realization
  conditions for a random presented step. The existence and construction
  interfaces are `MeasurableStepOrdering.random_isMeasurablyOrderable`,
  `StepPresentation.isMeasurablyOrderable_of_isOrdered`, and
  `StepPresentation.orderedRealization`.
* `StepPresentation.orderedRealization_measurable`,
  `orderedRealization_isOrderedBy`, `raw_child_mem_orderedRealization`, and
  `orderedRealization_pointMeasure` give the measurable, ordered, covering,
  and point-measure-preserving properties of the chosen realization.
  `orderedRealization_pointMeasure_measurable` supplies measurability of its
  point measure, and `orderedRealization_branchingLaw` identifies its
  point-measure law with the original branching law.
* `StepPresentation.leftmostDisplacement?` returns `some x` when the ordered
  realization has a least-slot child and `none` when it is empty.
  `leftmostDisplacement?_measurable` proves measurability, while
  `leftmostDisplacement?_eq_some_le` states that the selected child's
  potential is minimal among all realized children.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching

/-- A measurable deterministic ordering rule for branching steps.  The rule
reads only the step supplied to it; consequently, when it is applied at a
tree node it cannot inspect marks at other nodes or future generations. -/
structure MeasurableStepOrdering
    (ι κ X : Type*) [MeasurableSpace X] [LT κ]
    (φ : Potential X) where
  ordered : Combinatorics.Branching.Step ι X →
    Combinatorics.Branching.Step κ X
  measurable_ordered : Measurable ordered
  domain : Set (Combinatorics.Branching.Step ι X)
  measurableSet_domain : MeasurableSet domain
  isOrderedBy : ∀ ξ, ξ ∈ domain → (ordered ξ).IsOrderedBy φ
  covers : ∀ ξ, ξ ∈ domain → ∀ j y, ξ j = some y → ∃ i, ordered ξ i = some y
  pointMeasure_ordered : ∀ ξ, ξ ∈ domain →
    stepPointMeasure (ordered ξ) = stepPointMeasure ξ

instance {ι κ X : Type*} [MeasurableSpace X] [LT κ] {φ : Potential X} :
    CoeFun (MeasurableStepOrdering ι κ X φ)
      (fun _ => Combinatorics.Branching.Step ι X →
        Combinatorics.Branching.Step κ X) :=
  ⟨MeasurableStepOrdering.ordered⟩

/-- Complete measurable rank ordering on the lower-finite key domain.
Invalid configurations return the empty step. -/
noncomputable def MeasurableStepOrdering.ranked
    {X : Type*} [MeasurableSpace X] (φ : Potential X) :
    MeasurableStepOrdering ℕ ℕ X φ where
  ordered := Step.ranked φ
  measurable_ordered := Step.ranked_measurable φ
  isOrderedBy := fun ξ _ => Step.ranked_isOrderedBy φ ξ
  domain := {ξ | Combinatorics.Selection.NSelection.IsLowerFiniteBy
    (ξ.potentialValue' φ) (support ξ)}
  measurableSet_domain := by
    apply Combinatorics.Selection.NSelection.measurableSet_lowerFiniteDomain
      (fun ξ : Step ℕ X => ξ.potentialValue' φ) support
    · rw [measurable_set_iff]
      intro p
      exact measurableSet_setOfPred.mp (survive_measurableSet p)
    · exact Combinatorics.Selection.NSelection.measurable_valueKey_lt _
        (Step.potentialValue'_measurable φ)
  covers := by
    intro ξ hξ j y hj
    obtain ⟨i, hi, _⟩ := Step.ranked_covers φ ξ hξ hj
    exact ⟨i, hi.2⟩
  pointMeasure_ordered := Step.ranked_pointMeasure φ

/-- The optional first selected child selected by a deterministic measurable ordering
rule. -/
def MeasurableStepOrdering.first?
    {ι κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Potential X}
    (R : MeasurableStepOrdering ι κ X φ)
    (ξ : Combinatorics.Branching.Step ι X) : Option X :=
  R ξ ⊥

theorem MeasurableStepOrdering.first?_measurable
    {ι κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Potential X}
    (R : MeasurableStepOrdering ι κ X φ) :
    Measurable R.first? :=
  (measurable_pi_apply ⊥).comp R.measurable_ordered

/-- A random step has a measurable ordering when it has a measurable ordered
realization, every raw child occurs in that realization, and the complete
point measure (hence multiplicity) is preserved. -/
def StepPresentation.IsMeasurablyOrderable
    {Ω ι X : Type*} (κ : Type*) [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] (φ : Potential X) (S : StepPresentation Ω ι X) : Prop :=
  ∃ T : Ω → Combinatorics.Branching.Step κ X,
    Measurable T ∧
    (∀ ω, (T ω).IsOrderedBy φ) ∧
    (∀ ω j y, S ω j = some y → ∃ i, T ω i = some y) ∧
    ∀ ω, stepPointMeasure (T ω) = S.pointMeasure ω

/-- A deterministic measurable ordering rule supplies a measurable ordering
of a random step taking values in its domain, by composition. This route preserves the fact
that the ordered observation at a node reads only that node's mark. -/
theorem MeasurableStepOrdering.random_isMeasurablyOrderable
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] {φ : Potential X} (R : MeasurableStepOrdering ι κ X φ)
    (S : StepPresentation Ω ι X) (hS : ∀ ω, S ω ∈ R.domain) :
    S.IsMeasurablyOrderable κ φ := by
  refine ⟨fun ω => R (S ω), R.measurable_ordered.comp S.measurable_toFun,
    fun ω => R.isOrderedBy (S ω) (hS ω), ?_, fun ω => R.pointMeasure_ordered (S ω) (hS ω)⟩
  intro ω j y hj
  exact R.covers (S ω) (hS ω) j y hj

/-- An already measurably realized ordered input supplies its own ordering. -/
theorem StepPresentation.isMeasurablyOrderable_of_isOrdered
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT ι] (φ : Potential X) (S : StepPresentation Ω ι X)
    (h : ∀ ω, (S ω).IsOrderedBy φ) : S.IsMeasurablyOrderable ι φ := by
  refine ⟨S, S.measurable_toFun, h, ?_, fun _ => rfl⟩
  intro ω j y hj
  exact ⟨j, hj⟩

/-- Choose the measurable ordered realization supplied by the property. -/
noncomputable def StepPresentation.orderedRealization
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) :
    Ω → Combinatorics.Branching.Step κ X :=
  Classical.choose h

theorem StepPresentation.orderedRealization_measurable
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) :
    Measurable (S.orderedRealization h) :=
  (Classical.choose_spec h).1

theorem StepPresentation.orderedRealization_isOrderedBy
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) (ω : Ω) :
    (S.orderedRealization h ω).IsOrderedBy φ :=
  (Classical.choose_spec h).2.1 ω

theorem StepPresentation.raw_child_mem_orderedRealization
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) (ω : Ω) {j : ι} {y : X}
    (hj : S ω j = some y) :
    ∃ i, S.orderedRealization h ω i = some y :=
  (Classical.choose_spec h).2.2.1 ω j y hj

/-- Measurable ordering preserves the random point measure exactly. -/
theorem StepPresentation.orderedRealization_pointMeasure
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) (ω : Ω) :
    stepPointMeasure (S.orderedRealization h ω) = S.pointMeasure ω :=
  (Classical.choose_spec h).2.2.2 ω

theorem StepPresentation.orderedRealization_pointMeasure_measurable
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable κ] [LT κ] {φ : Potential X}
    (S : StepPresentation Ω ι X) (h : S.IsMeasurablyOrderable κ φ) :
    Measurable (fun ω => stepPointMeasure (S.orderedRealization h ω)) :=
  stepPointMeasure_measurable.comp (S.orderedRealization_measurable h)

/-- Consequently the pushforward point-measure law is unchanged. -/
theorem StepPresentation.orderedRealization_branchingLaw
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable ι] [Countable κ] [LT κ] {φ : Potential X}
    (S : StepPresentation Ω ι X) (P : Measure Ω)
    (h : S.IsMeasurablyOrderable κ φ) :
    P.map (fun ω => stepPointMeasure (S.orderedRealization h ω)) =
      S.branchingLaw P := by
  rw [show (fun ω => stepPointMeasure (S.orderedRealization h ω)) =
      S.pointMeasure from funext (S.orderedRealization_pointMeasure h)]
  rfl

/-- The random leftmost displacement is read at the least slot after
measurable ordering. It is optional because a step may have no children. -/
noncomputable def StepPresentation.leftmostDisplacement?
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) : Ω → Option X :=
  fun ω => S.orderedRealization h ω ⊥

theorem StepPresentation.leftmostDisplacement?_measurable
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Potential X} (S : StepPresentation Ω ι X)
    (h : S.IsMeasurablyOrderable κ φ) :
    Measurable (S.leftmostDisplacement? h) :=
  (measurable_pi_apply ⊥).comp (S.orderedRealization_measurable h)

/-- On a nonempty realization, the least ordered slot is no larger than every
raw child displacement. -/
theorem StepPresentation.leftmostDisplacement?_eq_some_le
    {Ω ι κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Potential X}
    (S : StepPresentation Ω ι X) (h : S.IsMeasurablyOrderable κ φ) (ω : Ω)
    (hne : ∃ j, survive (S ω) j) :
    ∃ x, S.leftmostDisplacement? h ω = some x ∧
      ∀ j y, S ω j = some y → φ x ≤ φ y := by
  obtain ⟨j, y, hj⟩ := hne
  obtain ⟨i, hi⟩ := S.raw_child_mem_orderedRealization h ω hj
  have hordered := S.orderedRealization_isOrderedBy h ω
  have himap : (S.orderedRealization h ω).map φ i = some (φ y) := by
    simp [hi]
  have hfirstMap : survive ((S.orderedRealization h ω).map φ) ⊥ :=
    orderedSteps_survive_of_le _ hordered bot_le ⟨φ y, himap⟩
  have hfirst : survive (S.orderedRealization h ω) ⊥ :=
    (survive_map_iff φ _ _).1 hfirstMap
  obtain ⟨xmark, hx⟩ := hfirst
  have hxmap : (S.orderedRealization h ω).map φ ⊥ = some (φ xmark) := by
    simp [hx]
  refine ⟨xmark, hx, ?_⟩
  intro k z hk
  obtain ⟨r, hr⟩ := S.raw_child_mem_orderedRealization h ω hk
  have hrmap : (S.orderedRealization h ω).map φ r = some (φ z) := by
    simp [hr]
  by_cases hrbot : r = ⊥
  · subst r
    exact le_of_eq (Option.some.inj (hxmap.symm.trans hrmap))
  · exact hordered.2 ⊥ r (φ xmark) (φ z) (bot_lt_iff_ne_bot.mpr hrbot) hxmap hrmap

end ProbabilityTheory.BranchingRandomWalk
