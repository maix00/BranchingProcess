/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Immigration.Observation
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path
public import BranchProc.Combinatorics.UlamHarris.Line.Sum
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths
public import BranchingProcessTest.Mallein2018Stable.MarkedCountLaw
/-!
# The full spinal corridor and relative-family cutoff event

## Public declarations

* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.spinalCorridorCondition`
  imposes the actual scalar corridor and relative-family cutoff on the existing
  joint ancestral observations.
* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.spinalCorridorCondition_sibling_iff`
  proves the calibrated threshold is exactly the original sibling-log cutoff
  on present finite-weight families.
* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.spinalCorridorEvent` is
  the generation-n spinal corridor event, retaining the relative family
  cutoff at every selected ancestral child and both endpoint generations.
* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.spinalCorridorEvent_iff_on_ray`
  identifies it with the constraints on the actual realized unique spine.
* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.measurableSet_spinalCorridorEvent`
  locates this concrete event in the first-normal-line information, without
  an assumed coefficient-measurability premise.

* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.immigration_count_on_spinalCorridor_condLExp`
  inserts the concrete full-spine event into the established normal-subtree
  count integral; no coefficient-measurability hypothesis remains.

* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.immigration_count_on_spinalCorridor_condLExp_le`
  removes the subtree family cutoff and bounds its conditional mean by the
  original-law unmarked BRW path-count mean.

* `BranchingProcessTest.Mallein2018Stable.SpinalEvent.spinal_count_decomposition`
  independently reconstructs the actual present-node count split into the
  spinal endpoint and first-normal descendant sums.

The source ordinary-mean comparison is reconstructed by dropping the family
cutoff, transporting the complete state tree and identifying the unmarked
path count. It does not call Core's completed integral comparison.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, pp.10–11, full-spine good event
in the conditional Λ(u) estimate. The cutoff is expressed through the
all-family mark log W+X with the exact
threshold log(1+exp R), not R. At a present finite-weight family this is exactly
the source sibling-log cutoff ξ≤R, including ξ=−∞ for no siblings. The
pointwise equivalence below retains those domain hypotheses; normalization
transfers a.e. finiteness to the joint spinal law without an added moment.
Positions use Core's reflected exp(−X)
convention. The observation reads inherited states and strict ancestors'
whole offspring families. It does not inspect normal descendants or own
reproduction of the generation-n endpoint. No moment or admissibility
assumption is needed for this information assertion.
-/
@[expose] public section
namespace BranchingProcessTest.Mallein2018Stable.SpinalEvent
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

def spinalCorridorCondition {ι : Type*} (B : Spine.LocalBias ℝ ι)
    (lower upper : ℕ → ℝ) (R : ℝ) (u : List ι)
    (p : (Fin (u.length + 1) → Option (ℝ ⊕ B.domain)) ×
      (Fin u.length → Step ι (ℝ ⊕ B.domain))) : Prop :=
  (∀ k : Fin (u.length + 1),
    lower k ≤ ((p.1 k).map (Sum.elim id Subtype.val)).getD 0 ∧
    ((p.1 k).map (Sum.elim id Subtype.val)).getD 0 ≤ upper k) ∧
  ∀ j : Fin u.length, BranchingRandomWalk.relativeSpinalWeight realPotential
    ((p.2 j).map (Sum.elim id Subtype.val),u.get j) ≤ Real.log (1 + Real.exp R)

private theorem measurableSet_corridorCondition {ι : Type*} [Countable ι]
    (B : Spine.LocalBias ℝ ι) (lower upper : ℕ → ℝ) (R : ℝ) (u : List ι) :
    MeasurableSet {p | spinalCorridorCondition B lower upper R u p} := by
  have herase : Measurable (Sum.elim id (Subtype.val : B.domain → ℝ)) :=
    measurable_id.sumElim measurable_subtype_coe
  have hpos (k : Fin (u.length + 1)) : Measurable (fun p :
      (Fin (u.length + 1) → Option (ℝ ⊕ B.domain)) ×
        (Fin u.length → Step ι (ℝ ⊕ B.domain)) =>
      ((p.1 k).map (Sum.elim id Subtype.val)).getD 0) :=
    (measurable_optionGetD 0).comp ((measurable_option_map herase).comp
      ((measurable_pi_apply k).comp measurable_fst))
  have hmark (j : Fin u.length) : Measurable (fun p :
      (Fin (u.length + 1) → Option (ℝ ⊕ B.domain)) ×
        (Fin u.length → Step ι (ℝ ⊕ B.domain)) =>
      BranchingRandomWalk.relativeSpinalWeight realPotential
        ((p.2 j).map (Sum.elim id Subtype.val),u.get j)) :=
    (BranchingRandomWalk.relativeSpinalWeight_measurable_fixedSlot realPotential (u.get j)).comp
      ((Step.map_measurable herase).comp ((measurable_pi_apply j).comp measurable_snd))
  have h1 := MeasurableSet.iInter fun k : Fin (u.length + 1) =>
    (measurableSet_le (measurable_const (a := lower k)) (hpos k)).inter
      (measurableSet_le (hpos k) (measurable_const (a := upper k)))
  have h2 := MeasurableSet.iInter fun j => measurableSet_le (hmark j) (measurable_const (a := Real.log (1 + Real.exp R)))
  convert h1.inter h2 using 1
  ext p
  simp only [spinalCorridorCondition,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]

/-- Exact source sibling-log cutoffs represented by the existing all-family
mark. No equality of the two logarithms is used. -/
theorem spinalCorridorCondition_sibling_iff {ι : Type*} (B : Spine.LocalBias ℝ ι)
    (lower upper : ℕ → ℝ) (R : ℝ) (u : List ι)
    (p : (Fin (u.length + 1) → Option (ℝ ⊕ B.domain)) ×
      (Fin u.length → Step ι (ℝ ⊕ B.domain)))
    (hs : ∀ j, survive ((p.2 j).map (Sum.elim id Subtype.val)) (u.get j))
    (hf : ∀ j, totalPotentialWeight realPotential (-1)
      ((p.2 j).map (Sum.elim id Subtype.val)) ≠ ∞) :
    spinalCorridorCondition B lower upper R u p ↔
      ((∀ k : Fin (u.length + 1),
        lower k ≤ ((p.1 k).map (Sum.elim id Subtype.val)).getD 0 ∧
        ((p.1 k).map (Sum.elim id Subtype.val)).getD 0 ≤ upper k) ∧
      ∀ j : Fin u.length, ENNReal.log (BranchingRandomWalk.relativeSiblingWeight realPotential
        ((p.2 j).map (Sum.elim id Subtype.val),u.get j)) ≤ (R : EReal)) := by
  unfold spinalCorridorCondition
  apply and_congr Iff.rfl
  exact forall_congr' fun j =>
    (BranchingRandomWalk.log_relativeSiblingWeight_cutoff_iff realPotential _ (hs j) (hf j) R).symm

/-- The complete finite spinal good event, before any normal-subtree averaging. -/
def spinalCorridorEvent {ι : Type*} (B : Spine.LocalBias ℝ ι) (n : ℕ)
    (lower upper : ℕ → ℝ) (R : ℝ) :
    Set (Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ B.domain)) :=
  {x | ∃ u : List ι, u.length = n ∧
    (∀ k : Fin (u.length + 1), (State.stateAt ((),u.take k) x).any Sum.isRight = true) ∧
    spinalCorridorCondition B lower upper R u
      ((fun k : Fin (u.length + 1) => State.stateAt ((),u.take k) x),
       (fun k : Fin u.length => State.offspringStates ((),u.take k) x))}

/-- Whole-path position and family cutoffs are observable in the existing
normal-immigration-line information. They are not independent of one another. -/
theorem measurableSet_spinalCorridorEvent {ι : Type*} [Countable ι]
    (B : Spine.LocalBias ℝ ι) (n : ℕ) (lower upper : ℕ → ℝ) (R : ℝ) :
    MeasurableSet[(Spine.LocalBias.isOptionalLine_normalEntranceLine (Root := Unit) B).measurableSpace] (spinalCorridorEvent B n lower upper R) :=
  Spine.LocalBias.measurableSet_exists_spinalAncestralEvent B () n
    (fun u => {p | spinalCorridorCondition B lower upper R u p})
    (measurableSet_corridorCondition B lower upper R)

/-- On the realized unique ray this is exactly the event imposed on that
spine, with the calibrated original sibling-weight threshold. -/
theorem spinalCorridorEvent_iff_on_ray {ι : Type*}
    (B : Spine.LocalBias ℝ ι)
    (x : Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ B.domain))
    (f : ℕ → ι)
    (hcarrier : Spine.distinguishedNodes (fun v => State.stateAt ((),v) x) =
      Set.range (lineagePrefix f))
    (n : ℕ) (lower upper : ℕ → ℝ) (R : ℝ) :
    x ∈ spinalCorridorEvent B n lower upper R ↔
      spinalCorridorCondition B lower upper R (lineagePrefix f n)
        ((fun k : Fin ((lineagePrefix f n).length + 1) =>
          State.stateAt ((),(lineagePrefix f n).take k) x),
         (fun k : Fin (lineagePrefix f n).length =>
          State.offspringStates ((),(lineagePrefix f n).take k) x)) := by
  have hf : IsRay (Spine.distinguishedNodes (fun v => State.stateAt ((),v) x)) f := by
    intro k
    rw [hcarrier]
    exact ⟨k,rfl⟩
  constructor
  · rintro ⟨u, hlen, hright, hgood⟩
    have hi : u ∈ Spine.distinguishedNodes (fun v => State.stateAt ((),v) x) := by
      have he := hright (⟨u.length,Nat.lt_succ_self _⟩ : Fin (u.length+1))
      change (State.stateAt ((),u) x).any Sum.isRight = true
      simpa only [List.take_length] using he
    rw [hcarrier] at hi
    obtain ⟨m,hm⟩ := hi
    have hmn : m = n := by
      have hh := congrArg List.length hm
      simpa only [length_lineagePrefix,hlen] using hh
    subst m
    subst u
    exact hgood
  · intro hgood
    refine ⟨lineagePrefix f n,length_lineagePrefix f n,?_,hgood⟩
    intro k
    have hkn : (k : ℕ) ≤ n := by
      have hk := k.isLt
      simp only [length_lineagePrefix] at hk
      omega
    have ht : (lineagePrefix f n).take k = lineagePrefix f k := by
      simpa only [length_lineagePrefix] using
        (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f hkn)).symm
    have hi := hf k
    change (State.stateAt ((),lineagePrefix f k) x).any Sum.isRight = true at hi
    simpa only [ht] using hi

private theorem ordinary_count_mean_le {ι E : Type*} [Countable ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (x d : ℝ) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ h m, F (h,m) ≤ G h) :
    (∫⁻ t, State.markedPathCount d (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F t ∂State.treeKernel (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ) (some x)) ≤
      ∫⁻ field, BranchingRandomWalk.Spine.pathGeneration φ n G x field ∂offspringFieldLaw μ := by
  have hle (t : List ι → Option ℝ) : State.markedPathCount d (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F t ≤
      State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n (fun p => G p.1) t := by
    unfold State.markedPathCount
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs
    · apply hFG
    · exact le_rfl
  have hc : Measurable (State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n
      (fun p => G p.1)) :=
    (State.markedPathCount_measurable d _ (fun _ => measurable_const) n
      (hG.comp measurable_fst)).mono (State.treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree (fun (y : ℝ) (e : E) => y + φ e) x :
      StepField ι E → List ι → Option ℝ) :=
    (stateTree_measurable (fun (y : ℝ) (e : E) => y + φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ t, State.markedPathCount d (fun _ : Step ι ℝ × ι => ()) n
        (fun p => G p.1) t ∂State.treeKernel (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ) (some x) := lintegral_mono hle
    _ = _ := by
      rw [← BranchingRandomWalk.Spine.Additive.map_stateTree_law φ μ x,lintegral_map hc ht]
      apply lintegral_congr
      intro field
      exact BranchingRandomWalk.Spine.Additive.markedPathCount_statePayoff φ x d (fun _ => ()) n G field
/-- The original-law continuation count can be conditioned with the actual
full-spine corridor/cutoff indicator, with no assumed measurability of it. -/
theorem immigration_count_on_spinalCorridor_condLExp {ι E : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (B : BranchingProcess.Spine.LocalBias ℝ ι) (hB : B.IsAdmissible (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Unit ι) (d : ℝ) (n horizon : ℕ)
    (lower upper : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (q : ℝ≥0∞ → ℝ≥0∞) (hq : Measurable q)
:
    let Q := BranchingRandomWalk.Spine.Additive.offspringKernel φ μ
    let hL := BranchingProcess.Spine.LocalBias.isOptionalLine_normalEntranceLine (Root := Unit) B
    let := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    (State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial)⁻[
      {x | u ∈ BranchingProcess.Spine.LocalBias.normalEntranceLine B x}.indicator (fun x =>
        (spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1) x * q (State.markedPathCount d (BranchingRandomWalk.relativeSpinalWeight (ι := ι)
          realPotential) n F (fun v =>
            (State.descendantTree u x v).map (Sum.elim id Subtype.val)))) | hL.measurableSpace]
      =ᵐ[State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial]
      {x | u ∈ BranchingProcess.Spine.LocalBias.normalEntranceLine B x}.indicator (fun x =>
        ∫⁻ t, (spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1) x * q (State.markedPathCount d
          (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F t)
          ∂State.treeKernel Q ((State.stateAt u x).bind (Sum.elim some (fun _ => none)))) := by
  exact MarkedCountLaw.immigration_count_condLExp φ μ B hB initial u d n hF q hq
    ((spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1))
    (measurable_const.indicator (measurableSet_spinalCorridorEvent B horizon lower upper R))

/-- The actual full-spine event can multiply the ordinary-subtree first-moment
upper bound. The original raw offspring law appears on the right; no cross
moment or reproductive-tail equivalence is used. -/
theorem immigration_count_on_spinalCorridor_condLExp_le {ι E : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (B : Spine.LocalBias ℝ ι)
    (hB : B.IsAdmissible (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (u : RootIndexed.TreeNode Unit ι) (d : ℝ) (n horizon : ℕ)
    (lower upper : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ h m, F (h,m) ≤ G h) :
    let Q := BranchingRandomWalk.Spine.Additive.offspringKernel φ μ
    let hL := Spine.LocalBias.isOptionalLine_normalEntranceLine (Root := Unit) B
    let := Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ x ∂State.generationPathLaw (Spine.LocalBias.reproductionKernel Q B) initial,
      (State.generationPathLaw (Spine.LocalBias.reproductionKernel Q B) initial)⁻[
        {x | u ∈ Spine.LocalBias.normalEntranceLine B x}.indicator (fun x =>
          (spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1) x *
          State.markedPathCount d (BranchingRandomWalk.relativeSpinalWeight (ι := ι)
            realPotential) n F (fun v =>
              (State.descendantTree u x v).map (Sum.elim id Subtype.val))) |
            hL.measurableSpace] x ≤
      {x | u ∈ Spine.LocalBias.normalEntranceLine B x}.indicator (fun x =>
        (spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1) x *
          ((State.stateAt u x).bind (Sum.elim some (fun _ => none))).elim 0 (fun y =>
            ∫⁻ field, BranchingRandomWalk.Spine.pathGeneration φ n G y field
              ∂offspringFieldLaw μ)) x := by
  have hi := immigration_count_on_spinalCorridor_condLExp φ μ B hB initial u d n horizon
    lower upper R hF id measurable_id
  simp only [id_eq] at hi
  have hcount : Measurable (State.markedPathCount d
      (BranchingRandomWalk.relativeSpinalWeight (ι := ι) realPotential) n F) :=
    (State.markedPathCount_measurable d _
      (BranchingRandomWalk.relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
      (State.treeFiltration.le n) le_rfl
  filter_upwards [hi] with x hx
  rw [hx]
  by_cases hu : u ∈ Spine.LocalBias.normalEntranceLine B x
  · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ Spine.LocalBias.normalEntranceLine B x}
      from hu)]
    obtain ⟨s,⟨y,rfl⟩,hs⟩ := State.mem_firstEntranceLine_state hu
    rw [hs]
    change (∫⁻ t, (spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1) x *
      State.markedPathCount d (BranchingRandomWalk.relativeSpinalWeight (ι := ι)
        realPotential) n F t
      ∂State.treeKernel (BranchingRandomWalk.Spine.Additive.offspringKernel φ μ) (some y)) ≤
      (spinalCorridorEvent B horizon lower upper R).indicator (fun _ => 1) x *
        ∫⁻ field, BranchingRandomWalk.Spine.pathGeneration φ n G y field ∂offspringFieldLaw μ
    rw [lintegral_const_mul _ hcount]
    exact mul_le_mul' le_rfl (ordinary_count_mean_le φ μ y d n F hG hFG)
  · simp only [Set.indicator_of_notMem
      (show x ∉ {x | u ∈ Spine.LocalBias.normalEntranceLine B x} from hu),le_refl]

/-- The source count split is independently recovered from general cut
reindexing, retaining the spine endpoint and every first-normal descendant sum.
The payoff may be infinite, but is zero off the present generation-n population. -/
theorem spinal_count_decomposition {α : Type*} (B : Spine.LocalBias ℝ α)
    (t : List α → Option (ℝ ⊕ B.domain)) (f : ℕ → α)
    (hcarrier : Spine.distinguishedNodes t = Set.range (lineagePrefix f))
    (n : ℕ) (g : List α → ℝ≥0∞)
    (hsupport : ∀ u, g u ≠ 0 → survive t u)
    (hgen : ∀ u, g u ≠ 0 → u.length = n) :
    (∑' u, g u) = g (lineagePrefix f n) +
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)},
        ∑' v : List α, g (u.1.2 ++ v) := by
  let C := RootIndexed.Line.firstEntrance
    {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  have hC := RootIndexed.Line.isLine_firstEntrance
    {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  have he := hC.tsum_eq_descendants_add_avoiding (fun w => g w.2)
  change (∑' w : Unit × List α, g w.2) = _ at he
  rw [tsum_prod (f := fun (_ : Unit) (u : List α) => g u)] at he
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at he
  have hav : (∑' w : Unit × List α,
      if w ∉ RootIndexed.Line.descendantClosure C then g w.2 else 0) =
      g (lineagePrefix f n) := by
    rw [tsum_prod (f := fun (r : Unit) (u : List α) =>
      if (r,u) ∉ RootIndexed.Line.descendantClosure C then g u else 0)]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rw [tsum_eq_single (lineagePrefix f n)]
    · apply ite_eq_left
      dsimp only [C]
      rw [RootIndexed.Line.descendantClosure_firstEntrance]
      rintro ⟨v, ⟨s, hs⟩, _, hp⟩
      have hle : v.2.length ≤ n := by simpa using hp.length_le
      have hv : v.2 = lineagePrefix f v.2.length := by
        have ht : (lineagePrefix f n).take v.2.length = lineagePrefix f v.2.length := by
          simpa only [length_lineagePrefix] using
            (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f hle)).symm
        exact (List.prefix_iff_eq_take.mp hp).trans ht
      have hi : v.2 ∈ Spine.distinguishedNodes t := by rw [hcarrier]; exact ⟨_,hv.symm⟩
      simp [Spine.distinguishedNodes,hs] at hi
    · intro u hu
      by_cases hg : g u = 0
      · simp [hg]
      apply ite_eq_right
      intro hnot
      obtain ⟨a,ha⟩ := hsupport u hg
      cases a with
      | inl s =>
        apply hnot
        dsimp only [C]
        rw [RootIndexed.Line.descendantClosure_firstEntrance]
        exact ⟨((),u),⟨s,ha⟩,rfl,List.prefix_refl _⟩
      | inr v =>
        have hi : u ∈ Spine.distinguishedNodes t := by simp [Spine.distinguishedNodes,ha]
        rw [hcarrier] at hi
        obtain ⟨k,hk⟩ := hi
        have hkn : k = n := by
          have hh := congrArg List.length hk
          simpa only [length_lineagePrefix,hgen u hg] using hh
        exact hu (hkn ▸ hk.symm)
  rw [hav] at he
  exact he.trans (add_comm _ _)
#print axioms spinalCorridorCondition_sibling_iff
#print axioms spinalCorridorCondition
#print axioms spinalCorridorEvent
#print axioms measurableSet_spinalCorridorEvent
#print axioms spinal_count_decomposition
#print axioms immigration_count_on_spinalCorridor_condLExp_le
#print axioms immigration_count_on_spinalCorridor_condLExp
#print axioms spinalCorridorEvent_iff_on_ray
end BranchingProcessTest.Mallein2018Stable.SpinalEvent

