/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import BranchProc.Probability.BranchingProcess.State.Support
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Immigration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.ManyToOne
public import BranchProc.Combinatorics.UlamHarris.Line.RayBoundary
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.PathCount
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.StateKernel
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.PathLaw
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.Weight
public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.MeasureTheory.Moments.PaleyZygmund
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.Spinal
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked.Immigration
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked

/-!
# Marked-corridor second moments and survival probability ratios

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.ae_mrcaSum_eq_normalRootSum`:
  identification of actual sibling descendants with ordinary immigration roots.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.descendantIntegral_le_originalTubeMean`:
  the conditional original-law suffix mean bound.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.descendantIntegral_le_uniformTubeProbability`:
  the numerical suffix probability bound.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.normalDescendantIntegral_le_uniformTubeBounds`:
  the complete integrated actual MRCA descendant bound.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.markedCount_secondMoment_le_uniformTubeBounds`:
  the finite split-generation second-moment estimate.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.markedCount_probability_ratio_of_exponentialTubeBounds`:
  an explicit positive finite denominator and Cauchy–Schwarz ratio.

For any countable offspring alphabet, a probability offspring law with
E Σ exp(−φ(e_i)) = 1, a measurable payoff 0≤F≤1 supported in [L_j,V_j],
and relative-family score at most log(1+exp R),
E[C²] ≤ exp(V_n) P_hat(A)(1+Σ_(k<n) exp(V_n−L_(k+1)+R) q_(k+1)).
Here q bounds the actual unmarked suffix probabilities. Exponential envelopes
give an explicit positive finite denominator S and (E C)²/S ≤ P(C≠0).
The actual marked count, general MRCA theorem and original-subtree conditional
law are reused. Neither a second-moment bound nor its finiteness is assumed.
A default spine slot is chosen from normalization, rather than supplied.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, pp.10–11, in the reflected exp(−position) convention.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable (defaultChild : ι)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem descendant_count_le_suffix_count (n : ℕ) (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hunit : ∀ p, F p ≤ 1) (lower upper : ℕ → ℝ)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), lower j ≤ p.1 j ∧ p.1 j ≤ upper j)
    (u : List ι) (hu : u.length ≤ n) (t : List ι → Option ℝ) :
    (∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u ++ v) t) ≤
      State.markedPathCount 0 (fun _ : Step ι ℝ × ι => ()) (n-u.length)
        (fun p => if ∀ j : Fin (n-u.length+1),
          lower (u.length+j) ≤ p.1 j ∧ p.1 j ≤ upper (u.length+j) then 1 else 0)
        (fun v => t (u ++ v)) := by
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ k, Fin k → ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u ++ List.ofFn p.2) t) ≤ _
  rw [tsum_sigma',tsum_eq_single (n-u.length)]
  · unfold State.markedPathCount
    apply tsum_le_tsum
    intro z
    dsimp only
    by_cases ht : State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u ++ List.ofFn z) t = 0
    · rw [ht]
      exact zero_le
    · have hcond : (u ++ List.ofFn z).length = n ∧ survive t (u ++ List.ofFn z) := by
        by_contra h
        exact ht (by rw [State.markedPathPayoff,ite_eq_right h])
      have hs : survive (fun v => t (u ++ v)) (List.ofFn z) := hcond.2
      rw [ite_eq_left hs]
      have hf : F (State.ancestralHistory 0 n (u ++ List.ofFn z) t,
          fun j : Fin n => relativeSpinalWeight realPotential
            ((fun i => t ((u ++ List.ofFn z).take j ++ [i])), (u ++ List.ofFn z).getD j defaultChild)) ≠ 0 := by
        simpa only [State.markedPathPayoff,ite_eq_left hcond] using ht
      have hp := hpath _ hf
      have hgood : ∀ j : Fin (n-u.length+1),
          lower (u.length+j) ≤ State.ancestralHistory 0 (n-u.length) (List.ofFn z)
            (fun v => t (u ++ v)) j ∧
          State.ancestralHistory 0 (n-u.length) (List.ofFn z)
            (fun v => t (u ++ v)) j ≤ upper (u.length+j) := by
        intro j
        have hj : u.length + j < n+1 := by omega
        have h := hp ⟨u.length+j,hj⟩
        have he : (u ++ List.ofFn z).take (u.length+j) = u ++ (List.ofFn z).take j := by
          rw [List.take_append,List.take_of_length_le (by omega)]
          simp
        simpa only [State.ancestralHistory,he] using h
      rw [ite_eq_left hgood,State.markedPathPayoff,ite_eq_left hcond]
      exact hunit _
  · intro k hk
    apply _root_.tsum_eq_zero_iff.mpr
    intro z
    have hh : (u ++ List.ofFn z).length ≠ n := by simp; omega
    rw [State.markedPathPayoff,ite_eq_right (fun h => hh h.1)]

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The actual MRCA descendant sum is the same first-normal-root sum used
by the ordinary conditional subtree law. Present ancestors are explicit here;
the canonical tree law supplies them almost surely without a moment condition. -/
private theorem mrcaSum_eq_normalRootSum
    (B : BranchingProcess.Spine.LocalBias ℝ ι)
    (t : List ι → Option (ℝ ⊕ B.domain)) (f : ℕ → ι)
    (hcarrier : distinguishedNodes t = Set.range (lineagePrefix f))
    (hprefix : ∀ u v : List ι, survive t (u ++ v) → survive t u)
    (n : ℕ) (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    let g (u : List ι) := ∑' v : List ι,
      if (u ++ v).length = n ∧ survive (fun w => (t w).map (Sum.elim id Subtype.val)) (u ++ v) then
        F (State.ancestralHistory 0 n (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)),
          fun j : Fin n => relativeSpinalWeight realPotential
            ((fun i => (t ((u ++ v).take j ++ [i])).map (Sum.elim id Subtype.val)),
              (u ++ v).getD j defaultChild)) else 0
    (∑ k ∈ Finset.range n, ∑' i : ι,
      if i ≠ f k then g (lineagePrefix f k ++ [i]) else 0) =
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, g u.1.2 := by
  dsimp only
  let erase (w : List ι) := (t w).map (Sum.elim id Subtype.val)
  let g (u : List ι) := ∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u ++ v) erase
  have hw (u : List ι) (hu : g u ≠ 0) :
      ∃ v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u ++ v) erase ≠ 0 := by
    by_contra h
    apply hu
    exact tsum_eq_zero_iff.mpr (fun v => by simpa using not_exists.mp h v)
  have hterm (u v : List ι) (hv : State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u ++ v) erase ≠ 0) :
      (u ++ v).length = n ∧ survive t (u ++ v) := by
    have hh : (u ++ v).length = n ∧ survive erase (u ++ v) := by
      by_contra h
      exact hv (by rw [State.markedPathPayoff,ite_eq_right h])
    refine ⟨hh.1,?_⟩
    rw [survive_iff_ne_none] at hh ⊢
    intro hnone
    exact hh.2 (by simp [erase,hnone])
  have hs (u : List ι) (hu : g u ≠ 0) (k : ℕ) : survive t (u.take k) := by
    obtain ⟨v,hv⟩ := hw u hu
    have h := hterm u v hv
    have h' := hprefix u v h.2
    have he : u.take k ++ u.drop k = u := List.take_append_drop k u
    exact hprefix (u.take k) (u.drop k) (he.symm ▸ h')
  have hd (u : List ι) (hu : g u ≠ 0) : u.length ≤ n := by
    obtain ⟨v,hv⟩ := hw u hu
    have h := (hterm u v hv).1
    simp only [List.length_append] at h
    omega
  have h := tsum_normalEntrance_eq_spineSiblings t f hcarrier n g hs hd
  simpa only [g,State.markedPathPayoff,erase] using h.symm

/-- On the actual biased additive tree, no extra ancestral-support premise is
needed: the canonical reproduction law and its unique spine give the exact
MRCA/first-normal-root identification almost surely. -/
theorem ae_mrcaSum_eq_normalRootSum
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (n : ℕ)
    (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    let Q := offspringKernel φ μ
    let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
    let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hboundary y)
    let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
    ∀ᵐ t ∂BranchingProcess.Spine.LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      let g (u : List ι) := ∑' v : List ι,
        if (u ++ v).length = n ∧ survive (fun w => (t w).map (Sum.elim id Subtype.val)) (u ++ v) then
          F (State.ancestralHistory 0 n (u ++ v) (fun w => (t w).map (Sum.elim id Subtype.val)),
            fun j : Fin n => relativeSpinalWeight realPotential
              ((fun i => (t ((u ++ v).take j ++ [i])).map (Sum.elim id Subtype.val)),
                (u ++ v).getD j defaultChild)) else 0
      (∑ k ∈ Finset.range n, ∑' i : ι,
        if i ≠ spineRay defaultChild t k then g (List.ofFn (spinePrefix defaultChild t k) ++ [i]) else 0) =
        ∑' u : RootIndexed.Line.firstEntrance
          {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, g u.1.2 := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight
  let hB := BranchingProcess.Spine.LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hboundary y)
  let s : B.domain := ⟨0, weight_ne_zero 0, weight_ne_top 0⟩
  let := reproductionKernel_isMarkovKernel Q B hB
  filter_upwards [State.ae_treeKernel_survive_prefix (reproductionKernel Q B)
    (some (Sum.inr s)), ae_treeKernel_spineRay Q B hB s defaultChild] with t ht hf
  obtain ⟨hray,hcarrier⟩ := hf
  have hp (k : ℕ) : List.ofFn (spinePrefix defaultChild t k) = lineagePrefix (spineRay defaultChild t) k :=
    spinePrefix_eq_of_isRay defaultChild t (spineRay defaultChild t) hray hcarrier k
  simp_rw [hp]
  exact mrcaSum_eq_normalRootSum defaultChild B t (spineRay defaultChild t) hcarrier ht n F

/-- The actual source descendant count under its full ancestral constraints is
controlled by the ordinary-law suffix tube mean at a first normal root.
This is Mallein v2 Lemma 3.4, p.11, the conditional Λ(u) estimate, integrated
against the already observable full-spine event. -/
theorem descendantIntegral_le_originalTubeMean
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (B : BranchingProcess.Spine.LocalBias ℝ ι)
    (hB : B.IsAdmissible (offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (n : ℕ) (lower upper : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), lower j ≤ p.1 j ∧ p.1 j ≤ upper j)
    (u : RootIndexed.TreeNode Unit ι) (hu : u.2.length ≤ n) :
    let Q := offspringKernel φ μ
    let := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    let P := State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial
    let G (h : Fin (n-u.2.length+1) → ℝ) : ℝ≥0∞ :=
      if ∀ j : Fin (n-u.2.length+1), lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j) then 1 else 0
    let g (v : List ι) (t : List ι → Option ℝ) :=
      if v.length = n ∧ survive t v then
        F (State.ancestralHistory 0 n v t, fun j : Fin n =>
          relativeSpinalWeight realPotential ((fun i => t (v.take j ++ [i])),v.getD j defaultChild)) else 0
    (∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalCorridor.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ∑' v : List ι, g (u.2 ++ v)
          (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) x ∂P) ≤
    ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalCorridor.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ((State.stateAt u x).bind (Sum.elim some (fun _ => none))).elim 0 (fun y =>
          ∫⁻ field, BranchingRandomWalk.Spine.pathGeneration φ (n-u.2.length) G y field
            ∂offspringFieldLaw μ)) x ∂P := by
  dsimp only
  let Q := offspringKernel φ μ
  let := reproductionKernel_isMarkovKernel Q B hB
  let P := State.generationPathLaw (reproductionKernel Q B) initial
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  let G (h : Fin (n-u.2.length+1) → ℝ) : ℝ≥0∞ :=
    if ∀ j : Fin (n-u.2.length+1), lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j) then 1 else 0
  have hG : Measurable G := by
    apply Measurable.ite
    · convert MeasurableSet.iInter (fun j : Fin (n-u.2.length+1) =>
        (measurableSet_le (measurable_const (a := lower (u.2.length+j)))
          (measurable_pi_apply j)).inter
        (measurableSet_le (measurable_pi_apply j)
          (measurable_const (a := upper (u.2.length+j))))) using 1
      ext h
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
    · exact measurable_const
    · exact measurable_const
  let W := fun x => {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
    (SpinalCorridor.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
      State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        (n-u.2.length) (fun p => G p.1) (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val))) x
  have hi := SpinalCorridor.immigration_count_on_spinalCorridor_condLExp_le
    φ μ B hB initial u 0 (n-u.2.length) n lower upper R
    (hG.comp measurable_fst) hG (fun _ _ => le_rfl)
  calc
    _ ≤ ∫⁻ x, W x ∂P := by
      apply lintegral_mono
      intro x
      by_cases hx : u ∈ normalEntranceLine B x
      · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hx)]
        dsimp only [W]
        rw [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hx)]
        apply mul_le_mul' le_rfl
        have hd := descendant_count_le_suffix_count defaultChild n F hunit lower upper hpath u.2 hu
          (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))
        exact hd
      · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ normalEntranceLine B x} from hx)]
        simp [W,hx]
    _ = ∫⁻ x, P⁻[W | hL.measurableSpace] x ∂P :=
      (lintegral_condLExp hL.measurableSpace_le P W).symm
    _ ≤ _ := lintegral_mono_ae hi

/-- The fixed normal-root Λ(u) integral has the source's numerical suffix
probability factor. The full-spine event remains inside the same integral;
no independence between this event and the offspring family is used. -/
theorem descendantIntegral_le_uniformTubeProbability
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (B : BranchingProcess.Spine.LocalBias ℝ ι)
    (hB : B.IsAdmissible (offspringKernel φ μ))
    (initial : Measure (Unit → Option (ℝ ⊕ B.domain))) [IsProbabilityMeasure initial]
    (n : ℕ) (lower upper : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), lower j ≤ p.1 j ∧ p.1 j ≤ upper j)
    (u : RootIndexed.TreeNode Unit ι) (hu : u.2.length ≤ n)
    (q : ℝ≥0∞)
    (hprob : ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-u.2.length+1),
        lower (u.2.length+j) ≤ ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ≤ upper (u.2.length+j)} ≤ q) :
    let Q := offspringKernel φ μ
    let := BranchingProcess.Spine.LocalBias.reproductionKernel_isMarkovKernel Q B hB
    let P := State.generationPathLaw (BranchingProcess.Spine.LocalBias.reproductionKernel Q B) initial
    let g (v : List ι) (t : List ι → Option ℝ) :=
      if v.length = n ∧ survive t v then
        F (State.ancestralHistory 0 n v t, fun j : Fin n =>
          relativeSpinalWeight realPotential ((fun i => t (v.take j ++ [i])),v.getD j defaultChild)) else 0
    (∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalCorridor.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ∑' v : List ι, g (u.2 ++ v)
          (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) x ∂P) ≤
    ∫⁻ x, {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
      (SpinalCorridor.spinalCorridorEvent B n lower upper R).indicator (fun _ => 1) x *
        ((State.stateAt u x).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (upper n-y)) * q)) x ∂P := by
  dsimp only
  have hi := descendantIntegral_le_originalTubeMean defaultChild φ μ B hB initial n lower upper R
    hunit hpath u hu
  dsimp only at hi
  apply hi.trans
  apply lintegral_mono
  intro x
  by_cases hx : u ∈ normalEntranceLine B x
  · simp only [Set.indicator_of_mem (show x ∈ {x | u ∈ normalEntranceLine B x} from hx)]
    apply mul_le_mul' le_rfl
    cases he : ((State.stateAt u x).bind (Sum.elim some (fun _ => none))) with
    | none => simp only [Option.elim_none,le_refl]
    | some y =>
      simp only [Option.elim_some]
      let C : Set (Fin (n-u.2.length+1) → ℝ) :=
        {h | ∀ j : Fin (n-u.2.length+1), lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j)}
      have hC : MeasurableSet C := by
        convert MeasurableSet.iInter (fun j : Fin (n-u.2.length+1) =>
          (measurableSet_le (measurable_const (a := lower (u.2.length+j)))
            (measurable_pi_apply j)).inter
          (measurableSet_le (measurable_pi_apply j)
            (measurable_const (a := upper (u.2.length+j))))) using 1
        ext h
        simp only [C,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
      have ht : ∀ h ∈ C, h ⟨n-u.2.length,Nat.lt_succ_self _⟩ ≤ upper n := by
        intro h hh
        have hlast := (hh ⟨n-u.2.length,Nat.lt_succ_self _⟩).2
        have hhindex : u.2.length+(n-u.2.length) = n := by omega
        simpa only [hhindex] using hlast
      have hm := BranchingRandomWalk.Spine.lintegral_pathGeneration_le_exp_mul_spineProbability φ μ hboundary
        (n-u.2.length) y (upper n) C hC ht
      have hG : C.indicator (fun _ => (1 : ℝ≥0∞)) =
          fun h => if ∀ j : Fin (n-u.2.length+1),
            lower (u.2.length+j) ≤ h j ∧ h j ≤ upper (u.2.length+j) then 1 else 0 := by
        funext h
        simp only [Set.indicator,C,Set.mem_ofPred_eq]
      rw [hG] at hm
      exact hm.trans (mul_le_mul' le_rfl (hprob y))
  · simp only [Set.indicator_of_notMem (show x ∉ {x | u ∈ normalEntranceLine B x} from hx),le_refl]

private def generations (B : LocalBias ℝ ι) (t : List ι → Option (ℝ ⊕ B.domain)) :=
  fun (n : ℕ) (p : Unit × (Fin n → ι)) => t (List.ofFn p.2)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem stateAt_generations (B : LocalBias ℝ ι)
    (t : List ι → Option (ℝ ⊕ B.domain)) (u : RootIndexed.TreeNode Unit ι) :
    State.stateAt u (generations B t) = t u.2 := by
  rcases u with ⟨r,u⟩
  cases r
  simp [State.stateAt,generations]

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem lintegral_generations {S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step ι S)) [IsMarkovKernel K] (initial : Option S)
    (f : (Π n : ℕ, (Unit × (Fin n → ι)) → Option S) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂State.generationPathLaw K (Measure.dirac (fun _ : Unit => initial))) =
      ∫⁻ t, f (fun n (p : Unit × (Fin n → ι)) => t (List.ofFn p.2))
        ∂State.treeKernel K initial := by
  rw [← State.pathKernel_eq_generationPathLaw,← State.treeKernel_generations K initial]
  exact lintegral_map hf (by fun_prop)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem measurable_normalFactor (B : LocalBias ℝ ι) (U : ℝ) (q : ℝ≥0∞) :
    Measurable (fun o : Option (ℝ ⊕ B.domain) =>
      (o.bind (Sum.elim some (fun _ => none))).elim 0 (fun y => ENNReal.ofReal (Real.exp (U-y))*q)) := by
  have h : Measurable (fun o : Option (ℝ ⊕ B.domain) =>
      o.elim (0 : ℝ≥0∞) (Sum.elim (fun y => ENNReal.ofReal (Real.exp (U-y))*q) (fun _ => 0))) :=
    measurable_option_elim _ ((show Measurable
      (fun y : ℝ => ENNReal.ofReal (Real.exp (U-y))*q) from by fun_prop).sumElim measurable_const)
  convert h using 1
  funext o
  cases o with
  | none => rfl
  | some x => cases x <;> rfl

private theorem tree_descendant_integral_bound
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (B : LocalBias ℝ ι)
    (hB : B.IsAdmissible (offspringKernel φ μ)) (initial : Option (ℝ ⊕ B.domain))
    (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (u : RootIndexed.TreeNode Unit ι) (hu : u.2.length ≤ n) (q : ℝ≥0∞)
    (hprob : ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-u.2.length+1),
        L (u.2.length+j) ≤ ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-u.2.length) y increment j ≤ V (u.2.length+j)} ≤ q) :
    let P := LocalBias.treeKernel (offspringKernel φ μ) B hB initial
    (∫⁻ t, {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      (SpinalCorridor.spinalCorridorEvent B n L V R).indicator (fun _ => 1) (generations B t) *
        ∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u.2 ++ v) (fun w => (t w).map (Sum.elim id Subtype.val))) t ∂P) ≤
    ∫⁻ t, {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      (SpinalCorridor.spinalCorridorEvent B n L V R).indicator (fun _ => 1) (generations B t) *
        ((t u.2).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (V n-y))*q)) t ∂P := by
  let Q := offspringKernel φ μ
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Unit) B
  let A := SpinalCorridor.spinalCorridorEvent B n L V R
  let f := fun x : Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ B.domain) =>
    {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
    A.indicator (fun _ => 1) x * ∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u.2++v)
      (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) x
  let g := fun x : Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ B.domain) =>
    {x | u ∈ normalEntranceLine B x}.indicator (fun x =>
    A.indicator (fun _ => 1) x * ((State.stateAt u x).bind
      (Sum.elim some (fun _ => none))).elim 0 (fun y => ENNReal.ofReal (Real.exp (V n-y))*q)) x
  have hA : MeasurableSet A := (SpinalCorridor.measurableSet_spinalCorridorEvent B n L V R).1
  have hmem : MeasurableSet {x | u ∈ normalEntranceLine B x} := hL.toIsRandomLine.measurableSet_mem u
  have he : Measurable (fun x : Π k : ℕ, (Unit × (Fin k → ι)) → Option (ℝ ⊕ B.domain) =>
      fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val)) := by
    apply measurable_pi_iff.mpr
    intro w
    exact (measurable_option_map (measurable_id.sumElim measurable_subtype_coe)).comp
      (by fun_prop [State.stateAt])
  have hcount : Measurable (fun x => ∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u.2++v)
      (fun w => (State.stateAt (u.1,w) x).map (Sum.elim id Subtype.val))) :=
    Measurable.tsum (fun v => ((State.markedPathPayoff_measurable defaultChild 0 (relativeSpinalWeight realPotential)
      (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF (u.2++v)).mono
      (State.treeFiltration.le _) le_rfl).comp he)
  have hf : Measurable f := ((measurable_const.indicator hA).mul hcount).indicator hmem
  have hg : Measurable g := ((measurable_const.indicator hA).mul
    ((measurable_normalFactor B (V n) q).comp (by fun_prop [State.stateAt]))).indicator hmem
  have h := descendantIntegral_le_uniformTubeProbability defaultChild φ μ hb B hB
    (Measure.dirac (fun _ : Unit => initial)) n L V R hunit hpath u hu q hprob
  change (∫⁻ x, f x ∂State.generationPathLaw (reproductionKernel Q B)
    (Measure.dirac (fun _ : Unit => initial))) ≤ ∫⁻ x, g x ∂State.generationPathLaw (reproductionKernel Q B)
    (Measure.dirac (fun _ : Unit => initial)) at h
  rw [lintegral_generations _ _ f hf,lintegral_generations _ _ g hg] at h
  have hfunc_f : (fun t => f (generations B t)) =
      (fun t => {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
        A.indicator (fun _ => 1) (generations B t) * ∑' v : List ι,
          State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u.2++v) (fun w => (t w).map (Sum.elim id Subtype.val))) t) := by
    funext t
    by_cases hu' : u ∈ normalEntranceLine B (generations B t)
    · dsimp only [f]
      rw [Set.indicator_of_mem (show generations B t ∈ {x | u ∈ normalEntranceLine B x} from hu'),
        Set.indicator_of_mem (show t ∈ {t | u ∈ normalEntranceLine B (generations B t)} from hu')]
      simp only [stateAt_generations]
    · simp [f,hu']
  have hfunc_g : (fun t => g (generations B t)) =
      (fun t => {t | u ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
        A.indicator (fun _ => 1) (generations B t) * ((t u.2).bind
          (Sum.elim some (fun _ => none))).elim 0 (fun y => ENNReal.ofReal (Real.exp (V n-y))*q)) t) := by
    funext t
    by_cases hu' : u ∈ normalEntranceLine B (generations B t)
    · dsimp only [g]
      rw [Set.indicator_of_mem (show generations B t ∈ {x | u ∈ normalEntranceLine B x} from hu'),
        Set.indicator_of_mem (show t ∈ {t | u ∈ normalEntranceLine B (generations B t)} from hu')]
      simp only [stateAt_generations]
    · simp [g,hu']
  change (∫⁻ t, f (generations B t) ∂State.treeKernel (reproductionKernel Q B) initial) ≤
    ∫⁻ t, g (generations B t) ∂State.treeKernel (reproductionKernel Q B) initial at h
  rw [hfunc_f,hfunc_g] at h
  exact h

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem normalLine_generations (B : LocalBias ℝ ι)
    (t : List ι → Option (ℝ ⊕ B.domain)) :
    normalEntranceLine B (generations B t) = RootIndexed.Line.firstEntrance
      {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)} := by
  dsimp only [normalEntranceLine,State.firstEntranceLine]
  congr 1
  ext ⟨r,u⟩
  cases r
  simp only [Set.mem_ofPred_eq,Set.mem_range,stateAt_generations]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,hy⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨Sum.inl y,⟨y,rfl⟩,hy⟩

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem tsum_root_membership (L : Set (Unit × List ι)) (f : List ι → ℝ≥0∞) :
    (∑' u : List ι, if ((),u) ∈ L then f u else 0) = ∑' u : L, f u.1.2 := by
  symm
  rw [tsum_subtype L (fun u : Unit × List ι => f u.2)]
  change (∑' u : Unit × List ι, if u ∈ L then f u.2 else 0) = _
  rw [tsum_prod (f := fun r u => if (r,u) ∈ L then f u else 0)]
  simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton]

/-- The actual normal-descendant counts, after conditioning and transporting
all observables to the same tree law, satisfy the source's numerical root sum.
The complete spinal event contributes its probability without independence. -/
theorem normalDescendantIntegral_le_uniformTubeBounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (q : ℕ → ℝ≥0∞)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y increment j ≤ V (k+j)} ≤ q k) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ι)) => t (List.ofFn p.2)) ∈
      SpinalCorridor.spinalCorridorEvent B n L V R}
    let g (u : List ι) (t : List ι → Option ℝ) :=
      if u.length = n ∧ survive t u then F (State.ancestralHistory 0 n u t,
        fun j : Fin n => relativeSpinalWeight realPotential
          ((fun i => t (u.take j ++ [i])),u.getD j defaultChild)) else 0
    (∫⁻ t, A.indicator (fun t => ∑' u : List ι,
      if u.length ≤ n ∧ ((),u) ∈ normalEntranceLine B
          (fun (k : ℕ) (p : Unit × (Fin k → ι)) => t (List.ofFn p.2)) then
        ∑' v : List ι, g (u++v) (fun w => (t w).map (Sum.elim id Subtype.val)) else 0) t ∂P) ≤
      (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)) * q (k+1)) * P A := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R}
  let C (u : List ι) (t : List ι → Option (ℝ ⊕ B.domain)) :=
    ∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u++v) (fun w => (t w).map (Sum.elim id Subtype.val))
  let X (u : List ι) (t : List ι → Option (ℝ ⊕ B.domain)) := if u.length ≤ n then
    {t | ((),u) ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      A.indicator (fun _ => 1) t * C u t) t else 0
  let Y (u : List ι) (t : List ι → Option (ℝ ⊕ B.domain)) := if u.length ≤ n then
    {t | ((),u) ∈ normalEntranceLine B (generations B t)}.indicator (fun t =>
      A.indicator (fun _ => 1) t * ((t u).bind (Sum.elim some (fun _ => none))).elim 0
        (fun y => ENNReal.ofReal (Real.exp (V n-y))*q u.length)) t else 0
  have hgen : Measurable (generations B) := by fun_prop [generations]
  have hA : MeasurableSet A := (SpinalCorridor.measurableSet_spinalCorridorEvent B n L V R).1.preimage hgen
  have hmem (u : List ι) : MeasurableSet {t | ((),u) ∈ normalEntranceLine B (generations B t)} :=
    ((isOptionalLine_normalEntranceLine (Root := Unit) B).toIsRandomLine.measurableSet_mem ((),u)).preimage hgen
  have he : Measurable (fun t : List ι → Option (ℝ ⊕ B.domain) =>
      fun w => (t w).map (Sum.elim id Subtype.val)) :=
    Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hC (u : List ι) : Measurable (C u) :=
    Measurable.tsum (fun v => ((State.markedPathPayoff_measurable defaultChild 0 (relativeSpinalWeight realPotential)
      (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF (u++v)).mono
      (State.treeFiltration.le _) le_rfl).comp he)
  have hX (u : List ι) : Measurable (X u) := by
    dsimp only [X]
    split_ifs
    · exact ((measurable_const.indicator hA).mul (hC u)).indicator (hmem u)
    · exact measurable_const
  have hY (u : List ι) : Measurable (Y u) := by
    dsimp only [Y]
    split_ifs
    · exact ((measurable_const.indicator hA).mul
        ((measurable_normalFactor B (V n) (q u.length)).comp (measurable_pi_apply u))).indicator (hmem u)
    · exact measurable_const
  have hXY (u : List ι) : (∫⁻ t, X u t ∂P) ≤ ∫⁻ t, Y u t ∂P := by
    by_cases hu : u.length ≤ n
    · simp only [X,Y,ite_eq_left hu]
      exact tree_descendant_integral_bound defaultChild φ μ hb B hB (some (Sum.inr s)) n L V R hF hunit hpath
        ((),u) hu (q u.length) (hprob u.length hu)
    · simp [X,Y,hu]
  have hleft (t : List ι → Option (ℝ ⊕ B.domain)) :
      A.indicator (fun t => ∑' u : List ι, if u.length ≤ n ∧
        ((),u) ∈ normalEntranceLine B (generations B t) then C u t else 0) t = ∑' u, X u t := by
    by_cases ha : t ∈ A
    · rw [Set.indicator_of_mem ha]
      apply tsum_congr
      intro u
      by_cases hu : u.length ≤ n <;>
        by_cases hm : ((),u) ∈ normalEntranceLine B (generations B t) <;>
        simp [X,hu,hm,ha]
    · simp [X,ha,Set.indicator]
  have hright (t : List ι → Option (ℝ ⊕ B.domain)) : (∑' u, Y u t) =
      A.indicator (fun t => ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)},
        if u.1.2.length ≤ n then ((t u.1.2).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (V n-y))*q u.1.2.length) else 0) t := by
    by_cases ha : t ∈ A
    · rw [Set.indicator_of_mem ha]
      let H (u : List ι) := if u.length ≤ n then
        ((t u).bind (Sum.elim some (fun _ => none))).elim 0
          (fun y => ENNReal.ofReal (Real.exp (V n-y))*q u.length) else 0
      change (∑' u, Y u t) = ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, H u.1.2
      rw [← tsum_root_membership _ H]
      apply tsum_congr
      intro u
      by_cases hu : u.length ≤ n <;>
        by_cases hm : ((),u) ∈ RootIndexed.Line.firstEntrance
          {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)} <;>
        simp [Y,H,hu,ha,normalLine_generations,hm,Set.indicator]
    · simp [Y,ha,Set.indicator]
  calc
    _ = ∫⁻ t, ∑' u, X u t ∂P := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall hleft
    _ = ∑' u, ∫⁻ t, X u t ∂P := lintegral_tsum (fun u => (hX u).aemeasurable)
    _ ≤ ∑' u, ∫⁻ t, Y u t ∂P := tsum_le_tsum hXY
    _ = ∫⁻ t, ∑' u, Y u t ∂P := (lintegral_tsum (fun u => (hY u).aemeasurable)).symm
    _ = _ := lintegral_congr_ae (Filter.Eventually.of_forall hright)
    _ ≤ _ := ImmigrationIntegral.normalRoot_expWeightIntegral_le defaultChild φ μ hb n L V R q

private theorem ae_spinal_term_le_corridor
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R)) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    ∀ᵐ t ∂LocalBias.treeKernel Q B hB (some (Sum.inr s)),
      State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (List.ofFn (spinePrefix defaultChild t n)) (fun w => (t w).map (Sum.elim id Subtype.val)) ≤
      {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R}.indicator (fun _ => 1) t := by
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  filter_upwards [ae_treeKernel_spineRay Q B hB s defaultChild] with t hr
  let u := List.ofFn (spinePrefix defaultChild t n)
  let erase := fun w => (t w).map (Sum.elim id Subtype.val)
  by_cases hz : State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F u erase = 0
  · rw [show State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (List.ofFn (spinePrefix defaultChild t n)) erase = 0 from hz]
    exact zero_le
  have hcond : u.length = n ∧ survive erase u := by
    by_contra h
    exact hz (by rw [State.markedPathPayoff,ite_eq_right h])
  let p := (State.ancestralHistory 0 n u erase, fun j : Fin n => relativeSpinalWeight realPotential
    ((fun i => erase (u.take j ++ [i])),u.getD j defaultChild))
  have hf : F p ≠ 0 := by simpa only [State.markedPathPayoff,ite_eq_left hcond,p] using hz
  have hp := hpath p hf
  have hm := hmark p hf
  have hA : generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R := by
    refine ⟨u,hcond.1,?_,?_⟩
    · intro j
      have hj : (j : ℕ) ≤ n := by have h := j.isLt; omega
      have he : u.take j = lineagePrefix (spineRay defaultChild t) j := by
        have hu : u = lineagePrefix (spineRay defaultChild t) n :=
          spinePrefix_eq_of_isRay defaultChild t _ hr.1 hr.2 n
        exact (congrArg (fun w : List ι => w.take (j : ℕ)) hu).trans (by
          simpa only [length_lineagePrefix] using
            (List.prefix_iff_eq_take.mp (lineagePrefix_prefix (spineRay defaultChild t) hj)).symm)
      rw [stateAt_generations,he]
      exact hr.1 j
    · constructor
      · intro j
        have hj : j.val < n+1 := by have h := j.isLt; omega
        have h := hp ⟨j,hj⟩
        simpa only [p,State.ancestralHistory,stateAt_generations,erase] using h
      · intro j
        have hj : j.val < n := by have h := j.isLt; omega
        have h := hm ⟨j,hj⟩
        have hfamily : Step.map (ι := ι) (Sum.elim id Subtype.val)
            (State.offspringStates ((),u.take j) (generations B t)) = (fun i => erase (u.take j ++ [i])) := by
          funext i
          rw [Step.map_apply]
          simp only [State.offspringStates,stateAt_generations,erase]
          rfl
        have hget : u.getD j defaultChild = u.get j := by simp
        rw [hfamily]
        simpa only [p,hget] using h
  rw [Set.indicator_of_mem (show t ∈ {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R} from hA)]
  change State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F u erase ≤ 1
  rw [State.markedPathPayoff,ite_eq_left hcond]
  exact hunit p

/-- Mallein's finite numerical second-moment bound for the actual marked
count. Both the whole spinal event probability and every suffix factor remain
visible; no second moment of the raw offspring family is assumed. -/
theorem markedCount_secondMoment_le_uniformTubeBounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R))
    (q : ℕ → ℝ≥0∞)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y increment j ≤ V (k+j)} ≤ q k) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
    let A := {t | (fun (k : ℕ) (p : Unit × (Fin k → ι)) => t (List.ofFn p.2)) ∈
      SpinalCorridor.spinalCorridorEvent B n L V R}
    (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t)^2
      ∂State.treeKernel Q (some 0)) ≤ ENNReal.ofReal (Real.exp (V n)) *
      ((1+∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*q (k+1))*P A) := by
  obtain ⟨defaultChild⟩ := hb.nonempty φ μ
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R}
  let erase (t : List ι → Option (ℝ ⊕ B.domain)) := fun w => (t w).map (Sum.elim id Subtype.val)
  let G (t : List ι → Option (ℝ ⊕ B.domain)) := State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (List.ofFn (spinePrefix defaultChild t n)) (erase t)
  let H (k : ℕ) (t : List ι → Option (ℝ ⊕ B.domain)) :=
    ∑' i : ι, if i ≠ spineRay defaultChild t k then ∑' v : List ι,
      State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F ((List.ofFn (spinePrefix defaultChild t k) ++ [i])++v) (erase t) else 0
  let C (u : List ι) (t : List ι → Option (ℝ ⊕ B.domain)) := ∑' v : List ι, State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F (u++v) (erase t)
  let D := ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*q (k+1)
  let : MeasurableSpace (List ι) := ⊤
  let : MeasurableSingletonClass (List ι) := by infer_instance
  have he : Measurable erase := Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hj : Measurable (fun p : (List ι → Option ℝ) × List ι => State.markedPathPayoff defaultChild 0 (relativeSpinalWeight realPotential) n F p.2 p.1) :=
    measurable_from_prod_countable_left (fun u => (State.markedPathPayoff_measurable defaultChild 0 (relativeSpinalWeight realPotential)
      (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF u).mono
      (State.treeFiltration.le _) le_rfl)
  have hn (k : ℕ) : Measurable (fun t : List ι → Option (ℝ ⊕ B.domain) =>
      List.ofFn (spinePrefix defaultChild t k)) :=
    (measurable_of_countable List.ofFn).comp (measurable_spinePrefix defaultChild k)
  have hH (k : ℕ) : Measurable (H k) := by
    apply Measurable.tsum
    intro i
    apply Measurable.ite
    · exact (measurableSet_eq_fun measurable_const
        ((measurable_pi_apply k).comp (measurable_spineRay defaultChild))).compl
    · apply Measurable.tsum
      intro v
      exact hj.comp (he.prodMk ((measurable_of_countable
        (fun u : List ι => (u++[i])++v)).comp (hn k)))
    · exact measurable_const
  have hA : MeasurableSet A := (SpinalCorridor.measurableSet_spinalCorridorEvent B n L V R).1.preimage
    (show Measurable (generations B) from by fun_prop [generations])
  have hdom := ae_spinal_term_le_corridor defaultChild φ μ hb n L V R hunit hpath hmark
  change ∀ᵐ t ∂P, G t ≤ A.indicator (fun _ => 1) t at hdom
  have hdiag : (∫⁻ t, G t ∂P) ≤ P A := by
    calc
      _ ≤ ∫⁻ t, A.indicator (fun _ => (1 : ℝ≥0∞)) t ∂P := lintegral_mono_ae hdom
      _ = _ := by simp only [lintegral_indicator_const hA,one_mul]
  have hzero (u : List ι) (hu : ¬u.length ≤ n) (t) : C u t = 0 := by
    apply tsum_eq_zero_iff.mpr
    intro v
    have hd : (u++v).length ≠ n := by simp only [List.length_append]; omega
    rw [State.markedPathPayoff,ite_eq_right (fun h => hd h.1)]
  have hsum : ∀ᵐ t ∂P, (∑ k ∈ Finset.range n, H k t) =
      ∑' u : List ι, if u.length ≤ n ∧ ((),u) ∈ normalEntranceLine B (generations B t)
        then C u t else 0 := by
    filter_upwards [ae_mrcaSum_eq_normalRootSum defaultChild φ μ hb n F] with t ht
    change (∑ k ∈ Finset.range n, H k t) = ∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, C u.1.2 t at ht
    rw [ht]
    change (∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)}, (fun w : List ι => C w t) u.1.2) = _
    rw [← tsum_root_membership _ (fun u => C u t)]
    apply tsum_congr
    intro u
    by_cases hu : u.length ≤ n
    · by_cases hm : ((),u) ∈ RootIndexed.Line.firstEntrance
        {u : Unit × List ι | ∃ y, t u.2 = some (Sum.inl y)} <;>
        simp [hu,normalLine_generations,hm]
    · simp [hu,normalLine_generations,hzero u hu t]
  have hoff : (∑ k ∈ Finset.range n, ∫⁻ t, G t * H k t ∂P) ≤ D*P A := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, ∫⁻ t, A.indicator (fun _ => 1) t * H k t ∂P := by
        apply Finset.sum_le_sum
        intro k hk
        apply lintegral_mono_ae
        filter_upwards [hdom] with t ht
        exact mul_le_mul' ht le_rfl
      _ = ∫⁻ t, ∑ k ∈ Finset.range n, A.indicator (fun _ => 1) t * H k t ∂P :=
        (lintegral_finsetSum (Finset.range n) (f := fun k t => A.indicator (fun _ => 1) t * H k t)
          (fun k _ => (measurable_const.indicator hA).mul (hH k))).symm
      _ = ∫⁻ t, A.indicator (fun t => ∑' u : List ι, if u.length ≤ n ∧
          ((),u) ∈ normalEntranceLine B (generations B t) then C u t else 0) t ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hsum] with t ht
        rw [← Finset.mul_sum,ht]
        by_cases ha : t ∈ A <;> simp [ha]
      _ ≤ _ := normalDescendantIntegral_le_uniformTubeBounds defaultChild φ μ hb n L V R hF hunit hpath q hprob
  have h := lintegral_markedPathCount_sq_le_spinal_mrca defaultChild
    (relativeSpinalWeight realPotential) (relativeSpinalWeight_measurable_fixedSlot realPotential)
    φ μ hb n hF hunit (V n)
    (fun p hp => (hpath p hp ⟨n,Nat.lt_succ_self _⟩).2)
  change (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t)^2
    ∂State.treeKernel Q (some 0)) ≤ ENNReal.ofReal (Real.exp (V n)) *
      ((∫⁻ t, G t ∂P)+∑ k ∈ Finset.range n, ∫⁻ t, G t*H k t ∂P) at h
  calc
    _ ≤ ENNReal.ofReal (Real.exp (V n))* (P A+D*P A) :=
      h.trans (mul_le_mul' le_rfl (add_le_add hdiag hoff))
    _ = _ := by
      change ENNReal.ofReal (Real.exp (V n))*(P A+D*P A) =
        ENNReal.ofReal (Real.exp (V n))*((1+D)*P A)
      rw [add_mul,one_mul]

private theorem spinalCorridorMeasure_le
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ) (q : ℝ≥0∞)
    (hprob : (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n+1), L j ≤ ProbabilityTheory.RandomWalk.history n 0 increment j ∧
        ProbabilityTheory.RandomWalk.history n 0 increment j ≤ V j} ≤ q) :
    let Q := offspringKernel φ μ
    let B := LocalBias.ofWeight (ι := ι) weight
    let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
      (fun y _ _ => harmonic_weight φ μ hb y)
    let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
    (LocalBias.treeKernel Q B hB (some (Sum.inr s)))
      {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R} ≤ q := by
  obtain ⟨defaultChild⟩ := hb.nonempty φ μ
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R}
  let obs (t : List ι → Option (ℝ ⊕ B.domain)) := fun j => (statePath s t j).1
  let T : Set (ℕ → ℝ) := {z | ∀ j : Fin (n+1), L j ≤ z j ∧ z j ≤ V j}
  have hT : MeasurableSet T := by
    convert MeasurableSet.iInter (fun j : Fin (n+1) =>
      (measurableSet_le (measurable_const (a := L j)) (measurable_pi_apply j.val)).inter
      (measurableSet_le (measurable_pi_apply j.val) (measurable_const (a := V j)))) using 1
    ext z
    simp only [T,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
  have ho : Measurable obs := measurable_pi_iff.mpr (fun j => measurable_subtype_coe.comp
    ((measurable_pi_apply j).comp (measurable_statePath (S := ℝ) (ι := ι) s)))
  have hs : A ≤ᵐ[P] obs ⁻¹' T := by
    filter_upwards [ae_treeKernel_spineRay Q B hB s defaultChild] with t hr ha
    let f := spineRay defaultChild t
    have hread (u : List ι) : State.stateAt ((),u) (generations B t) = t u := stateAt_generations B t _
    have hc := (SpinalCorridor.spinalCorridorEvent_iff_on_ray B (generations B t) f
      (by simpa only [hread] using hr.2) n L V R).mp ha
    intro j
    have hj : j.val < (lineagePrefix f n).length+1 := by simpa using j.isLt
    have hp := hc.1 (⟨j,hj⟩ : Fin ((lineagePrefix f n).length+1))
    have he : (lineagePrefix f n).take j = lineagePrefix f j := by
      simpa only [length_lineagePrefix] using
        (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f (by omega : j.val ≤ n))).symm
    have hval := statePath_eq_of_isRay s t f hr.1 hr.2 j
    simpa only [obs,stateAt_generations,he,hval,Option.map_some,Sum.elim_inr,Option.getD_some] using hp
  have hm := BranchingRandomWalk.Spine.Additive.map_spinePath_law φ μ hb 0
  change P.map obs = (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ).map
    (fun ξ j => ProbabilityTheory.RandomWalk.positionProcess 0 j ξ) at hm
  calc
    _ ≤ P (obs ⁻¹' T) := measure_mono_ae hs
    _ = (P.map obs) T := (Measure.map_apply ho hT).symm
    _ = _ := congrArg (fun m => m T) hm
    _ = (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
        ∀ j : Fin (n+1), L j ≤ ProbabilityTheory.RandomWalk.history n 0 increment j ∧
          ProbabilityTheory.RandomWalk.history n 0 increment j ≤ V j} := by
      rw [Measure.map_apply (ProbabilityTheory.RandomWalk.positionProcess_path_measurable 0) hT]
      congr 1
      ext ξ
      simp only [T,Set.mem_preimage,Set.mem_ofPred_eq,
        ProbabilityTheory.RandomWalk.history_eq_fromIncrements,ProbabilityTheory.RandomWalk.positionProcess]
    _ ≤ _ := hprob

/-- The actual count has the source Cauchy–Schwarz probability lower bound
with a finite strictly positive denominator. The denominator's properties
follow from the exponential tube envelopes, not extra offspring moments. -/
theorem markedCount_probability_ratio_of_exponentialTubeBounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R))
    (b : ℕ → ℝ)
    (hprob : ∀ k ≤ n, ∀ y : ℝ, (BranchingRandomWalk.Spine.tiltedIncrementFieldLaw φ μ) {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y increment j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y increment j ≤ V (k+j)} ≤ ENNReal.ofReal (Real.exp (b k))) :
    let originalLaw := State.treeKernel (offspringKernel φ μ) (some 0)
    let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F
    let S := ENNReal.ofReal (Real.exp (V n)) *
      ((1+∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*
        ENNReal.ofReal (Real.exp (b (k+1)))) * ENNReal.ofReal (Real.exp (b 0)))
    0 < S ∧ S ≠ ∞ ∧ (∫⁻ t, C t^2 ∂originalLaw) ≤ S ∧
      (∫⁻ t, C t ∂originalLaw)^2 / S ≤ originalLaw {t | C t ≠ 0} := by
  obtain ⟨defaultChild⟩ := hb.nonempty φ μ
  dsimp only
  let Q := offspringKernel φ μ
  let B := LocalBias.ofWeight (ι := ι) weight
  let hB := LocalBias.ofWeight_isAdmissible Q measurable_weight
    (fun y _ _ => harmonic_weight φ μ hb y)
  let s : B.domain := ⟨0,weight_ne_zero 0,weight_ne_top 0⟩
  let P := LocalBias.treeKernel Q B hB (some (Sum.inr s))
  let A := {t | generations B t ∈ SpinalCorridor.spinalCorridorEvent B n L V R}
  let D := ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))*
    ENNReal.ofReal (Real.exp (b (k+1)))
  let S := ENNReal.ofReal (Real.exp (V n))*((1+D)*ENNReal.ofReal (Real.exp (b 0)))
  have hpos : 0 < S := by dsimp only [S]; positivity
  have hd : D ≠ ∞ := ENNReal.sum_ne_top.mpr (fun k _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hfinite : S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,hd⟩) ENNReal.ofReal_ne_top)
  have hwhole : P A ≤ ENNReal.ofReal (Real.exp (b 0)) := by
    apply spinalCorridorMeasure_le φ μ hb n L V R
    simpa only [Nat.sub_zero,zero_add] using hprob 0 (Nat.zero_le n) 0
  have hm := markedCount_secondMoment_le_uniformTubeBounds φ μ hb n L V R hF hunit hpath hmark
    (fun k => ENNReal.ofReal (Real.exp (b k))) hprob
  have hsecond : (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t)^2
      ∂State.treeKernel Q (some 0)) ≤ S :=
    hm.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hwhole))
  refine ⟨hpos,hfinite,hsecond,?_⟩
  have hC : Measurable (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F) :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential) n hF).mono
      (State.treeFiltration.le n) le_rfl
  exact measure_ne_zero_ge_lintegral_sq_div_lintegral_sq
    (State.treeKernel Q (some 0)) _ hC _ S rfl hsecond hpos hfinite






end ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor

end BranchProc
