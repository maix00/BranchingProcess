/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Selection
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.LeftLocalFiniteness
public import BranchProc.Probability.Kernel.Step.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.OffspringBatch

namespace BranchProc

/-!
# The full-candidate N-selection position kernel

## Public declarations

- `transitionKernel`: the native random-step kernel on `Fin N → Option ℝ`.
  Each present parent at x produces all present offspring at x+y; absent
  parent coordinates produce nothing. The existing first-N selector gives
  the next ordered positions, with `none` at missing ranks.
- `transitionKernel_apply`: its value at a state is the pushforward of the
  independent offspring batch law by that one-step observation.
- `transitionKernel_isMarkovKernel`: a probability offspring law gives a
  Markov kernel, including empty populations and N=0.
- `transitionKernel_eq_activeBatch`: at every finite population with size at
  most N, the kernel equals the true active-parent batch law. Unused parent
  coordinates integrate out; no full-capacity hypothesis is needed.
- `transitionKernel_sorted`: a `StepLaw` with μ-a.s. finite left sublevels
  gives the same kernel before and after local sorting. No nonempty, moment
  or boundary-normalization assumption is imposed.

This is a transition law, not an additional branching-process recursion.
Identification with the existing pre-sampled selected population is a separate
proof obligation; no first-N old-slot truncation or batch repair is used here.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.Branching.Population
open _root_.BranchProc.Combinatorics.Selection.NSelection
open scoped _root_.ENNReal

private theorem measurable_parentUpdate (N : ℕ) (p : Fin N) :
    Measurable (fun y : (Fin N → Option ℝ) × ℝ => (y.1 p).map (fun r => r + y.2)) := by
  have hp : Measurable (fun y : (Fin N → Option ℝ) × ℝ => y.1 p) :=
    (measurable_pi_apply p).comp measurable_fst
  have hf : Measurable (fun z : ((Fin N → Option ℝ) × ℝ) × ℝ => some (z.2 + z.1.2)) :=
    measurable_option_some.comp (measurable_snd.add (measurable_snd.comp measurable_fst))
  convert BranchProc.Measurable.option_elim (ho := hp) (g := fun _ => (none : Option ℝ))
    (f := fun y r => some (r + y.2)) measurable_const hf using 1
  funext y
  cases y.1 p <;> rfl

private theorem measurable_nextPositions {ι : Type*} [Countable ι]
    (N : ℕ) [LinearOrder (Fin N × ι)] :
    Measurable (fun y : (Fin N → Option ℝ) × (Fin N → Step ι ℝ) =>
      fun i : Fin N => selectedOffspringPositions N
        (fun p z => (y.1 p).map (fun r => r + z)) y.2 i.val) := by
  have hm : Measurable (fun y : (Fin N → Option ℝ) × (Fin N → Step ι ℝ) =>
      selectedOffspringPositions N (fun p z => (y.1 p).map (fun r => r + z)) y.2) := by
    apply measurable_selectedOffspringPositions_with_update
    · intro p
      exact (measurable_parentUpdate N p).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_snd
  exact Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hm

/-- The native one-step law of the full offspring selection, retaining absent
ranks instead of adding particles to under-capacity states. -/
noncomputable def transitionKernel {ι : Type*} [Countable ι]
    (N : ℕ) [LinearOrder (Fin N × ι)]
    (μ : Measure (Step ι ℝ)) [IsProbabilityMeasure μ] :
    Kernel (Fin N → Option ℝ) (Fin N → Option ℝ) :=
  Kernel.ofStep (Measure.pi fun _ : Fin N => μ)
    (fun x b i => selectedOffspringPositions N
      (fun p z => (x p).map (fun r => r + z)) b i.val)
    (by exact measurable_nextPositions N)

instance transitionKernel_isMarkovKernel {ι : Type*} [Countable ι]
    (N : ℕ) [LinearOrder (Fin N × ι)]
    (μ : Measure (Step ι ℝ)) [IsProbabilityMeasure μ] :
    IsMarkovKernel (transitionKernel N μ) := by
  unfold transitionKernel
  infer_instance

/-- Fixed-state evaluation of the native kernel as its offspring pushforward. -/
theorem transitionKernel_apply {ι : Type*} [Countable ι]
    (N : ℕ) [LinearOrder (Fin N × ι)]
    (μ : Measure (Step ι ℝ)) [IsProbabilityMeasure μ] (x : Fin N → Option ℝ) :
    transitionKernel N μ x = (Measure.pi fun _ : Fin N => μ).map
      (fun b => fun i : Fin N => selectedOffspringPositions N
        (fun p z => (x p).map (fun r => r + z)) b i.val) :=
  Kernel.ofStep_apply_eq_map _ _ _ x

/-- The position transition kernel depends only on the raw offspring law,
not its locally sorted presentation, whenever left sublevels are finite a.s. -/
theorem transitionKernel_sorted {ι κ : Type*} [Countable ι] [Countable κ] [LT κ]
    (N : ℕ) [LinearOrder (Fin N × ι)] [LinearOrder (Fin N × κ)]
    (L : StepLaw ι κ ℝ) [IsProbabilityMeasure L.raw]
    (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite) :
    transitionKernel N L.sorted = transitionKernel N L.raw := by
  ext x : 1
  rw [transitionKernel_apply, transitionKernel_apply]
  have hup p : Measurable (fun z : ℝ => (x p).map (fun r => r + z)) :=
    (measurable_parentUpdate N p).comp measurable_prodMk_left
  have hlaw := L.selectedOffspringPositions_law N
    (fun p z => (x p).map (fun r => r + z)) hup (by
      intro p
      filter_upwards [hfinite] with ξ hξ
      intro a
      cases hp : x p with
      | none => simp [Step.filterMap, stepPointMeasure, stepAtomMeasure]
      | some r =>
        simpa only [hp, Option.map_some, Step.filterMap_some] using
          (Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top _).mp (hξ.map_add_left r) a)
  have hm : Measurable (fun v : ℕ → Option ℝ => fun i : Fin N => v i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have h := congrArg (fun η : Measure (ℕ → Option ℝ) => η.map (fun v => fun i : Fin N => v i.val)) hlaw
  rw [Measure.map_map hm (measurable_selectedOffspringPositions N _ hup),
    Measure.map_map hm (measurable_selectedOffspringPositions N _ hup)] at h
  exact h

/-- At any finite active population of size at most N, the capacity kernel
is exactly the true active-parent offspring law. Unused coordinates disappear
by integration, not by an additional assumption on the physical process. -/
theorem transitionKernel_eq_activeBatch
    {Parent ι : Type*} [LinearOrder Parent] [Countable ι]
    (N : ℕ) (parents : Finset Parent) (hcard : parents.card ≤ N)
    [LinearOrder (parents × ι)] [LinearOrder (Fin N × ι)]
    (μ : Measure (Step ι ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite) (value : Parent → ℝ) :
    transitionKernel N μ (fun i => valueAtRankBy? value parents i.val) =
      (Measure.pi fun _ : parents => μ).map (fun b => fun i : Fin N =>
        selectedOffspringPositions N (fun (p : parents) z => some (value p + z)) b i.val) := by
  let x : Fin N → Option ℝ := fun i => valueAtRankBy? value parents i.val
  let update : parents → ℝ → Option ℝ := fun p z => some (value p + z)
  let otherUpdate : Fin N → ℝ → Option ℝ := fun p z => (x p).map (fun r => r + z)
  have hu p : Measurable (update p) :=
    measurable_option_some.comp (measurable_const.add measurable_id)
  have ho p : Measurable (otherUpdate p) :=
    (measurable_parentUpdate N p).comp (measurable_prodMk_left (x := x))
  have hmatch p z : otherUpdate (rankByEmbedding value parents hcard p) z = update p z := by
    have hx := valueAtRankBy?_rankByEmbedding value parents hcard p
    simp only [otherUpdate, x, hx, Option.map_some, update]
  have hinactive q (hq : q ∉ Set.range (rankByEmbedding value parents hcard)) z :
      otherUpdate q z = none := by
    have hi : parents.card ≤ q.val := le_of_not_gt fun hlt =>
      hq ((mem_range_rankByEmbedding_iff value parents hcard q).mpr hlt)
    simp only [otherUpdate, x, (valueAtRankBy?_eq_none_iff value parents q.val).mpr hi,
      Option.map_none]
  have hf p : ∀ᵐ ξ ∂μ, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞ := by
    filter_upwards [hfinite] with ξ hξ
    intro a
    simpa only [update, Step.filterMap_some] using
      (Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top _).mp (hξ.map_add_left (value p)) a
  have hlaw := selectedOffspringPositions_embed_law μ N update otherUpdate hu
    (rankByEmbedding value parents hcard) hmatch hinactive hf
  have hm : Measurable (fun v : ℕ → Option ℝ => fun i : Fin N => v i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have h := congrArg (fun η : Measure (ℕ → Option ℝ) => η.map (fun v => fun i : Fin N => v i.val)) hlaw
  rw [Measure.map_map hm (measurable_selectedOffspringPositions N _ ho),
    Measure.map_map hm (measurable_selectedOffspringPositions N _ hu)] at h
  rw [transitionKernel_apply]
  exact h

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
