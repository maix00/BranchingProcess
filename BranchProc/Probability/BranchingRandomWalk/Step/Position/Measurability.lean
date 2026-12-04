/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.Displace
public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.DisplacementMap
public import BranchProc.MeasureTheory.BranchingWalk.State
public import BranchProc.Combinatorics.BranchingWalk.Step.Basic
public import BranchProc.Combinatorics.BranchingWalk.Basic.Survival.SurviveAlong
public import BranchProc.Probability.BranchingRandomWalk.Tree.Filtration

namespace BranchProc

/-!
# Measurability of realized nodes and displacements

A realized node is observable at its own generation, and the displacement
of a fixed or generation-measurably selected node is adapted. The deterministic
step and path-displacement definitions belong to `Combinatorics/BranchingWalk`;
this file proves their measurability with respect to the generation filtration
of the pre-sampled branching field. Nothing here is specific to `ℝ`: the
displacement only needs an additive commutative monoid whose addition is
measurable, and the mark type is an arbitrary parameter `X`.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.displaceWith_measurable`:
  any measurable additive edge update along a fixed path is measurable at
  every generation at or beyond its endpoint depth.

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.surviveAlong_measurableSet` and
  `surviveAlong_root_measurableSet`: survival along a fixed address path is
  measurable with respect to the generation domain once the path is revealed.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.displace_measurable`: displacement
  along a fixed path is measurable by the generation containing its endpoint,
  for a measurable additive commutative monoid.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.stepPositionAtGeneration`: defines
  the generation-indexed position of an address, taking value zero before its
  generation.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.stepPositionAtGeneration_measurable`:
  this fixed-address position is measurable at generation $n$.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.selectedStepPosition_measurable`:
  composing displacement with a measurable choice of an address at generation
  $n$ gives a measurable position observation.

-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory



/-- Realization along a remaining path is observable as soon as the whole path
has been revealed. The induction is on the path; the address is carried along
so each step only needs the mark at one fixed address. -/
theorem surviveAlong_measurableSet {α X : Type*} [MeasurableSpace X]
    (v p : TreeNode α) (n : ℕ) (hn : v.length + p.length ≤ n) :
    MeasurableSet[generationFiltration (M := Step α X) n]
      {step : StepField α X | surviveAlong step v p} := by
  induction p generalizing v with
  | nil =>
      have hset : {step : StepField α X |
          surviveAlong step v []} = Set.univ := by
        ext step
        constructor
        · intro _
          trivial
        · intro _
          exact surviveAlong_nil step v
      rw [hset]
      exact MeasurableSet.univ
  | cons i p ih =>
      have hlen : (v ++ [i]).length = v.length + 1 := by simp
      have hlen' : (i :: p).length = p.length + 1 := by simp
      have hset : {step : StepField α X |
          surviveAlong step v (i :: p)} =
          {step : StepField α X | survive (step v) i} ∩
            {step : StepField α X |
              surviveAlong step (v ++ [i]) p} := by
        ext step
        simp [surviveAlong]
      rw [hset]
      refine MeasurableSet.inter ?_ ?_
      · exact (mark_measurable_of_depth_lt (M := Step α X) v n
          (by omega))
          (survive_measurableSet (X := X) i)
      · exact ih (v := v ++ [i]) (by omega)

theorem surviveAlong_root_measurableSet {α X : Type*} [MeasurableSpace X]
    (u : TreeNode α) :
    MeasurableSet[generationFiltration (M := Step α X) u.length]
      {step : StepField α X | surviveAlong step [] u} := by
  exact surviveAlong_measurableSet (X := X) [] u u.length (by simp)

/-- Mapped edge displacement is observable at the end of the path, for any
measurable additive update and arbitrary child-slot type. -/
theorem displaceWith_measurable
    {α X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddMonoid Y] [MeasurableAdd₂ Y]
    (d : X → Y) (hd : Measurable d) (n : ℕ) (v p : TreeNode α)
    (hn : v.length+p.length ≤ n) :
    Measurable[generationFiltration (M := Step α X) n]
      (fun step : StepField α X => displaceWith d step v p) := by
  let : MeasurableSpace (StepField α X) := generationFiltration (M := Step α X) n
  have h := stateAlong_measurable (fun (x : Y) (e : X) => x+d e)
    (measurable_fst.add (hd.comp measurable_snd))
    (fun ω : StepField α X => ω) (fun _ => 0) v p measurable_const
    (fun k hk => (measurable_pi_apply (p[k])).comp
      (mark_measurable_of_depth_lt (M := Step α X) (v++p.take k) n (by
        simp only [List.length_append,List.length_take]
        omega)))
  simpa only [stateAlong_add,zero_add] using h

/-- The unmapped additive observation uses the same general update theorem. -/
theorem displace_measurable
    {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
    (v p : 𝕍) (n : ℕ) (hn : v.length + p.length ≤ n) :
    Measurable[generationFiltration (M := Step ℕ X) n]
      (fun step : StepField ℕ X => displace step v p) := by
  simpa only [displaceWith_id] using displaceWith_measurable id measurable_id n v p hn

/-- Position of a fixed address once the observed generation matches its
depth, and zero before that. -/
def stepPositionAtGeneration {X : Type*} [AddCommMonoid X]
    (n : ℕ) (u : 𝕍) (step : StepField ℕ X) : X :=
  if u.length = n then displace step [] u else 0

theorem stepPositionAtGeneration_measurable
    {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
    (n : ℕ) (u : 𝕍) :
    Measurable[generationFiltration (M := Step ℕ X) n]
      (stepPositionAtGeneration n u) := by
  change Measurable[generationFiltration (M := Step ℕ X) n]
    (fun step : StepField ℕ X =>
      if u.length = n then displace step [] u else 0)
  by_cases hu : u.length = n
  · subst n
    simpa using displace_measurable (X := X) [] u u.length (by simp)
  · simp only [hu, ite_false]
    exact measurable_const

set_option linter.style.haveILetI false in
theorem selectedStepPosition_measurable
    {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
    (n : ℕ)
    (chosen : StepField ℕ X → 𝕍)
    (hchosen : Measurable[
      generationFiltration (M := Step ℕ X) n] chosen)
    (hdepth : ∀ step, (chosen step).length = n) :
    Measurable[generationFiltration (M := Step ℕ X) n]
      (fun step => displace step [] (chosen step)) := by
  letI : MeasurableSpace (StepField ℕ X) :=
    generationFiltration (M := Step ℕ X) n
  have hjoint : Measurable
      (fun p : 𝕍 × StepField ℕ X =>
        stepPositionAtGeneration n p.1 p.2) :=
    measurable_from_prod_countable_right
      (stepPositionAtGeneration_measurable (X := X) n)
  have h := hjoint.comp (hchosen.prodMk measurable_id)
  convert h using 1
  funext step
  simp [stepPositionAtGeneration, hdepth step]

end ProbabilityTheory.BranchingRandomWalk
