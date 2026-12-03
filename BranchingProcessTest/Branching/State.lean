module

public import BranchProc.Probability.BranchingProcess.State.Observation.MarkedPaths

public import BranchProc.Probability.Independence.ConditionalIntegral

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.Abstract.State
public import BranchProc.Combinatorics.BranchingWalk.MarkedTree.State
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.State
public import BranchProc.Probability.BranchingProcess.Offspring.Kernel
public import BranchProc.MeasureTheory.BranchingWalk.MarkedTree

open BranchProc

@[expose] public section

open _root_.BranchProc.Combinatorics.Branching
open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.Classical

-- Nonadditive updates retain their chronological order.
example : stateAlong (fun (s e : Bool) => if e then !s else true)
    (fun (v : List Unit) _ => some (!v.isEmpty)) false [] [(), ()] = false := rfl

-- No mark type inhabitant is required when the field has no children.
example (s : Bool) : stateAlong (fun (_s : Bool) (e : Empty) => nomatch e)
    (fun (_ : List Unit) _ => none) s [] [()] = s := rfl

-- Random initial states may depend on the same sample as the mark field.
example {Ω α Mark State : Type*} [MeasurableSpace Ω] [MeasurableSpace Mark]
    [MeasurableSpace State]
    (β : Ω → Combinatorics.Branching.RootIndexed.BranchingWalk Unit α Mark State)
    (hβ : Measurable β) (F : State → Mark → State)
    (hF : Measurable (Function.uncurry F)) (u : List α) :
    Measurable (fun w => (β w).state F () u) :=
  (Combinatorics.Branching.RootIndexed.BranchingWalk.state_measurable F hF () u).comp hβ

-- The existing additive position is exactly the general state interpretation.
example {Root α Mark Position : Type*} [AddCommMonoid Position]
    (β : Combinatorics.Branching.RootIndexed.BranchingWalk Root α Mark Position)
    (d : Mark → Position) (r : Root) (u : List α) :
    β.state (fun s e => s + d e) r u =
      ProbabilityTheory.BranchingRandomWalk.RootIndexed.position β.initial d β.step r u :=
  ProbabilityTheory.BranchingRandomWalk.RootIndexed.state_add_eq_position β d r u

#print axioms BranchProc.Combinatorics.Branching.stateAlong_add
#print axioms BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.state_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.stateAlong_filtration_measurable

-- State-dependent families use the full indexed offspring kernel, not a mixture
-- over parent states. Updating marks preserves the probability-kernel property.
example {ι Mark State : Type*} [MeasurableSpace Mark] [MeasurableSpace State]
    (Q : ProbabilityTheory.Kernel State (Step ι Mark))
    [ProbabilityTheory.IsMarkovKernel Q] (F : State → Mark → State)
    (hF : Measurable (Function.uncurry F)) :
    ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.BranchingProcess.offspringStateKernel F hF Q) := inferInstance

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.offspringStateKernel_apply
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.branchingPointMeasureKernel_apply
#print axioms BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.stateMarkedTree_measurable

-- The affine update is jointly measurable and induces a probability kernel
-- on complete state trees under any probability offspring-mark law.
example : Measurable (Function.uncurry (fun (s : ℝ) (e : ℝ × ℝ) ↦ e.1 * s + e.2)) := by
  fun_prop

example (μ : Measure (Step Bool (ℝ × ℝ))) [IsProbabilityMeasure μ] :
    ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.BranchingProcess.State.treeKernel
        (ProbabilityTheory.BranchingProcess.offspringStateKernel
          (fun (s : ℝ) (e : ℝ × ℝ) ↦ e.1 * s + e.2) (by fun_prop)
          (ProbabilityTheory.Kernel.const ℝ μ))) := inferInstance

-- A real, nonadditive update: two affine steps multiply the root state and
-- transform the first offset before adding the second one.
example (x a₁ b₁ a₂ b₂ : ℝ) :
    stateAlong (fun (s : ℝ) (e : ℝ × ℝ) ↦ e.1 * s + e.2)
      (fun (u : List Unit) _ ↦ some (if u = [] then (a₁, b₁) else (a₂, b₂)))
      x [] [(), ()] = a₂ * a₁ * x + a₂ * b₁ + b₂ := by
  simp [stateAlong]
  ring

-- Subtracting the root state does not give a common state-tree law for this
-- update: after two steps a unit change of initial state gives a change of four.
example : stateAlong (fun (s e : ℝ) ↦ 2 * s + e)
      (fun (_ : List Unit) _ ↦ some 1) 1 [] [(), ()] -
    stateAlong (fun (s e : ℝ) ↦ 2 * s + e)
      (fun (_ : List Unit) _ ↦ some 1) 0 [] [(), ()] = 4 := by
  norm_num [stateAlong]

-- A state subtree preserves the survival domain and all descendant states.
example {α Mark State : Type*} (F : State → Mark → State)
    (s : State) (β : StepField α Mark) (u v : List α)
    (hu : surviveAlong β [] u) :
    stateTree F (stateAlong F β s [] u) (fun w ↦ β (u ++ w)) v =
      stateTree F s β (u ++ v) := stateTree_subtree F s β u v hu

#print axioms BranchProc.Combinatorics.Branching.stateTree_subtree
#print axioms BranchProc.Combinatorics.Branching.stateTree_add
#print axioms BranchProc.Combinatorics.Branching.stateTree_measurable
#print axioms BranchProc.ProbabilityTheory.Indep.condExp_prod_ae_eq_integral_map
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.map_stateTree_offspringFieldLaw
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Exploration.State.condExp_selectedTrees
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Exploration.State.condExp_stoppedTrees
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Exploration.State.condExp_stoppedTrees_on_finite

-- Additive observations are definitionally instances of the common update
-- recursion; this guards the dependency direction, including noncommutative monoids.
example {α X : Type*} [AddMonoid X] (β : StepField α X) (v p : List α) :
    displace β v p = stateAlong (fun s e ↦ s + e) β 0 v p := rfl

example {α X : Type*} [AddMonoid X] (β : StepField α X) (v p : List α) :
    displace? β v p = stateAlong? (fun s e ↦ s + e) β 0 v p := rfl

-- Presence inspection requires no equality or inhabitance of either index or mark type.
example {α Mark : Type*} (β : StepField α Mark) (v p : List α) :
    Decidable (surviveAlong β v p) := surviveAlong.decidable β v p

-- A field realization is identified with the one canonical state kernel,
-- for arbitrary jointly measurable updates and probability offspring laws.
example {α Mark S : Type*} [MeasurableSpace Mark] [MeasurableSpace S]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (F : S → Mark → S) (hF : Measurable (Function.uncurry F)) (s : S) :
    (ProbabilityTheory.BranchingProcess.offspringFieldLaw μ).map (stateTree F s) =
      ProbabilityTheory.BranchingProcess.State.treeKernel
        (ProbabilityTheory.BranchingProcess.offspringStateKernel F hF
          (ProbabilityTheory.Kernel.const S μ)) (some s) :=
  ProbabilityTheory.BranchingProcess.State.map_stateTree_offspringFieldLaw μ F hF s

-- A complete marked count is measurable in generation n, even for an
-- uncountable state/mark space and without a measurable index-space instance.
example {ι S M : Type*} [Countable ι] [MeasurableSpace S] [MeasurableSpace M]
    (d : S) (mark : Step ι S × ι → M)
    (hm : ∀ i, Measurable (fun ξ : Step ι S => mark (ξ, i))) (n : ℕ)
    {F : (Fin (n + 1) → S) × (Fin n → M) → ℝ≥0∞} (hF : Measurable F) :
    Measurable[BranchProc.ProbabilityTheory.BranchingProcess.State.treeFiltration n]
      (BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount d mark n F) :=
  BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount_measurable d mark hm n hF

-- The distributional bridge is general-state, not an additive or finite-family
-- theorem; it identifies the complete count law rather than only its mean.
example {ι E S M : Type*} [Countable ι] [MeasurableSpace E]
    [MeasurableSpace S] [MeasurableSpace M]
    (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (update : S → E → S) (hu : Measurable (Function.uncurry update))
    (s d : S) (mark : Step ι S × ι → M)
    (hm : ∀ i, Measurable (fun ξ : Step ι S => mark (ξ, i))) (n : ℕ)
    {F : (Fin (n + 1) → S) × (Fin n → M) → ℝ≥0∞} (hF : Measurable F) :
    (BranchProc.ProbabilityTheory.BranchingProcess.offspringFieldLaw μ).map (fun field =>
      ∑' z : Fin n → ι, if surviveAlong field [] (List.ofFn z) then
        F ((fun j => stateAlong update field s [] ((List.ofFn z).take j)),
          fun j => mark ((field ((List.ofFn z).take j)).map
            (update (stateAlong update field s [] ((List.ofFn z).take j))), z j)) else 0) =
      (BranchProc.ProbabilityTheory.BranchingProcess.State.treeKernel
        (BranchProc.ProbabilityTheory.BranchingProcess.offspringStateKernel update hu
          (_root_.ProbabilityTheory.Kernel.const S μ)) (some s)).map
        (BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount d mark n F) :=
    BranchProc.ProbabilityTheory.BranchingProcess.State.map_markedPathCount_offspringFieldLaw
      μ update hu s d mark hm n hF

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.measurable_tree_apply

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount_measurable

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount_stateTree

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.map_markedPathCount_offspringFieldLaw

-- Complete ancestor families, as well as the endpoint birth state, are
-- observed before that endpoint reproduces. No countability premise is used.
example {Root α S : Type*} [MeasurableSpace S] (r : Root) (u : List α) :
    Measurable[BranchProc.ProbabilityTheory.Tree.ancestralPast
      (MeasurableSpace.comap (BranchProc.ProbabilityTheory.BranchingProcess.State.rootStates
        (Root := Root) (α := α) (S := S)) inferInstance)
      (fun v => MeasurableSpace.comap
        (BranchProc.ProbabilityTheory.BranchingProcess.State.offspringStates (S := S) v)
        inferInstance) (r,u)]
      (fun x : Π n : ℕ, (Root × (Fin n → α)) → Option S =>
        ((fun k : Fin (u.length + 1) =>
          BranchProc.ProbabilityTheory.BranchingProcess.State.stateAt (r,u.take k) x),
         (fun k : Fin u.length =>
          BranchProc.ProbabilityTheory.BranchingProcess.State.offspringStates (r,u.take k) x))) :=
  BranchProc.ProbabilityTheory.BranchingProcess.State.measurable_ancestralObservations r u

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.measurable_ancestralObservations
