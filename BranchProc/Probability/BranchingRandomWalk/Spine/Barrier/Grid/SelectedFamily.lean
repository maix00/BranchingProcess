/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.Concentration
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.IndependentEventCount

/-!
# Measurable marked-path families and conditional subtree concentration

## Public declarations

* `measure_selectedSubtreeEventCount_le_quarter_mean`: Conditional failure bound P(A) exp(−mq/4) for m distinct predictable roots.
* `exists_measurable_countable_choice_on_nonempty`: Measurable choice from nonempty countable sections.
* `exists_measurable_depthFamily_of_encard`: Choose m distinct depth-n addresses from countable measurable sections.
* `rootIndexed_stateTree_coordinate_measurable_at`: A state-tree node at depth ≤n is measurable at generation n.
* `rootIndexed_stateTree_measurable_at`: The state tree through generation n is measurable in the raw filtration.
* `sum_markedPathCount_le_encard_eligible`: A marked payoff bounded by 1 is at most the eligible address count.
* `exists_measurable_markedPath_family`: Select m distinct eligible marked paths measurably from a sufficiently large count.
* `exists_markedPath_family_with_subtree_concentration`: The selected actual marked paths have conditional descendant event concentration.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem measure_selectedSubtreeEventCount_le_quarter_mean
    {Root X : Type*} [MeasurableSpace X]
    (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ] (n m : ℕ) (hm : 0 < m)
    (chosen : RootIndexed.StepField Root ℕ X → Fin m → Root × TreeNode ℕ)
    (hcount : (Set.range chosen).Countable)
    (hfiber : ∀ roots, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := ℕ) (X := X) n] {ω | chosen ω = roots})
    (hdepth : ∀ ω i, (chosen ω i).2.length = n)
    (hinj : ∀ ω, Function.Injective (chosen ω))
    (A : Set (RootIndexed.StepField Root ℕ X))
    (hA : MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := ℕ) (X := X) n] A)
    (E : Set (StepField ℕ X)) (hE : MeasurableSet E) :
    let q := (offspringFieldLaw μ E).toReal
    RootIndexed.stepFieldLaw (Root := Root) μ
      (A ∩ {ω | (∑ r : Fin m, E.indicator (fun _ => (1:ℝ))
        (RootIndexed.selectedSubtreeStepFieldVector chosen ω r)) ≤ (m:ℝ)*q/4}) ≤
      RootIndexed.stepFieldLaw (Root := Root) μ A *
        ENNReal.ofReal (Real.exp (-((m:ℝ)*q/4))) := by
  dsimp only
  let q := (offspringFieldLaw μ E).toReal
  let B : Set (Fin m → TreeNode ℕ → Step ℕ X) :=
    {z | (∑ r : Fin m, E.indicator (fun _ => (1:ℝ)) (z r)) ≤ (m:ℝ)*q/4}
  have hB : MeasurableSet B := by
    apply measurableSet_le _ measurable_const
    exact Finset.measurable_sum _ (fun i _ => (measurable_const.indicator hE).comp
      (measurable_pi_apply i))
  change RootIndexed.stepFieldLaw (Root := Root) μ
    (A ∩ RootIndexed.selectedSubtreeStepFieldVector chosen ⁻¹' B) ≤ _
  rw [RootIndexed.selectedSubtreeStepFieldVector_event_factorization μ chosen hcount hfiber
    hdepth hinj A B hA hB]
  apply mul_le_mul' le_rfl
  exact RootIndexed.measure_finiteRootEventCount_le_quarter_mean μ E hE m hm


theorem exists_measurable_countable_choice_on_nonempty
    {Ω Q : Type*} [MeasurableSpace Ω] [Countable Q]
    (fallback : Q) (eligible : Ω → Q → Prop)
    (hE : ∀ q, MeasurableSet {ω | eligible ω q}) :
    ∃ chosen : Ω → Q,
      (∀ q, MeasurableSet {ω | chosen ω = q}) ∧
      ∀ ω, (∃ q, eligible ω q) → eligible ω (chosen ω) := by
  classical
  let : Nonempty Q := ⟨fallback⟩
  obtain ⟨e,he⟩ := exists_surjective_nat Q
  let D : Set Ω := {ω | ∃ q, eligible ω q}
  have hD : MeasurableSet D := by
    rw [show D = ⋃ q : Q, {ω | eligible ω q} by ext ω; simp [D]]
    exact MeasurableSet.iUnion hE
  let p : Ω → ℕ → Prop := fun ω k => eligible ω (e k) ∨ ω ∉ D
  have hp (ω : Ω) : ∃ k, p ω k := by
    by_cases h : ω ∈ D
    · obtain ⟨q,hq⟩ := h
      obtain ⟨k,rfl⟩ := he q
      exact ⟨k,Or.inl hq⟩
    · exact ⟨0,Or.inr h⟩
  have hpm (k : ℕ) : MeasurableSet {ω | p ω k} :=
    (hE (e k)).union hD.compl
  have hm := measurable_find hp hpm
  refine ⟨fun ω => e (Nat.find (hp ω)), ?_, ?_⟩
  · intro q
    have hQ : MeasurableSet (e ⁻¹' {q}) := Set.to_countable _ |>.measurableSet
    exact hm hQ
  · intro ω h
    exact (Nat.find_spec (hp ω)).resolve_right (fun hn => hn h)

theorem exists_measurable_depthFamily_of_encard
    {Ω : Type*} [MeasurableSpace Ω] (n m : ℕ)
    (eligible : Ω → ℕ × TreeNode ℕ → Prop)
    (hE : ∀ p, MeasurableSet {ω | eligible ω p})
    (hdepth : ∀ ω p, eligible ω p → p.2.length = n) :
    ∃ chosen : Ω → Fin m → ℕ × TreeNode ℕ,
      (∀ r, MeasurableSet {ω | chosen ω = r}) ∧
      (∀ ω i, (chosen ω i).2.length = n) ∧
      (∀ ω, Function.Injective (chosen ω)) ∧
      ∀ ω, (m:ℕ∞) ≤ {p | eligible ω p}.encard →
        ∀ i, eligible ω (chosen ω i) := by
  classical
  let Q := {r : Fin m → ℕ × TreeNode ℕ //
    Function.Injective r ∧ ∀ i, (r i).2.length = n}
  let r₀ : Q := ⟨fun i => (i.val,List.replicate n 0),
    fun i j h => Fin.ext (congrArg Prod.fst h), by intro i; simp⟩
  let P : Ω → Q → Prop := fun ω q => ∀ i, eligible ω (q.1 i)
  have hP (q : Q) : MeasurableSet {ω | P ω q} := by
    rw [show {ω | P ω q} = ⋂ i : Fin m, {ω | eligible ω (q.1 i)} by ext ω; simp [P]]
    exact MeasurableSet.iInter (fun i => hE (q.1 i))
  obtain ⟨c,hcm,hcs⟩ := exists_measurable_countable_choice_on_nonempty r₀ P hP
  refine ⟨fun ω => (c ω).1, ?_, fun ω => (c ω).2.2, fun ω => (c ω).2.1, ?_⟩
  · intro r
    have heq : {ω | (c ω).1 = r} = ⋃ q : Q, {ω | c ω = q ∧ q.1 = r} := by
      ext ω
      simp
    rw [heq]
    apply MeasurableSet.iUnion
    intro q
    by_cases h : q.1 = r
    · simpa [h] using hcm q
    · simp [h]
  · intro ω h
    obtain ⟨r,hr,hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp h
    apply hcs ω
    exact ⟨⟨r,hinj,fun i => hdepth ω (r i) (hr i)⟩,hr⟩


theorem rootIndexed_stateTree_coordinate_measurable_at
    {Root ι E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (F : S → E → S) (hF : Measurable (Function.uncurry F))
    (s : S) (r : Root) (n : ℕ) (u : TreeNode ι) (hu : u.length ≤ n) :
    Measurable[RootIndexed.stepFiltration (Root := Root) (α := ι) (X := E) n]
      (fun w => stateTree F s (w r) u) := by
  let : MeasurableSpace (RootIndexed.StepField Root ι E) :=
    RootIndexed.stepFiltration n
  have hsurv (v p : TreeNode ι) (hv : v.length+p.length ≤ n) :
      MeasurableSet {w : RootIndexed.StepField Root ι E | surviveAlong (w r) v p} := by
    induction p generalizing v with
    | nil => simp [surviveAlong]
    | cons j p ih =>
      have hv' : v.length < n := by simp at hv; omega
      have h := (survive_measurableSet j).preimage
        (RootIndexed.step_measurable (Root := Root) (X := E) r v hv')
      exact h.inter (ih (v ++ [j]) (by simp at *; omega))
  have hstate := stateAlong_measurable F hF
    (fun w : RootIndexed.StepField Root ι E => w r) (fun _ => s) [] u
    measurable_const (fun k hk => (measurable_pi_apply (u[k])).comp
      (RootIndexed.step_measurable (Root := Root) (X := E) r ([] ++ u.take k)
        (by simp; omega)))
  exact (measurable_option_some.comp hstate).ite (hsurv [] u (by simpa using hu)) measurable_const

theorem rootIndexed_stateTree_measurable_at
    {Root ι E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (F : S → E → S) (hF : Measurable (Function.uncurry F))
    (s : S) (r : Root) (n : ℕ) :
    Measurable[RootIndexed.stepFiltration (Root := Root) (α := ι) (X := E) n,
      State.treeFiltration (S := S) (ι := ι) n] (fun w => stateTree F s (w r)) := by
  let : MeasurableSpace (RootIndexed.StepField Root ι E) := RootIndexed.stepFiltration n
  rw [State.treeFiltration_apply, measurable_comap_iff]
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_pi_iff.mpr
  intro a
  exact rootIndexed_stateTree_coordinate_measurable_at F hF s r n (List.ofFn a.2)
    (by simpa using Finset.mem_Iic.mp k.2)


theorem sum_markedPathCount_le_encard_eligible
    {Root ι S M : Type*} [Countable Root] [Countable ι] (A : Finset Root)
    (defaultChild : ι) (d : S) (mark : Step ι S × ι → M) (n : ℕ)
    (F : (Fin (n+1) → S) × (Fin n → M) → ℝ≥0∞) (hF : ∀ p, F p ≤ 1)
    (T : Root → List ι → Option S) :
    (∑ r ∈ A, State.markedPathCount d mark n F (T r)) ≤
      ({p : Root × List ι | p.1 ∈ A ∧
        State.markedPathPayoff defaultChild d mark n F p.2 (T p.1) ≠ 0}.encard : ℝ≥0∞) := by
  classical
  let P := {p : Root × List ι | p.1 ∈ A ∧
    State.markedPathPayoff defaultChild d mark n F p.2 (T p.1) ≠ 0}
  let g := fun p : Root × List ι => if p ∈ P then (1:ℝ≥0∞) else 0
  have hcard : (∑' p, g p) = (P.encard : ℝ≥0∞) := by
    let : MeasurableSpace (Root × List ι) := ⊤
    have hP : MeasurableSet P := trivial
    rw [← Measure.count_apply hP,
      show (Measure.count : Measure (Root × List ι)) = Measure.sum (fun i => Measure.dirac i) from rfl,
      Measure.sum_apply_of_countable]
    refine tsum_congr fun p => ?_
    rw [Measure.dirac_apply' p hP]
    by_cases hp : p ∈ P <;> simp [g,hp]
  rw [← hcard,tsum_prod']
  calc
    _ = ∑' r : Root, if r ∈ A then State.markedPathCount d mark n F (T r) else 0 := by
      rw [tsum_eq_sum (s := A) (by intro r hr; simp [hr])]
      exact Finset.sum_congr rfl fun r hr => by simp [hr]
    _ ≤ _ := by
      apply tsum_le_tsum
      intro r
      by_cases hr : r ∈ A
      · simp only [ite_eq_left hr]; rw [State.markedPathCount_eq_tsum_address defaultChild]
        apply tsum_le_tsum
        intro u
        by_cases hp : State.markedPathPayoff defaultChild d mark n F u (T r) = 0
        · simp [hp]
        · have hmem : (r,u) ∈ P := ⟨hr,hp⟩
          simp only [g,hmem,ite_true]
          unfold State.markedPathPayoff
          split_ifs
          · exact hF _
          · simp
      · simp [hr]



theorem exists_measurable_markedPath_family
    {E S M : Type*} [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace M]
    (update : S → E → S) (hupdate : Measurable (Function.uncurry update)) (s d : S)
    (mark : Step ℕ S × ℕ → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ℕ S => mark (ξ,i)))
    (A : Finset ℕ) (n m : ℕ)
    (F : (Fin (n+1) → S) × (Fin n → M) → ℝ≥0∞)
    (hF : Measurable F) (hunit : ∀ p, F p ≤ 1) :
    ∃ chosen : RootIndexed.StepField ℕ ℕ E → Fin m → ℕ × TreeNode ℕ,
      (∀ r, MeasurableSet[RootIndexed.stepFiltration (Root := ℕ) (α := ℕ) (X := E) n]
        {ω | chosen ω = r}) ∧
      (∀ ω i, (chosen ω i).2.length = n) ∧
      (∀ ω, Function.Injective (chosen ω)) ∧
      ∀ ω, (m:ℝ≥0∞) ≤ ∑ r ∈ A, State.markedPathCount d mark n F (stateTree update s (ω r)) →
        ∀ i, (chosen ω i).1 ∈ A ∧
          State.markedPathPayoff 0 d mark n F (chosen ω i).2
            (stateTree update s (ω (chosen ω i).1)) ≠ 0 := by
  let Ω := RootIndexed.StepField ℕ ℕ E
  let : MeasurableSpace Ω := RootIndexed.stepFiltration n
  let eligible : Ω → ℕ × TreeNode ℕ → Prop := fun ω p =>
    p.1 ∈ A ∧ State.markedPathPayoff 0 d mark n F p.2 (stateTree update s (ω p.1)) ≠ 0
  have hdepth (ω : Ω) (p) (hp : eligible ω p) : p.2.length = n := by
    by_contra h
    exact hp.2 (by simp [State.markedPathPayoff,h])
  have hE (p : ℕ × TreeNode ℕ) : MeasurableSet {ω | eligible ω p} := by
    by_cases hr : p.1 ∈ A
    · by_cases hn : p.2.length = n
      · have hm := (State.markedPathPayoff_measurable 0 d mark hmark n hF p.2)
        rw [hn] at hm
        have hcomp := hm.comp (rootIndexed_stateTree_measurable_at update hupdate s p.1 n)
        have he : {ω | eligible ω p} =
            (State.markedPathPayoff 0 d mark n F p.2 ∘
              fun w : Ω => stateTree update s (w p.1)) ⁻¹' ({0}:Set ℝ≥0∞)ᶜ := by
          ext ω; simp [eligible,hr]
        rw [he]
        exact (measurableSet_singleton (0:ℝ≥0∞)).compl.preimage hcomp
      · have he : {ω | eligible ω p} = ∅ := by
          ext ω
          simp [eligible,hr,State.markedPathPayoff,hn]
        rw [he]
        exact MeasurableSet.empty
    · simp [eligible,hr]
  obtain ⟨chosen,hfib,hdep,hinj,hchosen⟩ :=
    exists_measurable_depthFamily_of_encard n m eligible hE hdepth
  refine ⟨chosen,hfib,hdep,hinj,?_⟩
  intro ω hw
  apply hchosen ω
  have h := hw.trans (sum_markedPathCount_le_encard_eligible A 0 d mark n F hunit
    (fun r => stateTree update s (ω r)))
  exact_mod_cast h

theorem exists_markedPath_family_with_subtree_concentration
    {E S M : Type*} [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace M]
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (update : S → E → S) (hupdate : Measurable (Function.uncurry update)) (s d : S)
    (mark : Step ℕ S × ℕ → M)
    (hmark : ∀ i, Measurable (fun ξ : Step ℕ S => mark (ξ,i)))
    (A : Finset ℕ) (n m : ℕ) (hm : 0 < m)
    (F : (Fin (n+1) → S) × (Fin n → M) → ℝ≥0∞)
    (hF : Measurable F) (hunit : ∀ p, F p ≤ 1)
    (B : Set (StepField ℕ E)) (hB : MeasurableSet B) :
    let Ω := RootIndexed.StepField ℕ ℕ E
    let G : Set Ω := {ω | (m:ℝ≥0∞) ≤ ∑ r ∈ A, State.markedPathCount d mark n F (stateTree update s (ω r))}
    let q := (offspringFieldLaw μ B).toReal
    ∃ chosen : Ω → Fin m → ℕ × TreeNode ℕ,
      (∀ ω, Function.Injective (chosen ω)) ∧
      (∀ ω i, (chosen ω i).2.length = n) ∧
      (∀ ω ∈ G, ∀ i, (chosen ω i).1 ∈ A ∧
          State.markedPathPayoff 0 d mark n F (chosen ω i).2
            (stateTree update s (ω (chosen ω i).1)) ≠ 0) ∧
      RootIndexed.stepFieldLaw (Root := ℕ) μ
        (G ∩ {ω | (∑ r : Fin m, B.indicator (fun _ => (1:ℝ))
          (RootIndexed.selectedSubtreeStepFieldVector chosen ω r)) ≤ (m:ℝ)*q/4}) ≤
        RootIndexed.stepFieldLaw (Root := ℕ) μ G *
          ENNReal.ofReal (Real.exp (-((m:ℝ)*q/4))) := by
  dsimp only
  obtain ⟨chosen,hfiber,hdepth,hinj,hchosen⟩ :=
    exists_measurable_markedPath_family update hupdate s d mark hmark A n m F hF hunit
  refine ⟨chosen,hinj,hdepth,hchosen,?_⟩
  let : MeasurableSpace (RootIndexed.StepField ℕ ℕ E) := RootIndexed.stepFiltration n
  have hG : MeasurableSet {ω : RootIndexed.StepField ℕ ℕ E |
      (m:ℝ≥0∞) ≤ ∑ r ∈ A, State.markedPathCount d mark n F (stateTree update s (ω r))} := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ (fun r _ =>
      (State.markedPathCount_measurable d mark hmark n hF).comp
        (rootIndexed_stateTree_measurable_at update hupdate s r n))
  exact measure_selectedSubtreeEventCount_le_quarter_mean μ n m hm chosen
    (Set.to_countable _) hfiber hdepth hinj _ hG B hB

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
