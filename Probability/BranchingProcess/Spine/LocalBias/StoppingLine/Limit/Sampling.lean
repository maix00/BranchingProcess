/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Convergence
public import Probability.Process.Tree.Line.Supremum
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Optional sampling between lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `lintegral_optionalMass_mono`: `L' ≤ L` implies `E W_L ≤ E W_L'`.
* `martingale_optionalMass` gives the native mass martingale along any
  increasing family of mean-preserving optional lines, on any index preorder.
* `condExp_optionalMass`: if `L' ≤ L` and `E W_L=1`, then
  `E[W_L | F_L'] = W_L'`, for arbitrary optional lines.

This extends Biggins–Kyprianou, *Measure change in multitype branching*
(2004), Lemma 14.4, p. 579, DOI 10.1239/aap/1086957585, from simple to arbitrary
optional lines and from harmonic weights to admissible local family bias.
The order is required only almost surely under the original law.
Earlier-line expectation preservation is derived, not assumed. Native conditional-expectation tower and continuity of set integrals
under the already proved `L¹` truncation limit supply the sampling identity.
No generation observability or path coverage is imposed.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open Classical MeasureTheory Combinatorics.Branching Combinatorics.UlamHarris Finset Filter
open scoped ENNReal Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x
set_option backward.isDefEq.respectTransparency false

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma measurable_mass_tree
    (Q : Kernel S (Step α S)) (B : LocalBias S α) (hB : B.IsAdmissible Q)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) : Measurable (mass B L) := by
  apply measurable_mass B hB.measurableSet_domain hB.measurable_density
  intro u
  have hm := (hL.toIsRandomLine.measurableSet_mem ((), u)).preimage
    (show Measurable (fun t : List α → Option S => fun n (p : Unit × (Fin n → α)) =>
      t (List.ofFn p.2)) from by fun_prop)
  change MeasurableSet {t : List α → Option S |
    ((), u) ∈ L (fun v => t (List.ofFn v.get))} at hm
  simpa only [List.ofFn_get] using hm

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma lintegral_mass_path_eq_tree
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : S)
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    (∫⁻ x, mass B L (readTree x) ∂State.pathKernel Q (some s)) =
      ∫⁻ t, mass B L t ∂State.treeKernel Q (some s) := by
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop),
    lintegral_map (measurable_mass_tree Q B hB hL) (by fun_prop)]
  rfl

/-- Expected optional-line mass decreases along ancestral precedence. This is
spine-entrance monotonicity, not a pointwise comparison of the random masses. -/
private lemma lintegral_mass_mono_of_precedes
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ t, RootIndexed.Line.Precedes (L t) (M t)) :
    (∫⁻ x, mass B M (readTree x) ∂State.pathKernel Q (some s.1)) ≤
      ∫⁻ x, mass B L (readTree x) ∂State.pathKernel Q (some s.1) := by
  rw [lintegral_mass_path_eq_tree Q B hB s.1 hM,
    lintegral_mass_path_eq_tree Q B hB s.1 hL,
    lintegral_optionalMass_eq Q B hB s hM, lintegral_optionalMass_eq Q B hB s hL]
  apply measure_mono_ae
  filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
  intro hhit
  obtain ⟨f, ⟨hf, hc⟩, _⟩ := ht
  obtain ⟨v, hv, hvtag⟩ := hhit
  have hvc : v ∈ distinguishedNodes t := hvtag
  rw [hc] at hvc
  obtain ⟨n, rfl⟩ := hvc
  obtain ⟨⟨r, u⟩, hu, hanc⟩ := hle _ ((), lineagePrefix f n) hv
  have hlen : u.length ≤ n := by simpa using hanc.2.length_le
  have heq : u = lineagePrefix f u.length :=
    (List.prefix_of_prefix_length_le hanc.2
      (lineagePrefix_prefix f hlen) (by simp)).eq_of_length (by simp)
  refine ⟨u, ?_, ?_⟩
  · cases r
    exact hu
  · change u ∈ distinguishedNodes t
    rw [hc, heq]
    exact Set.mem_range_self _

/-- Biggins–Kyprianou (2004), Lemma 14.4, for arbitrary optional lines and
admissible local bias. The later line's mean-one assumption is indispensable;
the earlier line's mean-one property follows and is not an extra premise. -/
private lemma condExp_mass_of_precedes
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ t, RootIndexed.Line.Precedes (L t) (M t))
    (hmean : (∫⁻ x, mass B M (readTree x) ∂State.pathKernel Q (some s.1)) = 1) :
    (State.pathKernel Q (some s.1))[
      (fun x => (mass B M (readTree x)).toReal) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)] fun x => (mass B L (readTree x)).toReal := by
  let P := State.pathKernel Q (some s.1)
  let X n x := (mass B (fun t => RootIndexed.Line.truncate (L t) n) (readTree x)).toReal
  let Z n x := (mass B (fun t => RootIndexed.Line.truncate (M t) n) (readTree x)).toReal
  let Y x := (mass B L (readTree x)).toReal
  let V x := (mass B M (readTree x)).toReal
  have hmeanL : (∫⁻ x, mass B L (readTree x) ∂P) = 1 := by
    apply le_antisymm
    · rw [lintegral_mass_path_eq_tree Q B hB s.1 hL]
      exact lintegral_optionalMass_le_one Q B hB s hL
    · rw [← hmean]
      exact lintegral_mass_mono_of_precedes Q B hB s hL hM hle
  have hmY := measurable_optionalMass B hB.measurableSet_domain hB.measurable_density hL
  have hmV := measurable_optionalMass B hB.measurableSet_domain hB.measurable_density hM
  have hiY : Integrable Y P := integrable_toReal_of_lintegral_ne_top
    (hmY.mono hL.measurableSpace_le le_rfl).aemeasurable (hmeanL.trans_ne ENNReal.one_ne_top)
  have hiV : Integrable V P := integrable_toReal_of_lintegral_ne_top
    (hmV.mono hM.measurableSpace_le le_rfl).aemeasurable (hmean.trans_ne ENNReal.one_ne_top)
  have hXL := tendsto_eLpNorm_one_truncateMass Q B hB s hL hmeanL
  have hZM := tendsto_eLpNorm_one_truncateMass Q B hB s hM hmean
  have hmspace := hL.measurableSpace_mono hM (fun x => hle (readTree x))
  have hcond n : P[Z n | hL.measurableSpace] =ᵐ[P] X n := by
    have hLcond := condExp_totalWeight Q B hB s hL n
    have hMcond := condExp_totalWeight Q B hB s hM n
    refine (condExp_congr_ae (m := hL.measurableSpace) hMcond).symm.trans ?_
    exact (condExp_condExp_of_le hmspace hM.measurableSpace_le).trans hLcond
  have hiX n : Integrable (X n) P :=
    integrable_condExp.congr (condExp_totalWeight Q B hB s hL n)
  have hiZ n : Integrable (Z n) P :=
    integrable_condExp.congr (condExp_totalWeight Q B hB s hM n)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hL.measurableSpace_le hiV
    (fun _ _ _ => hiY.integrableOn) _ hmY.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  intro E hE hEf
  have hXE := tendsto_setIntegral_of_L1' Y (Eventually.of_forall hiX) hXL E
  have hZE := tendsto_setIntegral_of_L1' V (Eventually.of_forall hiZ) hZM E
  have he n : (∫ x in E, X n x ∂P) = ∫ x in E, Z n x ∂P := by
    calc
      _ = ∫ x in E, P[Z n | hL.measurableSpace] x ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hcond n).symm)
      _ = _ := setIntegral_condExp hL.measurableSpace_le (hiZ n) hE
  exact tendsto_nhds_unique_of_eventuallyEq hXE hZE (Eventually.of_forall he)

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma supremum_mass_eq_ae
    {P : Measure (Π k : ℕ, (Unit × (Fin k → α)) → Option S)}
    (B : LocalBias S α)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hM : ∀ x, RootIndexed.IsLine (M (readTree x)))
    (hle : ∀ᵐ x ∂P, RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x))) :
    (fun x => mass B (fun t => RootIndexed.Line.supremum
      (fun b : Bool => if b then M t else L t)) (readTree x)) =ᵐ[P]
      fun x => mass B M (readTree x) := by
  filter_upwards [hle] with x hx
  have he := RootIndexed.Line.supremum_eq_of_forall_precedes
    (fun b : Bool => if b then M (readTree x) else L (readTree x)) true (by simpa using hM x)
    (fun b : Bool => by
      cases b
      · exact hx
      · exact RootIndexed.Line.Precedes.refl _)
  simp only [↓reduceIte] at he
  unfold mass
  apply tsum_congr
  intro u
  simp only [he]

/-- Expected optional-line mass decreases under almost-sure ancestral order.
No changed-law null-set assumption is used: transport the optional supremum's
mass under the original law. -/
theorem lintegral_optionalMass_mono
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ᵐ x ∂State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x))) :
    (∫⁻ x, mass B M (readTree x) ∂State.pathKernel Q (some s.1)) ≤
      ∫⁻ x, mass B L (readTree x) ∂State.pathKernel Q (some s.1) := by
  let J t := RootIndexed.Line.supremum (fun b : Bool => if b then M t else L t)
  have hJ : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => J (readTree x)) :=
    Tree.IsOptionalLine.supremum (fun b : Bool => by cases b <;> assumption)
  have he := supremum_mass_eq_ae B hM.isLine hle
  rw [← lintegral_congr_ae he]
  exact lintegral_mass_mono_of_precedes Q B hB s hL hJ
    (fun t => RootIndexed.Line.precedes_supremum (fun b : Bool => if b then M t else L t) false)

/-- Biggins–Kyprianou (2004), Lemma 14.4, for arbitrary optional lines ordered
only almost surely under the original law. The later line has mean one;
earlier mean preservation follows. No completion or global absolute continuity
of the biased tree law is required. -/
theorem condExp_optionalMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ᵐ x ∂State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x)))
    (hmean : (∫⁻ x, mass B M (readTree x) ∂State.pathKernel Q (some s.1)) = 1) :
    (State.pathKernel Q (some s.1))[
      (fun x => (mass B M (readTree x)).toReal) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)] fun x => (mass B L (readTree x)).toReal := by
  let J t := RootIndexed.Line.supremum (fun b : Bool => if b then M t else L t)
  have hJ : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => J (readTree x)) :=
    Tree.IsOptionalLine.supremum (fun b : Bool => by cases b <;> assumption)
  have he := supremum_mass_eq_ae B hM.isLine hle
  have hmeanJ : (∫⁻ x, mass B J (readTree x) ∂State.pathKernel Q (some s.1)) = 1 :=
    (lintegral_congr_ae he).trans hmean
  exact (condExp_congr_ae (m := hL.measurableSpace)
    (he.mono fun _ h => congrArg ENNReal.toReal h)).symm.trans
      (condExp_mass_of_precedes Q B hB s hL hJ
        (fun t => RootIndexed.Line.precedes_supremum
          (fun b : Bool => if b then M t else L t) false) hmeanJ)

/-- The mass along any ancestrally increasing family of mean-preserving
optional lines is a native martingale in the existing stopped-line filtration.
The index preorder is arbitrary; generation observability is not required. -/
theorem martingale_optionalMass
    {I : Type*} [Preorder I]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : I → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hmean : ∀ i, (∫⁻ x, mass B (L i) (readTree x) ∂State.pathKernel Q (some s.1)) = 1) :
    Martingale (fun i x => (mass B (L i) (readTree x)).toReal)
      (Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x)))
      (State.pathKernel Q (some s.1)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · exact (measurable_optionalMass B hB.measurableSet_domain
      hB.measurable_density (hL i)).ennreal_toReal.stronglyMeasurable
  · exact condExp_optionalMass Q B hB s (hL i) (hL j) (Eventually.of_forall (fun x => hmono i j hij (readTree x))) (hmean j)


end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
