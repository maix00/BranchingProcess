/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Convergence
public import BranchProc.Probability.Process.Tree.Line.Supremum
import BranchProc.Probability.Process.Tree.Line.Pasting
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

namespace BranchProc

/-!
# Optional sampling between lines

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `condLExp_optionalMass_le` and `condExp_optionalMass_le` give
  `E[W_M∣F_L]≤W_L` without expected-mass preservation or UI.
* `lintegral_optionalMass_mono`: `L' ≤ L` implies `E W_L ≤ E W_L'`.
* `supermartingale_optionalMass` requires no expected-mass preservation.
* `ae_tendsto_optionalMass` gives its finite a.s. limit along a sequence.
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
The non-preserving inequality and supermartingale convergence correspond to
Kyprianou, *Martingale convergence and the stopped branching random walk* (2000),
Lemma 5 and Corollary 8, pp. 411–413, DOI 10.1007/s004409900036.
No generation observability or path coverage is imposed.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Filter
open scoped _root_.ENNReal _root_.Topology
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

private lemma setLIntegral_mass_mono_of_precedes
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ t, RootIndexed.Line.Precedes (L t) (M t))
    {E : Set (Π k : ℕ, (Unit × (Fin k → α)) → Option S)}
    (hE : MeasurableSet[hL.measurableSpace] E) :
    (∫⁻ x in E, mass B M (readTree x) ∂State.pathKernel Q (some s.1)) ≤
      ∫⁻ x in E, mass B L (readTree x) ∂State.pathKernel Q (some s.1) := by
  let embed (t : List α → Option S) := fun n (p : Unit × (Fin n → α)) => t (List.ofFn p.2)
  have hembed (x : Π k : ℕ, (Unit × (Fin k → α)) → Option S) : embed (readTree x) = x := by
    funext n p
    exact State.stateAt_ofFn x n p
  let J t := if embed t ∈ E then L t else ∅
  let K t := if embed t ∈ E then M t else ∅
  have h0 := Tree.IsOptionalLine.const
    (Ω := Π k : ℕ, (Unit × (Fin k → α)) → Option S)
    (Tree.linePast initialInformation reproductionInformation)
    (ℓ := (∅ : Set (Unit × List α))) IsAntichain.empty
  have hJL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => J (readTree x)) := by
    simpa only [J, hembed] using hL.ite_of_precedes h0 (fun _ _ hu => hu.elim) hE
  have hKM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => K (readTree x)) := by
    have hEM := (hL.measurableSpace_mono hM (fun x => hle (readTree x))) E hE
    simpa only [K, hembed] using hM.ite_of_precedes h0 (fun _ _ hu => hu.elim) hEM
  have hi := lintegral_mass_mono_of_precedes Q B hB s hJL hKM (fun t => by
    by_cases ht : embed t ∈ E
    · simpa only [J, K, ht, ↓reduceIte] using hle t
    · simp only [J, K, ht, ↓reduceIte]
      exact RootIndexed.Line.Precedes.refl _)
  have hJ : (fun x => mass B J (readTree x)) = E.indicator (fun x => mass B L (readTree x)) := by
    funext x
    by_cases hx : x ∈ E <;> simp [mass, J, hembed, hx, Set.indicator]
  have hK : (fun x => mass B K (readTree x)) = E.indicator (fun x => mass B M (readTree x)) := by
    funext x
    by_cases hx : x ∈ E <;> simp [mass, K, hembed, hx, Set.indicator]
  rw [hJ, hK, lintegral_indicator hE.1, lintegral_indicator hE.1] at hi
  exact hi

private lemma condLExp_mass_le_of_precedes
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ t, RootIndexed.Line.Precedes (L t) (M t)) :
    (State.pathKernel Q (some s.1))⁻[(fun x => mass B M (readTree x)) | hL.measurableSpace]
      ≤ᵐ[State.pathKernel Q (some s.1)] fun x => mass B L (readTree x) := by
  let P := State.pathKernel Q (some s.1)
  apply ae_le_of_ae_le_trim
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (μ := P.trim hL.measurableSpace_le) (measurable_condLExp _ _ _)
  intro E hE hEf
  rw [setLIntegral_condLExp_trim hL.measurableSpace_le P (fun x => mass B M (readTree x)) hE,
    setLIntegral_trim hL.measurableSpace_le
      (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density hL) hE]
  exact setLIntegral_mass_mono_of_precedes Q B hB s hL hM hle hE

/-- Conditional mass decreases at later arbitrary optional lines, without
expected-mass preservation or UI. The order holds only almost surely under
the original law. This is the ordered-line inequality underlying Kyprianou
(2000), Lemma 5 and Corollary 8, DOI 10.1007/s004409900036. -/
theorem condLExp_optionalMass_le
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ᵐ x ∂State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x))) :
    (State.pathKernel Q (some s.1))⁻[(fun x => mass B M (readTree x)) | hL.measurableSpace]
      ≤ᵐ[State.pathKernel Q (some s.1)] fun x => mass B L (readTree x) := by
  let J t := RootIndexed.Line.supremum (fun b : Bool => if b then M t else L t)
  have hJ : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => J (readTree x)) :=
    Tree.IsOptionalLine.supremum (fun b : Bool => by cases b <;> assumption)
  have he := supremum_mass_eq_ae B hM.isLine hle
  exact (condLExp_congr_ae (mΩ := hL.measurableSpace) he).symm.le.trans
    (condLExp_mass_le_of_precedes Q B hB s hL hJ
      (fun t => RootIndexed.Line.precedes_supremum
        (fun b : Bool => if b then M t else L t) false))

/-- Bochner form of the same conditional mass inequality. Integrability is
derived from normalized local bias and optionality, not assumed as a moment. -/
theorem condExp_optionalMass_le
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ᵐ x ∂State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x))) :
    (State.pathKernel Q (some s.1))[(fun x => (mass B M (readTree x)).toReal) |
      hL.measurableSpace] ≤ᵐ[State.pathKernel Q (some s.1)] fun x => (mass B L (readTree x)).toReal := by
  have hML := (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density hL).mono
    hL.measurableSpace_le le_rfl
  have hMM := (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density hM).mono
    hM.measurableSpace_le le_rfl
  have hfL : (∫⁻ x, mass B L (readTree x) ∂State.pathKernel Q (some s.1)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [lintegral_mass_path_eq_tree Q B hB s.1 hL]
      exact lintegral_optionalMass_le_one Q B hB s hL)
  have hfM : (∫⁻ x, mass B M (readTree x) ∂State.pathKernel Q (some s.1)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [lintegral_mass_path_eq_tree Q B hB s.1 hM]
      exact lintegral_optionalMass_le_one Q B hB s hM)
  filter_upwards [condLExp_optionalMass_le Q B hB s hL hM hle,
    toReal_condLExp hL.measurableSpace hMM.aemeasurable hfM,
    ae_lt_top hML hfL] with x hx he hfin
  rw [← he]
  exact ENNReal.toReal_mono hfin.ne hx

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

/-- Mass along increasing arbitrary optional lines is a native nonnegative
supermartingale. Expected mass preservation and weighted dissection are not
required; integrability follows from the existing entrance bound. -/
theorem supermartingale_optionalMass
    {I : Type*} [Preorder I]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : I → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t)) :
    Supermartingale (fun i x => (mass B (L i) (readTree x)).toReal)
      (Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x)))
      (State.pathKernel Q (some s.1)) := by
  refine ⟨fun i => ?_, fun {i j} hij => ?_, fun i => ?_⟩
  · exact (measurable_optionalMass B hB.measurableSet_domain
      hB.measurable_density (hL i)).ennreal_toReal.stronglyMeasurable
  · exact condExp_optionalMass_le Q B hB s (hL i) (hL j)
      (Eventually.of_forall fun x => hmono i j hij (readTree x))
  · apply integrable_toReal_of_lintegral_ne_top
      ((measurable_optionalMass B hB.measurableSet_domain hB.measurable_density (hL i)).mono
        (hL i).measurableSpace_le le_rfl).aemeasurable
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [lintegral_mass_path_eq_tree Q B hB s.1 (hL i)]
    exact lintegral_optionalMass_le_one Q B hB s (hL i)

/-- Increasing optional lines have an a.s. finite mass limit even if
expected mass is lost. This is the supermartingale part of Kyprianou (2000),
Corollary 8. Neither weighted dissection nor global UI is required. -/
theorem ae_tendsto_optionalMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain)
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t)) :
    let F := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
    let W := fun i x => (mass B (L i) (readTree x)).toReal
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto (fun i => W i x) atTop
      (𝓝 (F.limitProcess W (State.pathKernel Q (some s.1)) x)) := by
  intro F W
  let P := State.pathKernel Q (some s.1)
  have hm := supermartingale_optionalMass Q B hB s hL hmono
  have heLp n : eLpNorm (W n) 1 P ≤ 1 := by
    have hmeas := (measurable_optionalMass B hB.measurableSet_domain hB.measurable_density
      (hL n)).mono (hL n).measurableSpace_le le_rfl
    have hi : (∫⁻ x, mass B (L n) (readTree x) ∂P) ≤ 1 := by
      have he := lintegral_optionalMass_le_one Q B hB s (hL n)
      have ht := measurable_mass_tree Q B hB (hL n)
      rw [State.treeKernel, Kernel.map_apply _ (by fun_prop), lintegral_map ht (by fun_prop)] at he
      exact he
    have hf := ae_lt_top hmeas (ne_top_of_le_ne_top ENNReal.one_ne_top hi)
    have hnorm : (fun x => ‖W n x‖) = W n := by
      funext x
      exact Real.norm_of_nonneg ENNReal.toReal_nonneg
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable n), hnorm,
      integral_toReal hmeas.aemeasurable hf]
    exact ENNReal.ofReal_toReal_le.trans hi
  have ht := hm.neg.ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le fun n => by simpa only [Pi.neg_apply, eLpNorm_neg] using heLp n)
      ENNReal.one_lt_top)
  filter_upwards [ht, F.limitProcess_neg (P := P) W] with x hx he
  change Tendsto (fun i => -W i x) atTop (𝓝 (F.limitProcess (-W) P x)) at hx
  change F.limitProcess (-W) P x = -F.limitProcess W P x at he
  have hneg := hx.neg
  simpa only [he, neg_neg] using hneg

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
  refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
  · exact (measurable_optionalMass B hB.measurableSet_domain
      hB.measurable_density (hL i)).ennreal_toReal.stronglyMeasurable
  · exact condExp_optionalMass Q B hB s (hL i) (hL j) (Eventually.of_forall (fun x => hmono i j hij (readTree x))) (hmean j)


end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
