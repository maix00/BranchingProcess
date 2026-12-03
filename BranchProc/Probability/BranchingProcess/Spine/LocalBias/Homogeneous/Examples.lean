/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.Degeneracy

namespace BranchProc

/-!
# Physical supercriticality need not preserve positive-weight rays

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.exists_supercritical_normalized_no_weightedRay`:
  an actual homogeneous probability law has exactly two physical children,
  unit expected total weight, measurable supported weights, and nevertheless
  no infinite positive-weight ray almost surely. Thus physical supercriticality
  and normalization, even together, cannot replace the positive-weight count
  condition when zero weights are permitted.

The counterexample concerns the hypotheses of the generalization of
A. E. Kyprianou, *Martingale convergence and the stopped branching random walk*
(2000), Theorem 9, p. 414, DOI 10.1007/s004409900036. It is not a counterexample
to that theorem's strictly positive additive weights. Each physical family has
two children. With probability one half only its first child has weight two;
otherwise both weights are zero. The existing positive-log-drift degeneracy
proof and a deterministic product lower bound prove extinction of weighted
rays in the actual state law, without a parallel survival process.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter _root_.Finset _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false

private def family (b : Bool) : Step Bool Bool := fun _ => some b
private noncomputable def exampleLaw : Measure (Step Bool Bool) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (family false) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (family true)
private noncomputable def factors (ξ : Step Bool Bool) (i : Bool) : ℝ≥0∞ :=
  if i = false ∧ ξ false = some true then 2 else 0
private instance : IsProbabilityMeasure exampleLaw := by
  constructor
  norm_num [exampleLaw, add_apply, ENNReal.inv_two_add_inv_two]

private lemma factors_measurable (i : Bool) : Measurable (factors · i) :=
  measurable_of_countable _

private lemma integral_example (f : Step Bool Bool → ℝ) :
    (∫ ξ, f ξ ∂exampleLaw) = (f (family false) + f (family true)) / 2 := by
  rw [exampleLaw, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

private lemma mass_example : (∫⁻ ξ, ∑' i, factors ξ i ∂exampleLaw) = 1 := by
  norm_num [exampleLaw, lintegral_add_measure, lintegral_smul_measure,
    tsum_fintype, factors, family]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma support_example : ∀ᵐ ξ ∂exampleLaw, ∀ i,
    factors ξ i ≠ 0 → ∃ t, ξ i = some t := by
  apply ae_of_all
  intro ξ i hi
  have he : i = false ∧ ξ false = some true := by
    by_contra hn
    simp [factors, hn] at hi
  exact ⟨true, he.1 ▸ he.2⟩

private lemma positive_product (n : ℕ) (z : Fin n → Bool)
    (H : Π k : Iic n, (Unit × (Fin k.1 → Bool)) → Option Bool)
    (h : addressWeight (ofFamilyDensity factors) n z H ≠ 0) :
    1 ≤ addressWeight (ofFamilyDensity factors) n z H := by
  induction n with
  | zero => simp [addressWeight]
  | succ n ih =>
    change _ * _ ≠ 0 at h
    have hp := ih _ _ (left_ne_zero_of_mul h)
    have hs := right_ne_zero_of_mul h
    have hstep : 1 ≤ stepWeight (ofFamilyDensity factors)
        (H ⟨n, by simp⟩ ((), Fin.init z))
        (fun j => H ⟨n+1, by simp⟩ ((), Fin.snoc (Fin.init z) j)) (z (Fin.last n)) := by
      generalize H ⟨n, by simp⟩ ((), Fin.init z) = o at hs ⊢
      cases o with
      | none => simp [stepWeight] at hs
      | some a =>
        simp only [stepWeight, Option.elim_some, ofFamilyDensity, Set.mem_univ, ite_true] at hs ⊢
        unfold factors at hs ⊢
        split_ifs with hh
        · norm_num
        · simp [hh] at hs
    change 1 ≤ _ * _
    simpa only [one_mul] using mul_le_mul hp hstep zero_le zero_le

private lemma no_ray : ∀ᵐ x ∂State.pathKernel (Kernel.const Bool exampleLaw) (some false),
    ∀ f : ℕ → Bool, ∃ n, addressWeight (ofFamilyDensity factors)
      (lineagePrefix f n).length (lineagePrefix f n).get
      (State.treeHistory (lineagePrefix f n).length (fun u => State.stateAt ((), u) x)) = 0 := by
  have hlog : (∑' i, ∫⁻ ξ, factors ξ i * ENNReal.ofReal |Real.log (factors ξ i).toReal|
      ∂exampleLaw) < ∞ := by
    norm_num [tsum_fintype, exampleLaw, lintegral_add_measure,
      lintegral_smul_measure, factors, family]
    exact ENNReal.mul_lt_top (by norm_num)
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
  have hm : (∑' i, ∫ ξ, (factors ξ i).toReal * Real.log (factors ξ i).toReal ∂exampleLaw) =
      Real.log 2 := by
    rw [tsum_fintype]
    simp only [Fintype.sum_bool]
    rw [integral_example, integral_example]
    norm_num [factors, family]
  have hz := ae_limsup_totalWeight_eq_zero_of_positive_homogeneous_logMean
    exampleLaw factors factors_measurable mass_example support_example hlog
    (hm ▸ Real.log_pos (by norm_num)) false
  have hread : Measurable (fun x : Π k : ℕ, (Unit × (Fin k → Bool)) → Option Bool =>
      fun u => State.stateAt ((), u) x) := by simp only [State.stateAt]; fun_prop
  rw [State.treeKernel, Kernel.map_apply _ (by fun_prop)] at hz
  have hx := ae_of_ae_map hread.aemeasurable hz
  filter_upwards [hx] with x ht f
  by_contra hn
  push Not at hn
  have hb n : (1 : ℝ≥0∞) ≤ totalWeight (ofFamilyDensity factors) n (State.treeHistory n
      (fun u => State.stateAt ((), u) x)) := by
    have hp := positive_product _ _ _ (hn n)
    have hi := le_tsum (fun z : Fin (lineagePrefix f n).length → Bool =>
      addressWeight (ofFamilyDensity factors) _ z (State.treeHistory _
        (fun u => State.stateAt ((), u) x))) (lineagePrefix f n).get
    change _ ≤ totalWeight (ofFamilyDensity factors) (lineagePrefix f n).length
      (State.treeHistory (lineagePrefix f n).length (fun u => State.stateAt ((), u) x)) at hi
    exact (length_lineagePrefix f n) ▸ (hp.trans hi)
  change limsup (fun n => totalWeight (ofFamilyDensity factors) n (State.treeHistory n
    (fun u => State.stateAt ((), u) x))) atTop = 0 at ht
  have hfreq : ∃ᶠ n : ℕ in atTop, (1 : ℝ≥0∞) ≤
      totalWeight (ofFamilyDensity factors) n
        (State.treeHistory n (fun u => State.stateAt ((), u) x)) :=
    (Eventually.of_forall hb).frequently
  have hl := le_limsup_of_frequently_le hfreq
  rw [ht] at hl
  exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1)) hl

/-- Physical supercriticality and unit expected weight may coexist with
almost-sure extinction of every positive-weight ray if zero weights are allowed. -/
theorem exists_supercritical_normalized_no_weightedRay :
    ∃ (μ : Measure (Step Bool Bool)) (hμ : IsProbabilityMeasure μ),
      letI := hμ
      ∃ r : Step Bool Bool → Bool → ℝ≥0∞, (∀ i, Measurable (r · i)) ∧
      (∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t) ∧
      (∫⁻ ξ, ∑' i, if ξ i = none then (0 : ℝ≥0∞) else 1 ∂μ) = 2 ∧
      (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1 ∧
      (∀ᵐ x ∂State.pathKernel (Kernel.const Bool μ) (some false),
        ∀ f : ℕ → Bool, ∃ n, addressWeight (ofFamilyDensity r)
          (lineagePrefix f n).length (lineagePrefix f n).get
          (State.treeHistory (lineagePrefix f n).length (fun u => State.stateAt ((), u) x)) = 0) := by
  refine ⟨exampleLaw, inferInstance, factors, factors_measurable, support_example, ?_, mass_example, no_ray⟩
  norm_num [exampleLaw, lintegral_add_measure, lintegral_smul_measure,
    tsum_fintype, family]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
