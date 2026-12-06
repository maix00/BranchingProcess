/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Combinatorics.BranchingWalk.Step.Potential.Affine
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.Map
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

namespace BranchProc
/-!
# Relative family weight at a distinguished child

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk`:

* `relativeSpinalWeight` is `log(∑ exp(−X_j))+X_i`.
* `relativeSpinalWeight_measurable` and
  `relativeSpinalWeight_measurable_fixedSlot` give joint and fixed-slot measurability.
* `relativeSpinalWeight_nonneg` and `ae_relativeSpinalWeight_nonneg` give
  nonnegativity at a present finite-weight child and under normalized bias.
* `relativeSpinalWeight_affine` removes a common scalar shift from the score.
* `relativeSpinalWeight_map` identifies scores under measurable mark interpretation.
* `relativeSpinalWeight_map_add` identifies the same score in offspring-state
  positions y_j=x+φ(e_j), with no reproductive moment beyond finite realized weight.

* `relativeSiblingWeight` is the nonnegative relative sum over the other
  children, allowing zero and infinity without totalizing its logarithm.
* `one_add_relativeSiblingWeight` proves `1+S=exp(B)` at present finite-weight
  children, with `B=relativeSpinalWeight`.
* `relativeSiblingWeight_cutoff_iff` and `log_relativeSiblingWeight_cutoff_iff`
  prove the exact source cutoff `log S≤R ↔ B≤log(1+exp R)`; the former uses
  the equivalent `S≤exp R`. The logarithm of zero is the native EReal bottom.
* `relativeSiblingWeight_measurable_fixedSlot` and
  `relativeSiblingWeight_measurable` give the observation's measurability.
* `siblingPotentialWeight_le_of_cutoff` converts `S≤K` to the actual sibling
  weight budget `∑_(j≠i)w_j≤K w_i`, without finite-total-weight assumptions.
* `ae_relativeSiblingWeight_cutoff_iff` transfers the exact cutoff under the
  existing joint bias from raw a.e. finite weight, without normalization.
* `measure_relativeSiblingWeight_tail_le` bounds the original sibling-log tail
  by the strict all-family relative-log tail, using the same threshold R.
  The sibling tail is non-strict, as in source (3.7).

This is the reproductive observation of B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, (1.9) and proof of Lemma 3.4,
pp.10–11. It is an observation of the existing joint bias, not a tail condition
or a second family interface. The all-family logarithm and siblings-only
logarithm are not equal; their exact threshold relation is retained here. Existing declarations are
moved out of the
quadratic-tail assumption modules without aliases or duplicate proofs.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open scoped _root_.ENNReal _root_.Classical
variable {ι X : Type*} [Countable ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace X]
/-- Relative exponential family weight seen from the distinguished child. -/
noncomputable def relativeSpinalWeight (φ : Potential X) (p : Step ι X × ι) : ℝ :=
  logTotalPotentialWeight φ p.1 + p.1.potentialValue' φ p.2

theorem relativeSpinalWeight_measurable (φ : Potential X) :
    Measurable (relativeSpinalWeight (ι := ι) φ) :=
  ((logTotalPotentialWeight_measurable φ).comp measurable_fst).add
    (measurable_from_prod_countable_left (fun i => Step.potentialValue'_measurable φ i))

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The selected child's own positive weight is one summand of the total;
the relative reproductive mark is therefore nonnegative at every finite-weight
family with that child present. -/
theorem relativeSpinalWeight_nonneg (φ : Potential X) (p : Step ι X × ι)
    (hfinite : totalPotentialWeight φ (-1) p.1 ≠ ∞) (hs : survive p.1 p.2) :
    0 ≤ relativeSpinalWeight φ p := by
  have hw : ENNReal.ofReal (Real.exp (-p.1.potentialValue' φ p.2)) ≤
      totalPotentialWeight φ (-1) p.1 := by
    simpa only [totalPotentialWeight, realizedPotentialWeight, hs, ↓reduceIte, neg_one_mul] using
      (le_tsum (realizedPotentialWeight φ (-1) p.1) p.2)
  have hr : Real.exp (-p.1.potentialValue' φ p.2) ≤
      (totalPotentialWeight φ (-1) p.1).toReal := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono hfinite hw
  have hp : 0 < (totalPotentialWeight φ (-1) p.1).toReal :=
    (Real.exp_pos _).trans_le hr
  have hl := (Real.le_log_iff_exp_le hp).mpr hr
  change 0 ≤ Real.log (totalPotentialWeight φ (-1) p.1).toReal +
    p.1.potentialValue' φ p.2
  linarith

theorem ae_relativeSpinalWeight_nonneg (φ : Potential X) (μ : Measure (Step ι X))
    (hboundary : HasBoundaryNormalization φ μ) :
    ∀ᵐ p ∂tiltedFamilyChildLaw φ (-1) μ, 0 ≤ relativeSpinalWeight φ p := by
  have hfinite := ae_tiltedFamilyChildLaw_fst φ (-1) μ
    (hboundary.ae_totalPotentialWeight_ne_top φ μ)
  filter_upwards [hfinite,
    ae_tiltedFamilyChildLaw_survive φ (-1) μ] with p hp hs
  exact relativeSpinalWeight_nonneg φ p hp hs

/-- The affine shift cancels in the relative family/child observation. -/
theorem relativeSpinalWeight_affine {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (a b : ℝ) (p : Step ι X × ι)
    (hfinite : totalPotentialWeight φ (-a) p.1 ≠ ∞) (hs : survive p.1 p.2) :
    relativeSpinalWeight (φ.affine a b) p =
      Real.log (totalPotentialWeight φ (-a) p.1).toReal +
        a * p.1.potentialValue' φ p.2 := by
  have hzero : totalPotentialWeight φ (-a) p.1 ≠ 0 :=
    totalPotentialWeight_ne_zero_of_nonempty φ (-a) p.1 ⟨p.2, hs⟩
  have hr : 0 < (totalPotentialWeight φ (-a) p.1).toReal :=
    ENNReal.toReal_pos hzero hfinite
  obtain ⟨x, hx⟩ := hs
  simp only [relativeSpinalWeight, logTotalPotentialWeight, totalPotentialWeight_affine,
    neg_one_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Real.log_mul (Real.exp_ne_zero _) hr.ne', Real.log_exp,
    Step.potentialValue', Step.potentialAt?, hx, Option.map_some, Option.getD_some,
    Potential.affine_apply]
  ring


omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Fixed-slot observations need no measurable structure on the index type. -/
theorem relativeSpinalWeight_measurable_fixedSlot (φ : Potential X) (i : ι) :
    Measurable (fun ξ : Step ι X => relativeSpinalWeight φ (ξ,i)) :=
  (logTotalPotentialWeight_measurable φ).add (Step.potentialValue'_measurable φ i)

theorem relativeSpinalWeight_map {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (φ : Potential Y) (f : X → Y) (hf : Measurable f) (ξ : Step ι X) (i : ι) :
    relativeSpinalWeight φ (ξ.map f, i) = relativeSpinalWeight (φ.comp f hf) (ξ,i) := by
  simp only [relativeSpinalWeight, logTotalPotentialWeight, totalPotentialWeight_map φ f hf,
    Step.potentialValue'_map φ f hf]

theorem relativeSpinalWeight_map_add {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (x : ℝ) (ξ : Step ι X) (i : ι)
    (hfinite : totalPotentialWeight φ (-1) ξ ≠ ∞) (hs : survive ξ i) :
    relativeSpinalWeight realPotential (ξ.map (fun e => x + φ e), i) =
      relativeSpinalWeight φ (ξ,i) := by
  have hf : Measurable (fun e => x + φ e) := measurable_const.add φ.measurable_toFun
  rw [relativeSpinalWeight_map realPotential _ hf]
  have he : realPotential.comp (fun e => x + φ e) hf = φ.affine 1 x := by
    ext e
    simp only [Potential.comp_apply, realPotential_apply, Potential.affine_apply, one_mul]
    exact add_comm _ _
  rw [he, relativeSpinalWeight_affine φ 1 x (ξ,i) (by simpa using hfinite) hs]
  simp only [one_mul, relativeSpinalWeight, logTotalPotentialWeight]

noncomputable def relativeSiblingWeight {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (p.1.potentialValue' φ p.2)) *
    ∑' j, if j = p.2 then 0 else realizedPotentialWeight φ (-1) p.1 j

private theorem child_cancel {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (ξ : Step ι X) (i : ι) (hs : survive ξ i) :
    ENNReal.ofReal (Real.exp (ξ.potentialValue' φ i)) *
      realizedPotentialWeight φ (-1) ξ i = 1 := by
  simp only [realizedPotentialWeight, hs, ite_true, neg_one_mul]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

theorem one_add_relativeSiblingWeight {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2)
    (hf : totalPotentialWeight φ (-1) p.1 ≠ ∞) :
    1 + relativeSiblingWeight φ p = ENNReal.ofReal (Real.exp (relativeSpinalWeight φ p)) := by
  let a := ENNReal.ofReal (Real.exp (p.1.potentialValue' φ p.2))
  have hw : a * totalPotentialWeight φ (-1) p.1 =
      1 + relativeSiblingWeight φ p := by
    unfold totalPotentialWeight
    rw [tsum_eq_add_tsum_ite p.2, mul_add, child_cancel φ p.1 p.2 hs]
    rfl
  rw [← hw, totalPotentialWeight_eq_relative_exp_mul φ (-1) p.1 p.2 hs hf]
  simp only [neg_one_mul, sub_neg_eq_add]
  rw [mul_left_comm, child_cancel φ p.1 p.2 hs, mul_one]
  rfl

theorem relativeSiblingWeight_cutoff_iff {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2)
    (hf : totalPotentialWeight φ (-1) p.1 ≠ ∞) (R : ℝ) :
    relativeSiblingWeight φ p ≤ ENNReal.ofReal (Real.exp R) ↔
      relativeSpinalWeight φ p ≤ Real.log (1 + Real.exp R) := by
  have hpos : 0 < 1 + Real.exp R := by positivity
  have hexp : relativeSpinalWeight φ p ≤ Real.log (1 + Real.exp R) ↔
      Real.exp (relativeSpinalWeight φ p) ≤ 1 + Real.exp R := by
    rw [← Real.exp_le_exp, Real.exp_log hpos]
  rw [hexp, ← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 + Real.exp R),
    ← one_add_relativeSiblingWeight φ p hs hf, ENNReal.ofReal_add (by positivity : 0 ≤ (1:ℝ)) (Real.exp_pos R).le]
  simp only [ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).symm

theorem log_relativeSiblingWeight_cutoff_iff {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2)
    (hf : totalPotentialWeight φ (-1) p.1 ≠ ∞) (R : ℝ) :
    ENNReal.log (relativeSiblingWeight φ p) ≤ (R : EReal) ↔
      relativeSpinalWeight φ p ≤ Real.log (1 + Real.exp R) := by
  have he : ENNReal.log (ENNReal.ofReal (Real.exp R)) = (R : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos R), Real.log_exp]
  rw [← he, ENNReal.log_le_log_iff, relativeSiblingWeight_cutoff_iff φ p hs hf]

theorem relativeSiblingWeight_measurable_fixedSlot {ι X : Type*} [Countable ι]
    [MeasurableSpace X] (φ : Potential X) (i : ι) :
    Measurable (fun ξ : Step ι X => relativeSiblingWeight φ (ξ, i)) := by
  unfold relativeSiblingWeight
  apply Measurable.mul
  · exact ENNReal.measurable_ofReal.comp (Step.potentialValue'_measurable φ i).exp
  · apply Measurable.tsum
    intro j
    by_cases h : j = i
    · simp only [h, ite_true]
      exact measurable_const
    · simp only [h, ite_false]
      exact realizedPotentialWeight_measurable φ (-1) j

theorem relativeSiblingWeight_measurable {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) : Measurable (relativeSiblingWeight (ι := ι) φ) :=
  measurable_from_prod_countable_left (relativeSiblingWeight_measurable_fixedSlot φ)

theorem siblingPotentialWeight_le_of_cutoff {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2) {K : ℝ≥0∞}
    (hK : relativeSiblingWeight φ p ≤ K) :
    (∑' j, if j = p.2 then 0 else realizedPotentialWeight φ (-1) p.1 j) ≤
      K * realizedPotentialWeight φ (-1) p.1 p.2 := by
  calc
    _ = realizedPotentialWeight φ (-1) p.1 p.2 * relativeSiblingWeight φ p := by
      unfold relativeSiblingWeight
      rw [← mul_assoc, mul_comm (realizedPotentialWeight φ (-1) p.1 p.2),
        child_cancel φ p.1 p.2 hs, one_mul]
    _ ≤ realizedPotentialWeight φ (-1) p.1 p.2 * K :=
      mul_le_mul_right hK _
    _ = _ := mul_comm _ _

/-- The selected child's sibling weight, bounded by the sharp cutoff constant
`exp c - 1` as soon as the relative spinal weight is at most `c`.

Since `ξ = log (1 + Σ̄)`, the cutoff `ξ ≤ c` is exactly `Σ̄ ≤ exp c - 1`. -/
theorem relativeSiblingWeight_le_exp_sub_one_of_relativeSpinalWeight_le
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2)
    (hf : totalPotentialWeight φ (-1) p.1 ≠ ∞) {c : ℝ} (hc : 0 < c)
    (h : relativeSpinalWeight φ p ≤ c) :
    relativeSiblingWeight φ p ≤ ENNReal.ofReal (Real.exp c - 1) := by
  have hpos : 0 < Real.exp c - 1 := by
    have h1 : (1 : ℝ) < Real.exp c := by
      simpa using Real.exp_lt_exp.mpr hc
    linarith
  have hR : Real.exp (Real.log (Real.exp c - 1)) = Real.exp c - 1 := Real.exp_log hpos
  rw [show ENNReal.ofReal (Real.exp c - 1) =
    ENNReal.ofReal (Real.exp (Real.log (Real.exp c - 1))) from by rw [hR]]
  rw [relativeSiblingWeight_cutoff_iff φ p hs hf (Real.log (Real.exp c - 1)), hR]
  have hlog : Real.log (1 + (Real.exp c - 1)) = c := by
    rw [show 1 + (Real.exp c - 1) = Real.exp c from by ring, Real.log_exp]
  rwa [hlog]

/-- The sibling weight budget implied by the `ξ`-cutoff, with the sharp constant
`exp c - 1`.

The relative spinal weight is `ξ = log (1 + Σ̄)`, where `Σ̄` is the sibling
weight relative to the selected child, so `ξ ≤ c` means `Σ̄ ≤ exp c - 1`. The
conclusion is exactly the sibling-family bound of
`siblingPotentialWeight_le_of_cutoff` with that constant, so the sibling sum is
controlled by the selected child's own weight and depends on `c` only.

This is the quantitative form of the cutoff used in B. Mallein, *N-branching
random walk with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.4, p. 11. -/
theorem siblingPotentialWeight_le_exp_sub_one_of_relativeSpinalWeight_le
    {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2)
    (hf : totalPotentialWeight φ (-1) p.1 ≠ ∞) {c : ℝ} (hc : 0 < c)
    (h : relativeSpinalWeight φ p ≤ c) :
    (∑' j, if j = p.2 then 0 else realizedPotentialWeight φ (-1) p.1 j) ≤
      ENNReal.ofReal (Real.exp c - 1) * realizedPotentialWeight φ (-1) p.1 p.2 :=
  siblingPotentialWeight_le_of_cutoff φ p hs
    (relativeSiblingWeight_le_exp_sub_one_of_relativeSpinalWeight_le φ p hs hf hc h)

/-- A child whose potential value is at most `U` carries at least `exp(-U)` of
negative-exponential weight. -/
theorem exp_neg_le_realizedPotentialWeight
    (φ : Potential X) (ξ : Step ι X) (i : ι) (hs : survive ξ i) {U : ℝ}
    (h : ξ.potentialValue' φ i ≤ U) :
    ENNReal.ofReal (Real.exp (-U)) ≤ realizedPotentialWeight φ (-1) ξ i := by
  rw [realizedPotentialWeight]
  simp only [hs, ↓reduceIte, neg_one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Sharp counting bound for the siblings admitted by the `ξ`-cutoff: the number
of off-spine children whose potential value is at most `U`, weighted by
`exp(-U)`, is at most `exp c - 1` times the selected child's own weight.

The cutoff `ξ ≤ c` bounds the weighted sibling sum by `exp c - 1` times the
selected weight (`siblingPotentialWeight_le_exp_sub_one_of_relativeSpinalWeight_le`),
and each admitted sibling contributes at least `exp(-U)`
(`exp_neg_le_realizedPotentialWeight`). This is the sibling count estimate of
B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p. 11, in the form used for the block sums. -/
theorem tsum_indicator_mul_le_exp_sub_one
    (φ : Potential X) (p : Step ι X × ι) (hs : survive p.1 p.2)
    (hf : totalPotentialWeight φ (-1) p.1 ≠ ∞) {c U : ℝ} (hc : 0 < c)
    (hξ : relativeSpinalWeight φ p ≤ c) :
    ENNReal.ofReal (Real.exp (-U)) *
      (∑' i, if i ≠ p.2 ∧ p.1.potentialValue' φ i ≤ U ∧ survive p.1 i then
        (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp c - 1) * realizedPotentialWeight φ (-1) p.1 p.2 := by
  refine le_trans ?_
    (siblingPotentialWeight_le_exp_sub_one_of_relativeSpinalWeight_le φ p hs hf hc hξ)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  by_cases h : i ≠ p.2 ∧ p.1.potentialValue' φ i ≤ U ∧ survive p.1 i
  · obtain ⟨hne, hU, hsurv⟩ := h
    rw [ite_eq_right hne]
    rw [ite_eq_left (show i ≠ p.2 ∧ p.1.potentialValue' φ i ≤ U ∧ survive p.1 i from
      ⟨hne, hU, hsurv⟩), mul_one]
    exact exp_neg_le_realizedPotentialWeight φ p.1 i hsurv hU
  · rw [ite_eq_right h, mul_zero]
    exact zero_le


theorem ae_relativeSiblingWeight_cutoff_iff {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X))
    (hf : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞) (R : ℝ) :
    ∀ᵐ p ∂tiltedFamilyChildLaw φ (-1) μ,
      (ENNReal.log (relativeSiblingWeight φ p) ≤ (R : EReal) ↔
        relativeSpinalWeight φ p ≤ Real.log (1 + Real.exp R)) := by
  filter_upwards [ae_tiltedFamilyChildLaw_fst φ (-1) μ hf,
    ae_tiltedFamilyChildLaw_survive φ (-1) μ] with p hp hs
  exact log_relativeSiblingWeight_cutoff_iff φ p hs hp R

theorem measure_relativeSiblingWeight_tail_le {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X))
    (hf : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞) (R : ℝ) :
    (tiltedFamilyChildLaw φ (-1) μ) {p | ENNReal.ofReal (Real.exp R) ≤ relativeSiblingWeight φ p} ≤
      (tiltedFamilyChildLaw φ (-1) μ) {p | R < relativeSpinalWeight φ p} := by
  apply measure_mono_ae
  filter_upwards [ae_tiltedFamilyChildLaw_fst φ (-1) μ hf,
    ae_tiltedFamilyChildLaw_survive φ (-1) μ] with p hp hs
  intro h
  have he : ENNReal.ofReal (Real.exp R) < ENNReal.ofReal (Real.exp (relativeSpinalWeight φ p)) := by
    rw [← one_add_relativeSiblingWeight φ p hs hp]
    have hS : relativeSiblingWeight φ p ≠ ∞ := by
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [← one_add_relativeSiblingWeight φ p hs hp]
      exact le_add_left le_rfl
    have hg : relativeSiblingWeight φ p < 1 + relativeSiblingWeight φ p := by
      simpa only [add_comm] using ENNReal.lt_add_right hS
        (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    exact lt_of_le_of_lt h hg
  exact Real.exp_lt_exp.mp ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (relativeSpinalWeight φ p))).mp he)

end ProbabilityTheory.BranchingRandomWalk
end
