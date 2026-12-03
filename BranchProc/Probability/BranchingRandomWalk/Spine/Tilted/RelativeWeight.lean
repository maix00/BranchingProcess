/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Combinatorics.BranchingWalk.Step.Potential.Affine
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.Map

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

This is the reproductive observation of B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, (1.9) and proof of Lemma 3.4,
pp.10–11. It is an observation of the existing joint bias, not a tail condition
or a second family interface. Existing declarations are moved out of the
quadratic-tail assumption modules without aliases or duplicate proofs.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open scoped _root_.ENNReal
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
  have hraw : ∀ᵐ ξ ∂μ.withDensity (totalPotentialWeight φ (-1)),
      totalPotentialWeight φ (-1) ξ ≠ ∞ :=
    (hboundary.ae_totalPotentialWeight_ne_top φ μ).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous μ _))
  have hmap : ∀ᵐ ξ ∂(tiltedFamilyChildLaw φ (-1) μ).map Prod.fst,
      totalPotentialWeight φ (-1) ξ ≠ ∞ := by
    rw [tiltedFamilyChildLaw_fst]
    exact hraw
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hmap,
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

end ProbabilityTheory.BranchingRandomWalk
end
