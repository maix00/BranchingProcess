/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.HasLaw
public import BranchProc.Probability.Process.Levy.Basic
public import BranchProc.Probability.Process.Levy.FiniteDimensional
public import BranchProc.Probability.Process.IndepIncrements.Law
public import BranchProc.Probability.Process.Path.Representation.Cadlag
public import BranchProc.Topology.Order.UnitInterval.Time

namespace BranchProc

/-!
# Unit-interval path laws of Lévy processes

## Public declarations

- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw h T` is the law on
  `CadlagPath unitInterval ℝ` of the rescaled-time path
  \[t\longmapsto X_{Tt},\qquad 0\le t\le1.\]
  It is constructed from the process coordinates and the almost-surely
  càdlàg path realization.
- `BranchProc.ProbabilityTheory.IsLevyProcess.ae_unitIntervalPath_eq` identifies the
  canonical realization with the original path simultaneously at every time,
  for every fixed nonnegative real horizon, including zero.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_finite_eval_hasLaw`
  proves the joint-law identity for every finite family of evaluation times.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_indepIncrements`:
  the canonical coordinate process has independent increments at all fixed
  horizons; no stable-law assumption is required.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_ae_start_eq_zero`:
  the canonical horizon path starts at zero a.s., including at zero horizon.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_smul` identifies the
  law of $t\mapsto qX_{Tt}$ as the pushforward of the law of $t\mapsto X_{Tt}$
  by the path map $f\mapsto qf$.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_comp_time_mul` identifies
  the unit-interval path law of $t\mapsto X_{Tt}$ with the horizon-$T$ path
  law of $X$.

The construction is the real-valued Lévy-process specialization of the
canonical rational-coordinate realization in
`Probability.Process.Path.Representation.Cadlag`. It is useful when a
process-level argument needs the entire path on a finite time interval.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℝ≥0 → Ω → ℝ}

/-- The law of the complete Lévy-process path on `[0,horizon]`, linearly
reparameterized as a càdlàg path on `[0,1]`. -/
noncomputable def unitIntervalPathLaw
    (h : IsLevyProcess X P) (horizon : ℝ≥0) :
    ProbabilityMeasure (CadlagPath unitInterval ℝ) :=
  ⟨Process.Path.Cadlag.pathLaw P
      (fun t ω => X (horizon * unitInterval.toNNReal t) ω)
      (fun _ => h.aemeasurable_eval _),
    inferInstance⟩

/-- At almost every sample, the canonical horizon realization equals the
original process at all unit-interval times simultaneously. -/
theorem ae_unitIntervalPath_eq (h : IsLevyProcess X P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : unitInterval,
      Process.Path.Cadlag.pathMap (fun t ω => X (T * unitInterval.toNNReal t) ω) ω t =
        X (T * unitInterval.toNNReal t) ω := by
  filter_upwards [h.ae_cadlag] with ω hω
  have hc : IsCadlag (fun t : unitInterval => X (T * unitInterval.toNNReal t) ω) :=
    BranchProc.IsCadlag.comp_monotone_continuous (hf := hω)
      (fun _ _ hst => mul_le_mul_of_nonneg_left hst T.property)
      (continuous_const.mul unitInterval.toNNReal_continuous)
  rw [Process.Path.Cadlag.pathMap_eq_of_cadlag _ ω hc]
  exact fun _ => rfl

/-- Every finite vector of evaluations under the canonical path law has the
joint distribution of the corresponding process coordinates. -/
theorem unitIntervalPathLaw_finite_eval_hasLaw
    (h : IsLevyProcess X P) (horizon : ℝ≥0) (n : ℕ)
    (times : Fin n → unitInterval) :
    HasLaw (fun ω i => X (horizon * unitInterval.toNNReal (times i)) ω)
      ((h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)).map
        (fun f i => f (times i))) P := by
  let process : unitInterval → Ω → ℝ :=
    fun t ω => X (horizon * unitInterval.toNNReal t) ω
  let evaluate : CadlagPath unitInterval ℝ → Fin n → ℝ :=
    fun f i => f (times i)
  have hevaluate : Measurable evaluate := by
    apply Measurable.of_eval
    intro i
    exact Skorokhod.measurable_apply (times i)
  have hpath : HasLaw (Process.Path.Cadlag.pathMap process)
      (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)) P := by
    apply Process.Path.Cadlag.hasLaw_pathMap
    intro t
    exact h.aemeasurable_eval _
  have heval : (fun ω i => Process.Path.Cadlag.pathMap process ω (times i)) =ᵐ[P]
      fun ω i => process (times i) ω := by
    filter_upwards [h.ae_unitIntervalPath_eq horizon] with ω hω
    exact funext fun i => hω (times i)
  have hevaluationLaw : HasLaw evaluate
      ((h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)).map
        evaluate)
      (h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)) :=
    hasLaw_map hevaluate.aemeasurable
  have hprocessLaw : HasLaw
      (fun ω i => Process.Path.Cadlag.pathMap process ω (times i))
      ((h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)).map
        evaluate) P := by
    simpa only [Function.comp_def, evaluate] using hevaluationLaw.comp hpath
  simpa [process] using hprocessLaw.congr heval.symm

/-- The existing canonical path law starts at zero almost surely, even at
zero horizon. -/
theorem unitIntervalPathLaw_ae_start_eq_zero (h : IsLevyProcess X P) (T : ℝ≥0) :
    ∀ᵐ f ∂(h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)), f ⊥ = 0 := by
  change ∀ᵐ f ∂P.map (Process.Path.Cadlag.pathMap
    (fun t ω => X (T * unitInterval.toNNReal t) ω)), f ⊥ = 0
  apply (ae_map_iff (Process.Path.Cadlag.aemeasurable_pathMap _
    (fun _ => h.aemeasurable_eval _))
    (measurableSet_eq_fun (Skorokhod.measurable_apply ⊥) measurable_const)).2
  filter_upwards [h.ae_unitIntervalPath_eq T, h.ae_start_eq_zero] with ω hp hz
  simpa only [hp, show unitInterval.toNNReal (⊥ : unitInterval) = 0 from rfl,
    mul_zero] using hz

/-- The canonical coordinate process under the existing horizon law has
independent increments. No stable-law hypothesis is needed. -/
theorem unitIntervalPathLaw_indepIncrements (h : IsLevyProcess X P) (T : ℝ≥0) :
    HasIndepIncrements (fun t (f : CadlagPath unitInterval ℝ) => f t)
      (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)) := by
  let clock (t : unitInterval) := T * unitInterval.toNNReal t
  have hm : Monotone clock := fun _ _ ht =>
    mul_le_mul_of_nonneg_left ht T.property
  have hp : HasLaw (Process.Path.Cadlag.pathMap (fun t ω => X (clock t) ω))
      (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)) P :=
    Process.Path.Cadlag.hasLaw_pathMap _ (fun _ => h.aemeasurable_eval _)
  exact BranchProc.ProbabilityTheory.HasIndepIncrements.of_hasLaw_observation (h := (BranchProc.ProbabilityTheory.HasIndepIncrements.comp_time (hX := h.indepIncrements) clock hm)) hp
    (fun t (f : CadlagPath unitInterval ℝ) => f t) Skorokhod.measurable_apply
    (fun t => (h.ae_unitIntervalPath_eq T).mono fun _ hω => hω t)

/-- Viewing the time-rescaled process `t ↦ X (horizon * t)` on the unit
interval gives the same path law as viewing `X` up to time `horizon`. -/
theorem unitIntervalPathLaw_comp_time_mul
    (h : IsLevyProcess X P) (horizon : ℝ≥0) :
    ((h.comp_time (AddMonoidHom.mulLeft horizon)
      (by
        change Continuous (fun t : ℝ≥0 => horizon * t)
        exact continuous_const.mul continuous_id)).unitIntervalPathLaw 1) =
        h.unitIntervalPathLaw horizon := by
  apply Subtype.ext
  simp [unitIntervalPathLaw, Process.Path.Cadlag.pathLaw,
    Process.Path.Cadlag.pathMap, AddMonoidHom.mulLeft]

/-- Spatially scaling a Lévy process scales its complete unit-interval path
law by the corresponding deterministic map on càdlàg paths. -/
theorem unitIntervalPathLaw_smul
    (h : IsLevyProcess X P) (horizon : ℝ≥0) (q : ℝ) :
    (((h.map (AddMonoidHom.mulLeft q)
        (by change Measurable (fun x : ℝ => q * x); fun_prop)
        (by change Continuous (fun x : ℝ => q * x); fun_prop)).unitIntervalPathLaw
        horizon : ProbabilityMeasure (CadlagPath unitInterval ℝ)) :
      Measure (CadlagPath unitInterval ℝ)) =
      ((h.unitIntervalPathLaw horizon : Measure (CadlagPath unitInterval ℝ)).map
        (Skorokhod.scalePath q)) := by
  let process : unitInterval → Ω → ℝ :=
    fun t ω => X (horizon * unitInterval.toNNReal t) ω
  have hcoordinates (t : unitInterval) : AEMeasurable (process t) P := by
    exact h.aemeasurable_eval _
  have htimeMonotone :
      Monotone (fun t : unitInterval => horizon * unitInterval.toNNReal t) := by
    intro s t hst
    exact mul_le_mul_of_nonneg_left hst horizon.2
  have htimeContinuous :
      Continuous (fun t : unitInterval => horizon * unitInterval.toNNReal t) := by
    exact continuous_const.mul unitInterval.toNNReal_continuous
  have hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t : unitInterval => process t ω) := by
    filter_upwards [h.ae_cadlag] with ω hω
    exact BranchProc.IsCadlag.comp_monotone_continuous (hf := hω) htimeMonotone htimeContinuous
  simpa [process, IsLevyProcess.unitIntervalPathLaw,
    MeasureTheory.ProbabilityMeasure.coe_mk] using
      Process.Path.Cadlag.pathLaw_smul process hcoordinates hcadlag q

end ProbabilityTheory.IsLevyProcess

end
