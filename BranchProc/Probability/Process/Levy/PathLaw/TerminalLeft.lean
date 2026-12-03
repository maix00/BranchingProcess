/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.Prefix
public import BranchProc.Probability.Process.Levy.PathContinuity
public import BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.TerminalLeft
public import BranchProc.MeasureTheory.Measure.InnerMeasure

namespace BranchProc

/-!
# Terminal-left identification of Lévy prefixes

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.ae_unitIntervalPath_continuousAt_top`:
  for each fixed real horizon `T≥0`, the canonical horizon path is a.s.
  continuous at its terminal point.
- `BranchProc.ProbabilityTheory.IsLevyProcess.ae_terminalLeft_scaled_unitIntervalPath_eq`:
  terminal-left modification fixes the spatially scaled canonical horizon
  path almost surely, for every real factor, including zero and negative ones.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_map_terminalLeft`:
  the existing canonical horizon law is invariant under terminal-left modification.
- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_ae_mem_terminalLeftPathSpace`:
  that law is supported on the source domain `D₀`.
- `BranchProc.ProbabilityTheory.IsLevyProcess.innerMeasure_terminalLeft_scaled_preimage_eq`:
  the same equality for inner probabilities, including nonmeasurable targets.
- `BranchProc.ProbabilityTheory.IsLevyProcess.measure_terminalLeft_scaled_preimage_eq`:
  the original-space events for the two path representations have equal outer
  probabilities for every path set, without a target measurability assumption.

Theorem 4 in A. A. Mogul'skii, “Small deviations in the sample function
space”, §5, p. 765 (1974), DOI:10.1137/1119081, uses `t ↦ ξ(nt)/x(n)`;
`D(0,1)` on p. 755 has the terminal-left convention. Fixed-time continuity
identifies these representations. No integer restriction, moment or assumed
boundary-null condition is used. The null set may depend on the deterministic
horizon; no simultaneous statement over all real horizons is asserted.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.NNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

/-- The actual endpoint is retained at every fixed deterministic horizon;
stationarity supplies its almost-sure left continuity. -/
theorem ae_unitIntervalPath_continuousAt_top (h : IsLevyProcess X P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ContinuousAt (fun u : unitInterval =>
      Process.Path.Cadlag.pathMap (fun t ω => X (T * unitInterval.toNNReal t) ω) ω u) ⊤ := by
  filter_upwards [h.ae_continuousAt T, h.ae_unitIntervalPath_eq T] with ω hc heq
  have hclock : ContinuousAt (fun u : unitInterval => T * unitInterval.toNNReal u) ⊤ :=
    (continuous_const.mul unitInterval.toNNReal_continuous).continuousAt
  have ht : T * unitInterval.toNNReal (⊤ : unitInterval) = T := by
    change T * 1 = T
    exact mul_one T
  have hc' : ContinuousAt (fun s => X s ω) (T * unitInterval.toNNReal ⊤) := by
    rw [ht]
    exact hc
  have hcont : ContinuousAt (fun u : unitInterval =>
      X (T * unitInterval.toNNReal u) ω) ⊤ :=
    ContinuousAt.comp (f := fun u : unitInterval => T * unitInterval.toNNReal u) hc' hclock
  simpa only [heq] using hcont

/-- The terminal-left convention and the actual endpoint agree almost surely
for each deterministic horizon and spatial factor. -/
theorem ae_terminalLeft_scaled_unitIntervalPath_eq (h : IsLevyProcess X P)
    (T : ℝ≥0) (q : ℝ) :
    (fun ω => terminalLeftPath (scalePath q (Process.Path.Cadlag.pathMap
      (fun t ω => X (T * unitInterval.toNNReal t) ω) ω))) =ᵐ[P]
      (fun ω => scalePath q (Process.Path.Cadlag.pathMap
        (fun t ω => X (T * unitInterval.toNNReal t) ω) ω)) := by
  filter_upwards [h.ae_unitIntervalPath_continuousAt_top T] with ω hc
  apply terminalLeftPath_eq_self_of_continuousAt_top
  exact continuousAt_const.mul hc

/-- No alternative terminal-left law is needed: the canonical law is invariant. -/
theorem unitIntervalPathLaw_map_terminalLeft (h : IsLevyProcess X P) (T : ℝ≥0) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)).map terminalLeftPath =
      (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)) := by
  let process (t : unitInterval) (ω : Ω) := X (T * unitInterval.toNNReal t) ω
  change (P.map (Process.Path.Cadlag.pathMap process)).map terminalLeftPath =
    P.map (Process.Path.Cadlag.pathMap process)
  rw [AEMeasurable.map_map_of_aemeasurable
    MeasureTheory.CadlagPath.measurable_terminalLeftPath.aemeasurable
    (Process.Path.Cadlag.aemeasurable_pathMap process (fun _ => h.aemeasurable_eval _))]
  apply Measure.map_congr
  have hscale (f : CadlagPath unitInterval ℝ) : scalePath 1 f = f := by
    ext u
    simp
  filter_upwards [h.ae_terminalLeft_scaled_unitIntervalPath_eq T 1] with ω hω
  simpa only [hscale, Function.comp_apply, process] using hω

/-- Each fixed horizon law assigns full mass to the original source path domain. -/
theorem unitIntervalPathLaw_ae_mem_terminalLeftPathSpace
    (h : IsLevyProcess X P) (T : ℝ≥0) :
    ∀ᵐ f ∂(h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)),
      f ∈ terminalLeftPathSpace := by
  rw [← h.unitIntervalPathLaw_map_terminalLeft T]
  exact (ae_map_iff MeasureTheory.CadlagPath.measurable_terminalLeftPath.aemeasurable
    MeasureTheory.CadlagPath.measurableSet_terminalLeftPathSpace).2
      (Eventually.of_forall terminalLeftPath_mem_space)

/-- Even for an arbitrary, possibly nonmeasurable target, changing the source
representation on this common null set does not alter its outer probability. -/
theorem measure_terminalLeft_scaled_preimage_eq (h : IsLevyProcess X P)
    (T : ℝ≥0) (q : ℝ) (G : Set (CadlagPath unitInterval ℝ)) :
    P {ω | terminalLeftPath (scalePath q (Process.Path.Cadlag.pathMap
      (fun t ω => X (T * unitInterval.toNNReal t) ω) ω)) ∈ G} =
      P {ω | scalePath q (Process.Path.Cadlag.pathMap
        (fun t ω => X (T * unitInterval.toNNReal t) ω) ω) ∈ G} := by
  apply measure_congr
  filter_upwards [h.ae_terminalLeft_scaled_unitIntervalPath_eq T q] with ω heq
  rw [heq]

/-- Inner probabilities also agree for arbitrary source targets. This is the
representation transfer needed for nonmeasurable sets in the source class `M`. -/
theorem innerMeasure_terminalLeft_scaled_preimage_eq (h : IsLevyProcess X P)
    (T : ℝ≥0) (q : ℝ) (G : Set (CadlagPath unitInterval ℝ)) :
    BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | terminalLeftPath (scalePath q (Process.Path.Cadlag.pathMap
      (fun t ω => X (T * unitInterval.toNNReal t) ω) ω)) ∈ G} =
      BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | scalePath q (Process.Path.Cadlag.pathMap
        (fun t ω => X (T * unitInterval.toNNReal t) ω) ω) ∈ G} := by
  apply Measure.innerMeasure_congr
  filter_upwards [h.ae_terminalLeft_scaled_unitIntervalPath_eq T q] with ω heq
  rw [heq]

end ProbabilityTheory.IsLevyProcess

end
