/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.Dense
public import BranchProc.Topology.Order.UnitInterval.Rational
public import BranchProc.Topology.Order.UnitInterval.Time

namespace BranchProc

/-!
# Rational-time restrictions of processes

## Public declarations

- `mem_rationalHorizonTubeEvent_mono_horizon`: for a right-continuous sample,
  range-tube membership at a longer physical horizon implies membership at
  every shorter horizon, including noninteger ones.

- `rationalHorizonProcess` restricts a process to rational points of the
  unit interval after time rescaling by a finite horizon.
- `centerRationalPath` maps $x$ to $q\mapsto x(q)-x(0)$, and
  `measurable_centerRationalPath` proves this centering map measurable.
- `rationalHorizonTubeEvent` is the pullback of the strict rational-time
  oscillation event; membership means that some rational $\delta>0$ satisfies
  $|x(q)-x(r)|\leq\text{width}-\delta$ for every rational $q,r\in[0,1]$.

The rational embedding into nonnegative time is deterministic and lives in
`Topology.Order.UnitInterval.Rational`. This file defines its use to restrict
real-time processes and form tube events.
-/

@[expose] public section

open scoped _root_.NNReal

namespace ProbabilityTheory

/-- Restrict a process to rational points in `[0,1]`, after running it up to
the requested horizon. -/
def rationalHorizonProcess {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (horizon : ℝ≥0) : Ω → RationalCoordinate.UnitInterval → ℝ :=
  fun ω q => X (horizon * RationalCoordinate.toNNReal q) ω

/-- Subtract the initial coordinate of a rational path. -/
def centerRationalPath (x : RationalCoordinate.UnitInterval → ℝ) :
    RationalCoordinate.UnitInterval → ℝ :=
  fun q => x q - x ⊥

theorem measurable_centerRationalPath : Measurable centerRationalPath := by
  rw [measurable_pi_iff]
  intro q
  exact (measurable_pi_apply q).sub (measurable_pi_apply ⊥)

/-- The rational-coordinate form of a strict range tube. Measurability of its
pullback to a sample space requires the corresponding process map. -/
def rationalHorizonTubeEvent {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (horizon : ℝ≥0) (width : ℝ) : Set Ω :=
  (rationalHorizonProcess X horizon) ⁻¹'
    Skorokhod.rationalCoordinateOscillationTube width

/-- For a right-continuous sample, shortening a physical horizon preserves the full
rational range tube. Rational clocks at different horizons need not nest;
the dense-coordinate/full-path identification is essential. -/
theorem mem_rationalHorizonTubeEvent_mono_horizon
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : IsRightContinuous (fun t => X t ω))
    {short long : ℝ≥0} (hshort : short ≤ long) (width : ℝ)
    (hω : ω ∈ rationalHorizonTubeEvent X long width) :
    ω ∈ rationalHorizonTubeEvent X short width := by
  by_cases hz : long = 0
  · have hs : short = 0 := le_antisymm (hz ▸ hshort) bot_le
    simpa only [hz, hs] using hω
  have hl : 0 < long := pos_iff_ne_zero.2 hz
  let f (u : unitInterval) := X (long * unitInterval.toNNReal u) ω
  have hfc : IsRightContinuous f := BranchProc.IsRightContinuous.comp_monotone_continuous (hf := hc)
    (fun _ _ hst => mul_le_mul_of_nonneg_left hst long.property)
    (continuous_const.mul unitInterval.toNNReal_continuous)
  obtain ⟨q, hq0, hrat⟩ := hω
  have htop : (⊤ : unitInterval) ∈ Set.range RationalCoordinate.toUnitInterval := by
    refine ⟨⟨1, by norm_num⟩, ?_⟩
    apply Subtype.ext
    simp [RationalCoordinate.toUnitInterval]
  have hf := BranchProc.IsRightContinuous.dist_le_of_dense (hpath := hfc)
    RationalCoordinate.denseRange_toUnitInterval htop (by
      rintro s ⟨qs, rfl⟩ t ⟨qt, rfl⟩
      simpa only [Real.dist_eq, f, rationalHorizonProcess, RationalCoordinate.toNNReal,
        unitInterval.toNNReal, RationalCoordinate.toUnitInterval] using hrat qs qt)
  refine ⟨q, hq0, fun s t => ?_⟩
  have hclock (s : RationalCoordinate.UnitInterval) :
      short * RationalCoordinate.toNNReal s ≤ long :=
    (show short * RationalCoordinate.toNNReal s ≤ short by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (RationalCoordinate.toNNReal_le_one s) short.property).trans hshort
  obtain ⟨v, hv⟩ := unitInterval.exists_mul_eq long _ hl (hclock s)
  obtain ⟨w, hw⟩ := unitInterval.exists_mul_eq long _ hl (hclock t)
  have hb := hf v w
  simp only [Real.dist_eq] at hb
  change |X (long * unitInterval.toNNReal v) ω - X (long * unitInterval.toNNReal w) ω| ≤ _ at hb
  rw [hv, hw] at hb
  exact hb

end ProbabilityTheory

end
