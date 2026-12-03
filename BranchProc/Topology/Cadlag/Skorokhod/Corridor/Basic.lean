/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.Maps.Continuous
public import BranchProc.Topology.ContinuousMap.Corridor

namespace BranchProc

/-!
# Uniformly interior corridors in Skorokhod path space

## Public declarations

- `Skorokhod.rangeInOpenInterval lower upper`: paths `f` for which some
  `δ > 0` satisfies `lower + δ ≤ f t ≤ upper - δ` for every `t`.
- `BranchProc.Skorokhod.mem_rangeInOpenInterval_iff`: membership is equivalent to that
  positive uniform-margin formula.
- `BranchProc.Skorokhod.isOpen_rangeInOpenInterval` and
  `BranchProc.Skorokhod.measurableSet_rangeInOpenInterval`: the strict corridor is open
  and measurable in `J₁` path space.
- `Skorokhod.rangeInClosedInterval lower upper`: paths satisfying
  `lower ≤ f t ≤ upper` for every `t`.
- `BranchProc.Skorokhod.rangeInClosedInterval_subset_rangeInOpenInterval`: a closed corridor
  lies inside every strictly wider open corridor.
- `BranchProc.Skorokhod.mem_rangeInClosedInterval_iff`: membership is equivalent to the
  pointwise closed-interval bounds.
- `BranchProc.Skorokhod.isClosed_rangeInClosedInterval` and
  `BranchProc.Skorokhod.measurableSet_rangeInClosedInterval`: the closed corridor is
  closed and measurable in `J₁` path space.
- `BranchProc.Skorokhod.ofContinuousMap_mem_rangeInOpenInterval_iff`: when `lower < upper`,
  a continuous path belongs to the uniform-margin corridor exactly when its
  range lies pointwise in `(lower, upper)`.

For a càdlàg path, pointwise membership in an open interval need not have a
positive uniform margin: a left limit may lie on the boundary without being
attained.  The open event appropriate for the Skorokhod `J₁` topology therefore
records an explicit positive margin from both boundaries.

The two path sets are
\(\mathcal O_{a,b}=\{f:\exists\delta>0,\ \forall t,\ a+\delta\le f(t)\le b-\delta\}\)
and
\(\mathcal C_{a,b}=\{f:\forall t,\ a\le f(t)\le b\}\).
For continuous \(f\) and \(a<b\), membership in \(\mathcal O_{a,b}\) is
equivalent to \(f([0,1])\subset(a,b)\).
-/

@[expose] public section

open _root_.Set
open scoped _root_.ENNReal

namespace Skorokhod

/-- Càdlàg paths whose values remain a positive uniform distance inside an
open real interval. -/
def rangeInOpenInterval (lower upper : ℝ) : Set (CadlagPath unitInterval ℝ) :=
  {path | ∃ margin > 0, ∀ t,
    lower + margin ≤ path t ∧ path t ≤ upper - margin}

/-- Càdlàg paths whose values remain in a closed real interval. -/
def rangeInClosedInterval (lower upper : ℝ) :
    Set (CadlagPath unitInterval ℝ) :=
  {path | ∀ t, lower ≤ path t ∧ path t ≤ upper}

theorem mem_rangeInOpenInterval_iff
    {lower upper : ℝ} {path : CadlagPath unitInterval ℝ} :
    path ∈ rangeInOpenInterval lower upper ↔
      ∃ margin > 0, ∀ t,
        lower + margin ≤ path t ∧ path t ≤ upper - margin :=
  Iff.rfl

/-- The uniformly interior corridor is open for the Skorokhod `J₁` topology.
Time changes do not affect the range of a path, while the spatial part of the
`J₁` cost controls all values uniformly. -/
theorem isOpen_rangeInOpenInterval (lower upper : ℝ) :
    IsOpen (rangeInOpenInterval lower upper) := by
  rw [isOpen_iff_forall_mem_open]
  intro path hpath
  obtain ⟨margin, hmargin, hpath⟩ := hpath
  refine ⟨Metric.ball path (margin / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hmargin)⟩
  intro other hother
  have hj1 : j1EDist path other < ENNReal.ofReal (margin / 2) := by
    rw [← edist_cadlagPath_eq_j1EDist, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff (half_pos hmargin)]
    simpa [dist_comm] using hother
  obtain ⟨change, hchange⟩ := exists_timeChange_j1Cost_lt hj1
  have huniform : uniformEDist (change.act path) other <
      ENNReal.ofReal (margin / 2) :=
    (le_max_right _ _).trans_lt hchange
  refine ⟨margin / 2, half_pos hmargin, fun t => ?_⟩
  have ht := (edist_apply_le_uniformEDist (change.act path) other t).trans_lt
    huniform
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hmargin)] at ht
  have hp := hpath (change t)
  rw [Real.dist_eq, abs_lt] at ht
  change -(margin / 2) < path (change t) - other t ∧
    path (change t) - other t < margin / 2 at ht
  constructor <;> linarith

theorem measurableSet_rangeInOpenInterval (lower upper : ℝ) :
    MeasurableSet (rangeInOpenInterval lower upper) :=
  (isOpen_rangeInOpenInterval lower upper).measurableSet

theorem mem_rangeInClosedInterval_iff
    {lower upper : ℝ} {path : CadlagPath unitInterval ℝ} :
    path ∈ rangeInClosedInterval lower upper ↔
      ∀ t, lower ≤ path t ∧ path t ≤ upper :=
  Iff.rfl

/-- A closed corridor lies uniformly inside any strictly wider interval. -/
theorem rangeInClosedInterval_subset_rangeInOpenInterval
    {lower upper widerLower widerUpper : ℝ}
    (hlower : widerLower < lower) (hupper : upper < widerUpper) :
    rangeInClosedInterval lower upper ⊆ rangeInOpenInterval widerLower widerUpper := by
  intro f hf
  refine ⟨min (lower - widerLower) (widerUpper - upper),
    lt_min (sub_pos.2 hlower) (sub_pos.2 hupper), fun t => ?_⟩
  have ht := hf t
  constructor
  · linarith [min_le_left (lower - widerLower) (widerUpper - upper)]
  · linarith [min_le_right (lower - widerLower) (widerUpper - upper)]

/-- Pointwise membership in a closed interval is a closed event for the
Skorokhod `J₁` topology. -/
theorem isClosed_rangeInClosedInterval (lower upper : ℝ) :
    IsClosed (rangeInClosedInterval lower upper) := by
  classical
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro path hpath
  change ¬∀ t, lower ≤ path t ∧ path t ≤ upper at hpath
  simp only [not_forall] at hpath
  obtain ⟨t, ht⟩ := hpath
  rcases lt_or_ge (path t) lower with htLower | htLower
  · let radius := (lower - path t) / 2
    have hradius : 0 < radius := half_pos (sub_pos.mpr htLower)
    refine ⟨Metric.ball path radius, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hradius⟩
    intro other hother
    change ¬∀ t, lower ≤ other t ∧ other t ≤ upper
    intro hclosed
    have hj1 : j1EDist path other < ENNReal.ofReal radius := by
      rw [← edist_cadlagPath_eq_j1EDist, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hradius]
      simpa [dist_comm] using hother
    obtain ⟨change, hchange⟩ := exists_timeChange_j1Cost_lt hj1
    have huniform : uniformEDist (change.act path) other <
        ENNReal.ofReal radius :=
      (le_max_right _ _).trans_lt hchange
    let s := change.symm t
    have hs := (edist_apply_le_uniformEDist
      (change.act path) other s).trans_lt huniform
    rw [TimeChange.act_apply, TimeChange.apply_symm_apply] at hs
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hradius,
      Real.dist_eq, abs_lt] at hs
    change -radius < path t - other s ∧ path t - other s < radius at hs
    dsimp only [radius] at hs
    linarith [(hclosed s).1]
  · have htUpper : upper < path t := by
      exact lt_of_not_ge fun hupper => ht ⟨htLower, hupper⟩
    let radius := (path t - upper) / 2
    have hradius : 0 < radius := half_pos (sub_pos.mpr htUpper)
    refine ⟨Metric.ball path radius, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hradius⟩
    intro other hother
    change ¬∀ t, lower ≤ other t ∧ other t ≤ upper
    intro hclosed
    have hj1 : j1EDist path other < ENNReal.ofReal radius := by
      rw [← edist_cadlagPath_eq_j1EDist, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hradius]
      simpa [dist_comm] using hother
    obtain ⟨change, hchange⟩ := exists_timeChange_j1Cost_lt hj1
    have huniform : uniformEDist (change.act path) other <
        ENNReal.ofReal radius :=
      (le_max_right _ _).trans_lt hchange
    let s := change.symm t
    have hs := (edist_apply_le_uniformEDist
      (change.act path) other s).trans_lt huniform
    rw [TimeChange.act_apply, TimeChange.apply_symm_apply] at hs
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hradius,
      Real.dist_eq, abs_lt] at hs
    change -radius < path t - other s ∧ path t - other s < radius at hs
    dsimp only [radius] at hs
    linarith [(hclosed s).2]

theorem measurableSet_rangeInClosedInterval (lower upper : ℝ) :
    MeasurableSet (rangeInClosedInterval lower upper) :=
  (isClosed_rangeInClosedInterval lower upper).measurableSet

/-- For continuous paths, ordinary pointwise strict corridor membership
already supplies a uniform positive margin by compactness.  Hence the
continuous and Skorokhod corridor interfaces agree under the canonical
inclusion. -/
theorem ofContinuousMap_mem_rangeInOpenInterval_iff
    {lower upper : ℝ} (hlowerUpper : lower < upper)
    (path : C(unitInterval, ℝ)) :
    ofContinuousMap path ∈ rangeInOpenInterval lower upper ↔
      path ∈ ContinuousMap.rangeInOpenInterval lower upper := by
  constructor
  · rintro ⟨margin, hmargin, hpath⟩
    apply ContinuousMap.mem_rangeInOpenInterval_iff.mpr
    intro t
    have ht := hpath t
    change lower + margin ≤ path t ∧ path t ≤ upper - margin at ht
    constructor <;> linarith
  · intro hpath
    have hball : path ∈ Metric.ball
        (ContinuousMap.const unitInterval ((lower + upper) / 2))
        ((upper - lower) / 2) := by
      rwa [← ContinuousMap.rangeInOpenInterval_eq_ball hlowerUpper]
    let radius := (upper - lower) / 2
    let center := ContinuousMap.const unitInterval ((lower + upper) / 2)
    let margin := radius - dist path center
    have hmargin : 0 < margin := by
      exact sub_pos.mpr hball
    refine ⟨margin, hmargin, fun t => ?_⟩
    have ht := ContinuousMap.dist_apply_le_dist (f := path) (g := center) t
    change dist (path t) ((lower + upper) / 2) ≤ dist path center at ht
    rw [Real.dist_eq, abs_le] at ht
    dsimp only [margin, radius]
    change lower + ((upper - lower) / 2 - dist path center) ≤ path t ∧
      path t ≤ upper - ((upper - lower) / 2 - dist path center)
    constructor <;> linarith

end Skorokhod
