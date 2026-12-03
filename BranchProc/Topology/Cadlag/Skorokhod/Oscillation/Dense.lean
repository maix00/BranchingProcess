/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.Basic
public import BranchProc.Topology.Order.UnitInterval.Rational
public import BranchProc.Topology.Order.RightContinuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.IsLUB

namespace BranchProc

/-!
# Oscillation bounds on dense sets

For càdlàg paths, a range bound can be checked on a dense set of times that
contains the terminal endpoint.  The rational-coordinate tube is then a
countable measurable description of the same open Skorokhod tube.

## Public declarations

- rationalOscillationInOpenTube b gives the rational-time description of the
  strict oscillation tube; it equals oscillationInOpenTube b and is Borel.
- rationalCoordinateOscillationTube and rationalCoordinateOscillationLe give
  the corresponding sets in the countable product of rational-time
  coordinates. The interior-coordinate bound implies the full bound, which
  is measurable and lies in every wider tube.
- Subtracting a constant preserves the rational-coordinate tube; rational and
  real margins define the same tube, and positive scaling rescales its width.
  The rational-coordinate tube is measurable.

On rational coordinates the strict tube is
\(\{f:\exists q\in\mathbb Q_{>0},\ \forall s,t\in\mathbb Q\cap[0,1],\
|f(s)-f(t)|\le b-q\}\); it equals the full open oscillation tube.
The terminal rational coordinate is included in the dense-set criterion.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.Topology

namespace Skorokhod

/-- The countable-coordinate description of an open oscillation tube on the
rational points of the unit interval. Rational margins make the existential
slack countable without changing the event.
-/
def rationalOscillationInOpenTube (width : ℝ) : Set (CadlagPath unitInterval ℝ) :=
  {path | ∃ margin : ℚ, 0 < (margin : ℝ) ∧
    ∀ s t : RationalCoordinate.UnitInterval,
      |path (RationalCoordinate.toUnitInterval s) -
        path (RationalCoordinate.toUnitInterval t)| ≤ width - margin}

/-- The rational-coordinate oscillation tube is the already-established open
Skorokhod tube.
-/
theorem rationalOscillationInOpenTube_eq (width : ℝ) :
    rationalOscillationInOpenTube width = oscillationInOpenTube width := by
  have hD : Dense (Set.range RationalCoordinate.toUnitInterval) :=
    RationalCoordinate.denseRange_toUnitInterval
  have htop : (⊤ : unitInterval) ∈ Set.range RationalCoordinate.toUnitInterval := by
    refine ⟨⟨1, by norm_num⟩, ?_⟩
    apply Subtype.ext
    simp [RationalCoordinate.toUnitInterval]
  ext path
  constructor
  · rintro ⟨margin, hmargin, hbound⟩
    refine ⟨(margin : ℝ), hmargin, ?_⟩
    have hb := BranchProc.IsRightContinuous.dist_le_of_dense (hpath := path.isCadlag_toFun.isRightContinuous) hD htop (by
      intro s hs t ht
      obtain ⟨s', rfl⟩ := hs
      obtain ⟨t', rfl⟩ := ht
      exact hbound s' t')
    exact hb
  · rintro ⟨margin, hmargin, hbound⟩
    obtain ⟨q, hq0, hqmargin⟩ := exists_rat_btwn hmargin
    refine ⟨q, hq0, ?_⟩
    intro s t
    calc
      |path (RationalCoordinate.toUnitInterval s) -
          path (RationalCoordinate.toUnitInterval t)| ≤ width - margin := hbound _ _
      _ ≤ width - (q : ℝ) := by linarith

/-- The rational-coordinate description inherits measurability from the
Skorokhod topology through the preceding set equality.
-/
theorem measurableSet_rationalOscillationInOpenTube (width : ℝ) :
    MeasurableSet (rationalOscillationInOpenTube width) := by
  rw [rationalOscillationInOpenTube_eq]
  exact measurableSet_oscillationInOpenTube width

/-- Oscillation tube in the countable product of rational-time coordinates.
-/
def rationalCoordinateOscillationTube (width : ℝ) :
    Set (RationalCoordinate.UnitInterval → ℝ) :=
  {x | ∃ margin : ℚ, 0 < (margin : ℝ) ∧
    ∀ s t : RationalCoordinate.UnitInterval, |x s - x t| ≤ width - margin}

/-- A non-strict oscillation bound on rational coordinates. Unlike
`rationalCoordinateOscillationTube`, this set does not require a uniform
positive margin. -/
def rationalCoordinateOscillationLe (width : ℝ) :
    Set (RationalCoordinate.UnitInterval → ℝ) :=
  {x | ∀ s t : RationalCoordinate.UnitInterval, |x s - x t| ≤ width}

/-- A closed oscillation bound on rational coordinates strictly before the
right endpoint extends to the endpoint when the càdlàg path has no jump
there. The endpoint hypothesis is necessary: without it, a left-limit value
can lie outside the observed half-open range. -/
theorem CadlagPath.rationalInteriorOscillationLe_imp_rationalCoordinateOscillationLe
    (path : CadlagPath unitInterval ℝ) {width : ℝ}
    (hleft : Function.leftLim (fun t : unitInterval => path t) ⊤ = path ⊤)
    (hbound : ∀ s t : RationalCoordinate.UnitInterval,
      s < ⊤ → t < ⊤ →
        |path (RationalCoordinate.toUnitInterval s) -
          path (RationalCoordinate.toUnitInterval t)| ≤ width) :
    ∀ s t : RationalCoordinate.UnitInterval,
      |path (RationalCoordinate.toUnitInterval s) -
        path (RationalCoordinate.toUnitInterval t)| ≤ width := by
  have htoMono : Monotone RationalCoordinate.toUnitInterval := by
    intro s t hst
    change ((s : ℚ) : ℝ) ≤ ((t : ℚ) : ℝ)
    exact_mod_cast hst
  have hbotTop : (⊥ : unitInterval) < ⊤ := by
    norm_num [unitInterval]
  obtain ⟨u, _, hu, hulim⟩ :=
    RationalCoordinate.denseRange_toUnitInterval.exists_seq_strictMono_tendsto_of_lt
      htoMono hbotTop
  have hwithin : Tendsto (fun n => RationalCoordinate.toUnitInterval (u n))
      atTop (𝓝[<] (⊤ : unitInterval)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hulim, Filter.Eventually.of_forall fun n => (hu n).2⟩
  have hpathlim : Tendsto
      (fun n => path (RationalCoordinate.toUnitInterval (u n))) atTop
      (𝓝 (path ⊤)) := by
    rw [← hleft]
    exact (tendsto_leftLim_of_tendsto
      (path.isCadlag_toFun.tendsto_nhdsLT ⊤)).comp hwithin
  have htopBound (q : RationalCoordinate.UnitInterval) (hq : q < ⊤) :
      |path (RationalCoordinate.toUnitInterval q) - path ⊤| ≤ width := by
    have hdiff : Tendsto
        (fun n => path (RationalCoordinate.toUnitInterval q) -
          path (RationalCoordinate.toUnitInterval (u n))) atTop
        (𝓝 (path (RationalCoordinate.toUnitInterval q) - path ⊤)) :=
      tendsto_const_nhds.sub hpathlim
    have habs : Tendsto
        (fun n => |path (RationalCoordinate.toUnitInterval q) -
          path (RationalCoordinate.toUnitInterval (u n))|) atTop
        (𝓝 |path (RationalCoordinate.toUnitInterval q) - path ⊤|) :=
      (continuous_abs.tendsto _).comp hdiff
    have hbounded : ∀ᶠ n in atTop,
        |path (RationalCoordinate.toUnitInterval q) -
          path (RationalCoordinate.toUnitInterval (u n))| ∈ Set.Iic width :=
      Filter.Eventually.of_forall fun n => hbound q (u n) hq (by
        change (u n : ℚ) < 1
        have hbelow := (hu n).2
        have htemp : ((u n : ℚ) : ℝ) < 1 := by
          change RationalCoordinate.toUnitInterval (u n) < ⊤ at hbelow
          exact hbelow
        exact_mod_cast htemp)
    exact isClosed_Iic.mem_of_tendsto habs hbounded
  intro s t
  by_cases hs : s = ⊤
  · subst s
    by_cases ht : t = ⊤
    · have hwidth0 : 0 ≤ width := by
        have hbotTopQ : (⊥ : RationalCoordinate.UnitInterval) < ⊤ := by
          change (0 : ℚ) < 1
          norm_num
        simpa using hbound ⊥ ⊥ hbotTopQ hbotTopQ
      simp [ht, hwidth0]
    · have ht' : t < ⊤ := lt_of_le_of_ne le_top ht
      have htopCoord : RationalCoordinate.toUnitInterval ⊤ = (⊤ : unitInterval) := by
        apply Subtype.ext
        norm_num [RationalCoordinate.toUnitInterval]
      rw [htopCoord]
      simpa [abs_sub_comm] using htopBound t ht'
  · by_cases ht : t = ⊤
    · subst t
      have htopCoord : RationalCoordinate.toUnitInterval ⊤ = (⊤ : unitInterval) := by
        apply Subtype.ext
        norm_num [RationalCoordinate.toUnitInterval]
      rw [htopCoord]
      exact htopBound s (lt_of_le_of_ne le_top hs)
    · exact hbound s t (lt_of_le_of_ne le_top hs) (lt_of_le_of_ne le_top ht)

/-- A closed rational-coordinate oscillation bound is measurable in the
countable product sigma algebra. -/
theorem measurableSet_rationalCoordinateOscillationLe (width : ℝ) :
    MeasurableSet (rationalCoordinateOscillationLe width) := by
  classical
  rw [show rationalCoordinateOscillationLe width =
      ⋂ s : RationalCoordinate.UnitInterval,
        ⋂ t : RationalCoordinate.UnitInterval,
          {x : RationalCoordinate.UnitInterval → ℝ | |x s - x t| ≤ width} by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, rationalCoordinateOscillationLe]]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => by
    have h : Measurable
        (fun x : RationalCoordinate.UnitInterval → ℝ => |x s - x t|) := by
      fun_prop
    exact measurableSet_le h measurable_const

/-- A non-strict range bound is contained in every strictly wider rational
oscillation tube. The extra width is the uniform slack needed by the open
Skorokhod tube. -/
theorem rationalCoordinateOscillationLe_subset_tube
    (width margin : ℝ) (hmargin : 0 < margin) :
    rationalCoordinateOscillationLe width ⊆
      rationalCoordinateOscillationTube (width + margin) := by
  obtain ⟨q, hqpos, hqmargin⟩ := exists_rat_btwn hmargin
  intro x hx
  refine ⟨q, hqpos, ?_⟩
  intro s t
  calc
    |x s - x t| ≤ width := hx s t
    _ ≤ width + margin - q := by linarith

/-- Subtracting a constant from every coordinate preserves the range tube. -/
theorem mem_rationalCoordinateOscillationTube_sub_const_iff
    (width c : ℝ) (x : RationalCoordinate.UnitInterval → ℝ) :
    (fun t => x t - c) ∈ rationalCoordinateOscillationTube width ↔
      x ∈ rationalCoordinateOscillationTube width := by
  constructor <;> rintro ⟨margin, hmargin, hbound⟩ <;>
    refine ⟨margin, hmargin, ?_⟩ <;> intro s t
  · convert hbound s t using 1; ring_nf
  · convert hbound s t using 1; ring_nf

/-- The same rational-time tube with a real-valued uniform margin. -/
def rationalCoordinateOscillationTubeReal (width : ℝ) :
    Set (RationalCoordinate.UnitInterval → ℝ) :=
  {x | ∃ margin : ℝ, 0 < margin ∧
    ∀ s t : RationalCoordinate.UnitInterval, |x s - x t| ≤ width - margin}

/-- Rational margins and real margins define the same strict tube on the
rational-coordinate space.
-/
theorem rationalCoordinateOscillationTube_eq_real (width : ℝ) :
    rationalCoordinateOscillationTube width =
      rationalCoordinateOscillationTubeReal width := by
  ext x
  constructor
  · rintro ⟨margin, hmargin, hbound⟩
    exact ⟨margin, hmargin, hbound⟩
  · rintro ⟨margin, hmargin, hbound⟩
    obtain ⟨q, hq0, hqm⟩ := exists_rat_btwn hmargin
    refine ⟨q, hq0, ?_⟩
    intro s t
    calc
      |x s - x t| ≤ width - margin := hbound s t
      _ ≤ width - q := by linarith

/-- Positive spatial scaling changes the tube width by the same factor.
This exact algebraic identity is used with stable time-space scaling.
-/
theorem mem_rationalCoordinateOscillationTubeReal_smul_iff
    {width scale : ℝ} (hscale : 0 < scale) (x : RationalCoordinate.UnitInterval → ℝ) :
    (fun t => scale * x t) ∈ rationalCoordinateOscillationTubeReal width ↔
      x ∈ rationalCoordinateOscillationTubeReal (width / scale) := by
  constructor
  · rintro ⟨margin, hmargin, hbound⟩
    refine ⟨margin / scale, div_pos hmargin hscale, ?_⟩
    intro s t
    have hmul :
        |scale * x s - scale * x t| = scale * |x s - x t| := by
      rw [← mul_sub, abs_mul, abs_of_pos hscale]
    have hdiv := div_le_div_of_nonneg_right (hmul ▸ hbound s t) hscale.le
    have hleft : (scale * |x s - x t|) / scale = |x s - x t| := by
      field_simp
    have hright : (width - margin) / scale =
        width / scale - margin / scale := by
      field_simp
    rw [hleft, hright] at hdiv
    exact hdiv
  · rintro ⟨margin, hmargin, hbound⟩
    refine ⟨scale * margin, mul_pos hscale hmargin, ?_⟩
    intro s t
    have hmul :
        |scale * x s - scale * x t| = scale * |x s - x t| := by
      rw [← mul_sub, abs_mul, abs_of_pos hscale]
    rw [hmul]
    have hbound' := mul_le_mul_of_nonneg_left (hbound s t) hscale.le
    have hright : scale * (width / scale - margin) =
        width - scale * margin := by
      field_simp
    rw [hright] at hbound'
    exact hbound'

/-- The rational-time tube is measurable in the countable product sigma
algebra, so its probability is determined by finite-dimensional laws.
-/
theorem measurableSet_rationalCoordinateOscillationTube (width : ℝ) :
    MeasurableSet (rationalCoordinateOscillationTube width) := by
  classical
  have hbound (margin : ℚ) : MeasurableSet
      {x : RationalCoordinate.UnitInterval → ℝ |
        ∀ s t : RationalCoordinate.UnitInterval, |x s - x t| ≤ width - margin} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun s => by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun t => by
        have hst : Measurable
            (fun x : RationalCoordinate.UnitInterval → ℝ => |x s - x t|) := by
          fun_prop
        have hconst : Measurable
            (fun _ : RationalCoordinate.UnitInterval → ℝ => width - (margin : ℝ)) :=
          measurable_const
        exact measurableSet_le hst hconst
  rw [show rationalCoordinateOscillationTube width =
      ⋃ margin : ℚ,
        if 0 < (margin : ℝ) then
          {x : RationalCoordinate.UnitInterval → ℝ |
            ∀ s t : RationalCoordinate.UnitInterval, |x s - x t| ≤ width - margin}
        else ∅ by
    ext x
    simp [rationalCoordinateOscillationTube]]
  exact MeasurableSet.iUnion fun margin => by
    split_ifs
    · exact hbound margin
    · exact MeasurableSet.empty

end Skorokhod

end
