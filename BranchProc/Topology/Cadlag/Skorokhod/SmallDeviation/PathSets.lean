/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Endpoint
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Scaling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace BranchProc

/-!
# Path sets for small deviations

These deterministic operations describe spatial scaling, a range tube, a
spatial corridor, an observation at one time, and agreement on a time
interval. They do not depend on a process law.

## Public declarations

- `rangeTubeStartingAtZero a` is the zero-start event with path-range diameter
  strictly less than `2a`; positive spatial scaling transports width `a` to
  `a / c`.
- `corridorStartingAtZero lower upper` is the zero-start strict corridor.
  `scaleSet c G` is the image of a path set under spatial scaling.
- `endpointWindow t lower upper G` imposes `lower < f t ≤ upper` on `G`;
  `segmentExtension s t G` consists of paths agreeing with a member of `G`
  throughout `[s,t]`.
- The membership characterizations `mem_scaleSet_iff`,
  `mem_endpointWindow_iff`, and `mem_segmentExtension_iff`, the endpoint-event
  inclusion `rangeInOpenIntervalEndsIn_subset_endpointWindow`, and the Borel
  measurability results specify these path-set operations.
- `centeredCorridor_subset_rangeTube` embeds the centered corridor
  `(-a,a)` into the zero-start range tube of half-width `a`.

The basic sets are
\(\{f:f(0)=0,\ \exists\eta>0,\ \forall s,t,\
|f(s)-f(t)|\le2a-\eta\}\) and
\(\{f:f(0)=0,\ \exists\delta>0,\ \forall t,\
l+\delta\le f(t)\le u-\delta\}\).
An endpoint window intersects a path set with \(l<f(t_0)\le u\), while a
segment extension agrees with one member throughout \([s,t]\).
-/

@[expose] public section

namespace Skorokhod

open _root_.Set

/-- Paths starting at zero whose range has diameter strictly less than
`2 * halfWidth`. -/
def rangeTubeStartingAtZero (halfWidth : ℝ) :
    Set (CadlagPath unitInterval ℝ) :=
  {f | f ⊥ = 0} ∩ oscillationInOpenTube (2 * halfWidth)

/-- Positive spatial scaling pulls the centered range tube back to the tube
with half-width divided by the scale. -/
theorem mem_rangeTubeStartingAtZero_scalePath_iff
    {halfWidth scale : ℝ} (hscale : 0 < scale)
    (path : CadlagPath unitInterval ℝ) :
    scalePath scale path ∈ rangeTubeStartingAtZero halfWidth ↔
      path ∈ rangeTubeStartingAtZero (halfWidth / scale) := by
  change (scale * path ⊥ = 0 ∧
      scalePath scale path ∈ oscillationInOpenTube (2 * halfWidth)) ↔
    (path ⊥ = 0 ∧ path ∈ oscillationInOpenTube (2 * (halfWidth / scale)))
  constructor
  · rintro ⟨hzero, hosc⟩
    have hpathZero : path ⊥ = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hscale.ne'
    have hwidth : (2 * halfWidth) / scale = 2 * (halfWidth / scale) := by ring
    exact ⟨hpathZero, by
      simpa [hwidth] using
        (mem_oscillationInOpenTube_scalePath_iff hscale path).mp hosc⟩
  · rintro ⟨hzero, hosc⟩
    refine ⟨by simp [hzero], ?_⟩
    have hwidth : (2 * halfWidth) / scale = 2 * (halfWidth / scale) := by ring
    have hosc' : path ∈ oscillationInOpenTube ((2 * halfWidth) / scale) := by
      simpa [hwidth] using hosc
    have hscaled :=
      (mem_oscillationInOpenTube_scalePath_iff hscale path).mpr hosc'
    exact hscaled

/-- Paths starting at zero and lying uniformly inside a spatial corridor. -/
def corridorStartingAtZero (lower upper : ℝ) :
    Set (CadlagPath unitInterval ℝ) :=
  {f | f ⊥ = 0} ∩ rangeInOpenInterval lower upper

/-- Spatial scaling of a set of càdlàg paths. -/
def scaleSet (scale : ℝ) (G : Set (CadlagPath unitInterval ℝ)) :
    Set (CadlagPath unitInterval ℝ) :=
  scalePath scale '' G

/-- Restrict a path set by `lower < f(time) ≤ upper`. -/
def endpointWindow (time : unitInterval) (lower upper : ℝ)
    (G : Set (CadlagPath unitInterval ℝ)) :
    Set (CadlagPath unitInterval ℝ) :=
  G ∩ {f | f time ∈ Set.Ioc lower upper}

/-- All càdlàg paths agreeing on a closed time interval with some member of
`G`. Values outside that interval are unconstrained. -/
def segmentExtension (start finish : unitInterval)
    (G : Set (CadlagPath unitInterval ℝ)) :
    Set (CadlagPath unitInterval ℝ) :=
  {f | ∃ g ∈ G, ∀ t, start ≤ t → t ≤ finish → f t = g t}

@[simp]
theorem mem_scaleSet_iff {scale : ℝ} {G : Set (CadlagPath unitInterval ℝ)}
    {f : CadlagPath unitInterval ℝ} :
    f ∈ scaleSet scale G ↔ ∃ g ∈ G, ∀ t, f t = scale * g t := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, fun _ => rfl⟩
  · rintro ⟨g, hg, hfg⟩
    exact ⟨g, hg, (CadlagPath.ext fun t => (hfg t).symm)⟩

@[simp]
theorem mem_endpointWindow_iff {time : unitInterval} {lower upper : ℝ}
    {G : Set (CadlagPath unitInterval ℝ)} {f : CadlagPath unitInterval ℝ} :
    f ∈ endpointWindow time lower upper G ↔
      f ∈ G ∧ lower < f time ∧ f time ≤ upper := Iff.rfl

/-- An endpoint value in the open interval `(endpointLower, endpointUpper)`
also lies in the half-open interval `(endpointLower, endpointUpper]`. -/
theorem rangeInOpenIntervalEndsIn_subset_endpointWindow
    (lower upper endpointLower endpointUpper : ℝ) :
    rangeInOpenIntervalEndsIn lower upper endpointLower endpointUpper ⊆
      endpointWindow ⊤ endpointLower endpointUpper
        (rangeInOpenInterval lower upper) := by
  rintro f ⟨hpath, hendpoint⟩
  exact ⟨hpath, hendpoint.1, hendpoint.2.le⟩

theorem measurableSet_endpointWindow_top
    (lower upper : ℝ) {G : Set (CadlagPath unitInterval ℝ)}
    (hG : MeasurableSet G) :
    MeasurableSet (endpointWindow ⊤ lower upper G) := by
  exact hG.inter (MeasurableSet.preimage measurableSet_Ioc
    continuous_apply_top.measurable)

@[simp]
theorem mem_segmentExtension_iff {start finish : unitInterval}
    {G : Set (CadlagPath unitInterval ℝ)} {f : CadlagPath unitInterval ℝ} :
    f ∈ segmentExtension start finish G ↔
      ∃ g ∈ G, ∀ t, start ≤ t → t ≤ finish → f t = g t := Iff.rfl

theorem measurableSet_rangeTubeStartingAtZero (halfWidth : ℝ) :
    MeasurableSet (rangeTubeStartingAtZero halfWidth) :=
  (measurableSet_singleton 0).preimage continuous_apply_bot.measurable |>.inter
    (measurableSet_oscillationInOpenTube (2 * halfWidth))

theorem measurableSet_corridorStartingAtZero (lower upper : ℝ) :
    MeasurableSet (corridorStartingAtZero lower upper) :=
  (measurableSet_singleton 0).preimage continuous_apply_bot.measurable |>.inter
    (measurableSet_rangeInOpenInterval lower upper)

/-- The centered corridor is contained in the range tube of the same
half-width. -/
theorem centeredCorridor_subset_rangeTube (halfWidth : ℝ) :
    corridorStartingAtZero (-halfWidth) halfWidth ⊆
      rangeTubeStartingAtZero halfWidth := by
  intro f hf
  rcases hf with ⟨hzero, margin, hmargin, hrange⟩
  refine ⟨hzero, margin, hmargin, ?_⟩
  intro s t
  have hs := hrange s
  have ht := hrange t
  have hsub : -(2 * halfWidth - 2 * margin) ≤ f s - f t ∧
      f s - f t ≤ 2 * halfWidth - 2 * margin := by
    constructor <;> linarith
  have habs : |f s - f t| ≤ 2 * halfWidth - 2 * margin :=
    abs_le.mpr hsub
  have hdist : dist (f s) (f t) ≤ 2 * halfWidth - 2 * margin := by
    simpa [Real.dist_eq] using habs
  linarith

end Skorokhod

end
