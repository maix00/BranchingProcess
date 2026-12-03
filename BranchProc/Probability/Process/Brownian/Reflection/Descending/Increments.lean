/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.Transform.Continuous

public import BranchProc.Probability.Process.Brownian.PathLaw.ContinuousPathLaw
public import BranchProc.Probability.Process.Path.FirstPassage.Descending
import BranchProc.Probability.Process.Brownian.Independence.FirstPassage
import BranchProc.Probability.Process.Path.FirstPassage.DescendingRestart

namespace BranchProc

/-!
# Increments of Brownian descending hitting times

## Public declarations

- `BranchProc.ProbabilityTheory.IsBrownianReal.indepFun_descendingHittingTime_increment`:
  for $x,y>0$, the increment $\tau_{x+y}-\tau_x$ is independent of
  $\tau_x$, where $\tau_z=\inf\{t:B_t\le-z\}$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.indepFun_descendingHittingTime_increment_frozenPast`:
  the increment is independent of the entire Brownian path stopped at
  $\tau_x$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.indepFun_descendingHittingTime_increment_past`:
  the increment is independent of any measurable family of hitting times
  at levels at most $x$.
- `BranchProc.ProbabilityTheory.IsBrownianReal.measure_descendingHittingTime_increment_eq`:
  the same increment has the law of $\tau_y$.

The proof combines the first-passage strong Markov property with the
pathwise restart identity. This is the independent-increment step of
the Lévy decomposition invoked in Erwin Bolthausen,
*On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Lemma 2.3, equation (2.2),
Ann. Probab. 4(3) (1976), 480--485, DOI 10.1214/aop/1176996098.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory
open scoped _root_.NNReal

/-- A Brownian descending hitting-time increment is independent of
the complete path stopped at the preceding level. -/
theorem IsBrownianReal.indepFun_descendingHittingTime_increment_frozenPast
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u))
    {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) :
    (fun ω => (((descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) (x + y)).untopA -
      (descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) x).untopA : ℝ≥0) :
      WithTop ℝ≥0)) ⟂ᵢ[P]
    (fun ω => freezeAfter (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω)
      (descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) x).untopA) := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  let F : Ω → C(ℝ≥0, ℝ) := fun ω =>
    shiftToZero (pathB ω) (descendingHittingTime (pathB ω) x).untopA
  let G : Ω → C(ℝ≥0, ℝ) := fun ω =>
    freezeAfter (pathB ω) (descendingHittingTime (pathB ω) x).untopA
  have hpathB : Measurable pathB := BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable
  have hdesc : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t : ℝ≥0, pathB ω t < a :=
    ae_of_ae_map hpathB.aemeasurable
      (BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousPath_unboundedBelow (hB := hB) hBmeasurable)
  have hfinite (z : ℝ≥0) :
      ∀ᵐ ω ∂P, descendingHittingTime (pathB ω) z ≠ ⊤ := by
    filter_upwards [hdesc] with ω hω
    intro htop
    obtain ⟨u, hu⟩ := hω (-(z : ℝ))
    have hnever := (firstPassageBelow_eq_top_iff
      (pathB ω) (-(z : ℝ))).mp htop u
    exact (not_lt_of_ge hu.le) hnever
  have hzero : ∀ᵐ ω ∂P, pathB ω 0 = 0 := by
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hBmeasurable,
      hB.eval_zero_ae_eq_zero] with ω hω hω0
    rw [hω 0]
    exact hω0
  have hfuture :
      (fun ω => descendingHittingTime (F ω) y) =ᵐ[P]
      (fun ω => (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)) := by
    filter_upwards [hfinite x, hfinite (x + y), hzero]
      with ω hxfin hxyfin hω0
    obtain ⟨tx, htx⟩ := WithTop.ne_top_iff_exists.mp hxfin
    obtain ⟨txy, htxy⟩ := WithTop.ne_top_iff_exists.mp hxyfin
    have hstart : -(x : ℝ) < pathB ω 0 := by
      rw [hω0]
      exact neg_lt_zero.mpr (by exact_mod_cast hx)
    have hrestart := descendingHittingTime_shiftToZero_eq
      (pathB ω) x y hy hstart htx.symm htxy.symm
    have htxA : (descendingHittingTime (pathB ω) x).untopA = tx := by
      rw [← htx]
      rfl
    have htxyA : (descendingHittingTime (pathB ω) (x + y)).untopA = txy := by
      rw [← htxy]
      rfl
    change descendingHittingTime
      (shiftToZero (pathB ω) (descendingHittingTime (pathB ω) x).untopA) y =
      (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)
    rw [htxA, htxyA]
    exact hrestart
  have hInd : F ⟂ᵢ[P] G :=
    BranchProc.ProbabilityTheory.IsBrownianReal.indepFun_shiftToZero_freezeAfter_firstPassageBelow (hB := hB)
      hBmeasurable (-(x : ℝ))
  have hcomp :
      (fun ω => descendingHittingTime (F ω) y) ⟂ᵢ[P] G := by
    simpa only [Function.comp_def, id_eq] using
      hInd.comp (measurable_descendingHittingTime y) measurable_id
  exact hcomp.congr hfuture .rfl

/-- A Brownian descending hitting-time increment is independent of
all preceding hitting times, jointly. -/
theorem IsBrownianReal.indepFun_descendingHittingTime_increment_past
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u))
    {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y)
    (levels : ι → ℝ≥0) (hle : ∀ i, levels i ≤ x) :
    (fun ω => (((descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) (x + y)).untopA -
      (descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) x).untopA : ℝ≥0) :
      WithTop ℝ≥0)) ⟂ᵢ[P]
    (fun ω i => descendingHittingTime
      (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) (levels i)) := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  let G : Ω → C(ℝ≥0, ℝ) := fun ω =>
    freezeAfter (pathB ω) (descendingHittingTime (pathB ω) x).untopA
  let past : C(ℝ≥0, ℝ) → (ι → WithTop ℝ≥0) := fun f i =>
    descendingHittingTime f (levels i)
  have hpastMeas : Measurable past := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_descendingHittingTime (levels i)
  have hcomp :
      (fun ω => (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0))
        ⟂ᵢ[P] (past ∘ G) :=
    (BranchProc.ProbabilityTheory.IsBrownianReal.indepFun_descendingHittingTime_increment_frozenPast (hB := hB)
      hBmeasurable hx hy).comp measurable_id hpastMeas
  have hpathB : Measurable pathB := BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable
  have hdesc : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t : ℝ≥0, pathB ω t < a :=
    ae_of_ae_map hpathB.aemeasurable
      (BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousPath_unboundedBelow (hB := hB) hBmeasurable)
  have hfinite : ∀ᵐ ω ∂P, descendingHittingTime (pathB ω) x ≠ ⊤ := by
    filter_upwards [hdesc] with ω hω
    intro htop
    obtain ⟨u, hu⟩ := hω (-(x : ℝ))
    have hnever := (firstPassageBelow_eq_top_iff
      (pathB ω) (-(x : ℝ))).mp htop u
    exact (not_lt_of_ge hu.le) hnever
  have hpast : (past ∘ G) =ᵐ[P]
      (fun ω i => descendingHittingTime (pathB ω) (levels i)) := by
    filter_upwards [hfinite] with ω hxfin
    obtain ⟨tx, htx⟩ := WithTop.ne_top_iff_exists.mp hxfin
    funext i
    change descendingHittingTime
      (freezeAfter (pathB ω) (descendingHittingTime (pathB ω) x).untopA)
      (levels i) = descendingHittingTime (pathB ω) (levels i)
    have htxA : (descendingHittingTime (pathB ω) x).untopA = tx := by
      rw [← htx]
      rfl
    rw [htxA]
    exact descendingHittingTime_freezeAfter_eq_of_le
      (pathB ω) (hle i) htx.symm
  exact hcomp.congr .rfl hpast

/-- A Brownian descending hitting-time increment is independent of
the preceding hitting time. -/
theorem IsBrownianReal.indepFun_descendingHittingTime_increment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u))
    {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) :
    (fun ω => (((descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) (x + y)).untopA -
      (descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) x).untopA : ℝ≥0) :
      WithTop ℝ≥0)) ⟂ᵢ[P]
    (fun ω => descendingHittingTime
      (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) x) := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  have hpathB : Measurable pathB := BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable
  have hdesc : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t : ℝ≥0, pathB ω t < a :=
    ae_of_ae_map hpathB.aemeasurable
      (BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousPath_unboundedBelow (hB := hB) hBmeasurable)
  have hfinite (z : ℝ≥0) :
      ∀ᵐ ω ∂P, descendingHittingTime (pathB ω) z ≠ ⊤ := by
    filter_upwards [hdesc] with ω hω
    intro htop
    obtain ⟨u, hu⟩ := hω (-(z : ℝ))
    have hnever := (firstPassageBelow_eq_top_iff
      (pathB ω) (-(z : ℝ))).mp htop u
    exact (not_lt_of_ge hu.le) hnever
  have hzero : ∀ᵐ ω ∂P, pathB ω 0 = 0 := by
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hBmeasurable,
      hB.eval_zero_ae_eq_zero] with ω hω hω0
    rw [hω 0]
    exact hω0
  let F : Ω → C(ℝ≥0, ℝ) := fun ω =>
    shiftToZero (pathB ω) (descendingHittingTime (pathB ω) x).untopA
  let G : Ω → C(ℝ≥0, ℝ) := fun ω =>
    freezeAfter (pathB ω) (descendingHittingTime (pathB ω) x).untopA
  have hInd : F ⟂ᵢ[P] G :=
    BranchProc.ProbabilityTheory.IsBrownianReal.indepFun_shiftToZero_freezeAfter_firstPassageBelow (hB := hB)
      hBmeasurable (-(x : ℝ))
  have hcomp :
      (fun ω => descendingHittingTime (F ω) y) ⟂ᵢ[P]
        (fun ω => descendingHittingTime (G ω) x) := by
    simpa only [Function.comp_def] using
      hInd.comp (measurable_descendingHittingTime y)
        (measurable_descendingHittingTime x)
  have hfuture :
      (fun ω => descendingHittingTime (F ω) y) =ᵐ[P]
      (fun ω => (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)) := by
    filter_upwards [hfinite x, hfinite (x + y), hzero]
      with ω hxfin hxyfin hω0
    obtain ⟨tx, htx⟩ := WithTop.ne_top_iff_exists.mp hxfin
    obtain ⟨txy, htxy⟩ := WithTop.ne_top_iff_exists.mp hxyfin
    have hstart : -(x : ℝ) < pathB ω 0 := by
      rw [hω0]
      exact neg_lt_zero.mpr (by exact_mod_cast hx)
    have hrestart := descendingHittingTime_shiftToZero_eq
      (pathB ω) x y hy hstart htx.symm htxy.symm
    have htxA : (descendingHittingTime (pathB ω) x).untopA = tx := by
      rw [← htx]
      rfl
    have htxyA : (descendingHittingTime (pathB ω) (x + y)).untopA = txy := by
      rw [← htxy]
      rfl
    change descendingHittingTime
      (shiftToZero (pathB ω) (descendingHittingTime (pathB ω) x).untopA) y =
      (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)
    rw [htxA, htxyA]
    exact hrestart
  have hpast :
      (fun ω => descendingHittingTime (G ω) x) =ᵐ[P]
      (fun ω => descendingHittingTime (pathB ω) x) := by
    filter_upwards [hfinite x] with ω hxfin
    obtain ⟨tx, htx⟩ := WithTop.ne_top_iff_exists.mp hxfin
    have hfreeze := firstPassageBelow_freezeAfter_eq
      (pathB ω) (-(x : ℝ)) tx htx.symm
    change descendingHittingTime
      (freezeAfter (pathB ω) (descendingHittingTime (pathB ω) x).untopA) x =
        descendingHittingTime (pathB ω) x
    rw [← htx]
    exact hfreeze
  exact hcomp.congr hfuture hpast

/-- A Brownian descending hitting-time increment of level length `y`
has the same distribution as the hitting time of level `y`. -/
theorem IsBrownianReal.measure_descendingHittingTime_increment_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBmeasurable : ∀ u, Measurable (B u))
    {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) :
    P.map (fun ω => (((descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) (x + y)).untopA -
      (descendingHittingTime
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable ω) x).untopA : ℝ≥0) :
      WithTop ℝ≥0)) =
    (P.map (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable)).map
      (fun f => descendingHittingTime f y) := by
  let pathB := BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hBmeasurable
  let F : Ω → C(ℝ≥0, ℝ) := fun ω =>
    shiftToZero (pathB ω) (descendingHittingTime (pathB ω) x).untopA
  have hpathB : Measurable pathB := BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hBmeasurable
  have hF : Measurable F :=
    measurable_shiftToZero.comp
      (hpathB.prodMk
        (((measurable_descendingHittingTime x).comp hpathB).untopA))
  have hdesc : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t : ℝ≥0, pathB ω t < a :=
    ae_of_ae_map hpathB.aemeasurable
      (BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousPath_unboundedBelow (hB := hB) hBmeasurable)
  have hfinite (z : ℝ≥0) :
      ∀ᵐ ω ∂P, descendingHittingTime (pathB ω) z ≠ ⊤ := by
    filter_upwards [hdesc] with ω hω
    intro htop
    obtain ⟨u, hu⟩ := hω (-(z : ℝ))
    have hnever := (firstPassageBelow_eq_top_iff
      (pathB ω) (-(z : ℝ))).mp htop u
    exact (not_lt_of_ge hu.le) hnever
  have hzero : ∀ᵐ ω ∂P, pathB ω 0 = 0 := by
    filter_upwards [BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap_ae_eq (hB := hB) hBmeasurable,
      hB.eval_zero_ae_eq_zero] with ω hω hω0
    rw [hω 0]
    exact hω0
  have hfuture :
      (fun ω => descendingHittingTime (F ω) y) =ᵐ[P]
      (fun ω => (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)) := by
    filter_upwards [hfinite x, hfinite (x + y), hzero]
      with ω hxfin hxyfin hω0
    obtain ⟨tx, htx⟩ := WithTop.ne_top_iff_exists.mp hxfin
    obtain ⟨txy, htxy⟩ := WithTop.ne_top_iff_exists.mp hxyfin
    have hstart : -(x : ℝ) < pathB ω 0 := by
      rw [hω0]
      exact neg_lt_zero.mpr (by exact_mod_cast hx)
    have hrestart := descendingHittingTime_shiftToZero_eq
      (pathB ω) x y hy hstart htx.symm htxy.symm
    have htxA : (descendingHittingTime (pathB ω) x).untopA = tx := by
      rw [← htx]
      rfl
    have htxyA : (descendingHittingTime (pathB ω) (x + y)).untopA = txy := by
      rw [← htxy]
      rfl
    change descendingHittingTime
      (shiftToZero (pathB ω) (descendingHittingTime (pathB ω) x).untopA) y =
      (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)
    rw [htxA, htxyA]
    exact hrestart
  have hshift : P.map F = P.map pathB := by
    have h := BranchProc.ProbabilityTheory.IsBrownianReal.measure_shiftToZero_firstPassageBelow_eq (hB := hB)
      hBmeasurable (-(x : ℝ))
    have hshiftMeas : Measurable (fun f : C(ℝ≥0, ℝ) =>
        shiftToZero f (firstPassageBelow f (-(x : ℝ))).untopA) :=
      measurable_shiftToZero.comp
        (measurable_id.prodMk (measurable_firstPassageBelow _).untopA)
    calc
      P.map F = (P.map pathB).map
          (fun f => shiftToZero f (firstPassageBelow f (-(x : ℝ))).untopA) := by
        exact (Measure.map_map hshiftMeas hpathB).symm
      _ = P.map pathB := h
  calc
    P.map (fun ω => (((descendingHittingTime (pathB ω) (x + y)).untopA -
        (descendingHittingTime (pathB ω) x).untopA : ℝ≥0) : WithTop ℝ≥0)) =
        P.map (fun ω => descendingHittingTime (F ω) y) :=
      Measure.map_congr hfuture.symm
    _ = (P.map F).map (fun f => descendingHittingTime f y) :=
      (Measure.map_map (measurable_descendingHittingTime y) hF).symm
    _ = (P.map pathB).map (fun f => descendingHittingTime f y) := by rw [hshift]

end ProbabilityTheory

end
