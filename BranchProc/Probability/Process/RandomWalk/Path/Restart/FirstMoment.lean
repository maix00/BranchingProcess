/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Restart.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Restart.Corridor
public import BranchProc.Probability.Process.Path.Restart.Basic
import BranchProc.Probability.Process.Path.Restart.Measurability
import BranchProc.Probability.Process.Path.Restart.Bounds

namespace BranchProc

/-!
# First moments of restarted-window path events

These definitions concern a random walk's finite real-valued history and do
not depend on a branching realization. A restarted window compares each path
coordinate with the coordinate selected by a deterministic anchor schedule.

## Public declarations

Writing $D_n(\xi)=\sum_{k<n}\xi_k$ and
$R_{c,W,n,x}=\{\xi:\operatorname{InRestartedWindows}
(c,W,\operatorname{history}(n,x,\xi))\}$, the moment is
$M_{\nu,c,W,n}(x)=\int^- \mathbf 1_{R_{c,W,n,x}}(\xi)
e^{D_n(\xi)}\,\nu(d\xi)$ and the event measure is
$\Pi_{\nu,c,W,n}(x)=\nu(R_{c,W,n,x})$. If each time-$k$ window is contained in
$(-\infty,u_k]$, then
$M_{\nu,c,W,n}(x)\le e^{u_n}\Pi_{\nu,c,W,n}(x)$ when $n\le c$, and
$M_{\nu,c,W,n}(x)\le e^{u_c+u_n}\Pi_{\nu,c,W,n}(x)$ when $c<n$. The integral
is the extended nonnegative integral. If each time-$k$ window is contained in
$[\ell_k,\infty)$, then $M_{\nu,c,W,n}(x)\ge e^{\ell_n}\Pi_{\nu,c,W,n}(x)$
when $n\le c$, and
$M_{\nu,c,W,n}(x)\ge e^{\ell_c+\ell_n}\Pi_{\nu,c,W,n}(x)$ when $c<n$.

- `BranchProc.ProbabilityTheory.RandomWalk.restartedWindowTest` and
  `restartedWindowTest_measurable`: define the real-valued finite-history
  event indicator and establish its measurability.
- `BranchProc.ProbabilityTheory.RandomWalk.restartedWindowFirstMoment`,
  `restartedWindowFirstMoment_le`, `restartedWindowFirstMoment_ge`,
  `HasRestartedWindowFirstMomentBound`,
  `hasRestartedWindowFirstMomentBound_of_probability`,
  `hasRestartedWindowFirstMomentBound_of_zero_probability`, and
  `hasRestartedWindowFirstMomentBound_horizontal`: define the associated
  first-moment event bound and derive it from probability and horizontal-window
  estimates; `restartedWindowFirstMoment_ge` gives the matching lower bound
  from lower window edges.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.Process.Path

/-- Indicator of the restarted path-window event, in the codomain used by
path-functional many-to-one identities. -/
noncomputable def restartedWindowTest {n : ℕ} (cutoff : ℕ)
    (window : ℕ → Set ℝ) : (Fin (n + 1) → ℝ) → ENNReal :=
  {history | InRestartedWindows cutoff window history}.indicator fun _ => 1

theorem restartedWindowTest_measurable {n : ℕ} (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k)) :
    Measurable (restartedWindowTest (n := n) cutoff window) :=
  measurable_const.indicator
    (measurableSet_inRestartedWindows cutoff window hwindow)

/-- A restarted-window path has a deterministic upper bound on its final
displacement.  Before the cutoff this is the current window bound; after the
cutoff it is the sum of the cutoff displacement bound and the bound relative
to the cutoff anchor. -/
private lemma displacement_le_of_inRestartedWindows {n : ℕ}
    (cutoff : ℕ) (window : ℕ → Set ℝ) (upper : ℕ → ℝ)
    (hupper : ∀ k, window k ⊆ Set.Iic (upper k))
    (initial : ℝ) (increment : ℕ → ℝ)
    (hwindow : InRestartedWindows cutoff window
      (history n initial increment)) :
    AdditivePath.displacement n increment ≤
      if n ≤ cutoff then upper n else upper cutoff + upper n := by
  simpa [history_apply, history_zero, AdditivePath.displacement_zero] using
    endpoint_sub_start_le_of_inRestartedWindows cutoff window upper hupper
      (history n initial increment) hwindow

/-- A restarted-window path has a deterministic lower bound on its final
displacement. Before the cutoff this is the current window lower edge; after
the cutoff it is the sum of the cutoff displacement lower edge and the bound
relative to the cutoff anchor. -/
private lemma le_displacement_of_inRestartedWindows {n : ℕ}
    (cutoff : ℕ) (window : ℕ → Set ℝ) (lower : ℕ → ℝ)
    (hlower : ∀ k, window k ⊆ Set.Ici (lower k))
    (initial : ℝ) (increment : ℕ → ℝ)
    (hwindow : InRestartedWindows cutoff window
      (history n initial increment)) :
    (if n ≤ cutoff then lower n else lower cutoff + lower n) ≤
      AdditivePath.displacement n increment := by
  simpa [history_apply, history_zero, AdditivePath.displacement_zero] using
    endpoint_sub_start_ge_of_inRestartedWindows cutoff window lower hlower
      (history n initial increment) hwindow

@[simp] theorem restartedWindowTest_eq_one_iff {n : ℕ} (cutoff : ℕ)
    (window : ℕ → Set ℝ) (history : Fin (n + 1) → ℝ) :
    restartedWindowTest cutoff window history = 1 ↔
      InRestartedWindows cutoff window history := by
  simp [restartedWindowTest]

@[simp] theorem restartedWindowTest_eq_zero_iff {n : ℕ} (cutoff : ℕ)
    (window : ℕ → Set ℝ) (history : Fin (n + 1) → ℝ) :
    restartedWindowTest cutoff window history = 0 ↔
      ¬InRestartedWindows cutoff window history := by
  simp [restartedWindowTest]

/-- The exponentially weighted first moment of a real increment path confined
to restarted windows. This is a one-dimensional object: it depends only on
the law of the increment path and contains no branching or root-index data.

For the tilted increment law it is exactly the analytic quantity left by the
path many-to-one formula. -/
noncomputable def restartedWindowFirstMoment
    (incrementLaw : Measure (ℕ → ℝ)) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (n : ℕ) (initial : ℝ) : ENNReal :=
  ∫⁻ increment,
    ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
      restartedWindowTest cutoff window
        (history n initial increment) ∂incrementLaw

/-- The exponential first moment in restarted windows is bounded by the
ordinary window measure times the deterministic maximal endpoint weight.
This is the bridge from Mogulskii probability estimates to the first-moment
interface used by the selected branching population. -/
theorem restartedWindowFirstMoment_le
    (incrementLaw : Measure (ℕ → ℝ)) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (upper : ℕ → ℝ) (hupper : ∀ k, window k ⊆ Set.Iic (upper k))
    (n : ℕ) (initial : ℝ) :
    restartedWindowFirstMoment incrementLaw cutoff window n initial ≤
      ENNReal.ofReal (Real.exp
        (if n ≤ cutoff then upper n else upper cutoff + upper n)) *
        restartedWindowProbability incrementLaw cutoff window n initial := by
  let event : Set (ℕ → ℝ) :=
    {increment | InRestartedWindows cutoff window
      (history n initial increment)}
  have hevent : MeasurableSet event :=
    (measurableSet_inRestartedWindows cutoff window hwindow).preimage
      (history_measurable n initial)
  unfold restartedWindowFirstMoment restartedWindowProbability
  calc
    (∫⁻ increment,
        ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
          restartedWindowTest cutoff window
            (history n initial increment) ∂incrementLaw) ≤
        ∫⁻ increment in event,
          ENNReal.ofReal (Real.exp
            (if n ≤ cutoff then upper n else upper cutoff + upper n))
          ∂incrementLaw := by
      rw [show (fun increment =>
          ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
            restartedWindowTest cutoff window
              (history n initial increment)) =
          event.indicator (fun increment =>
            ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment))) by
        funext increment
        by_cases hincrement : increment ∈ event
        · have hprop : InRestartedWindows cutoff window
              (history n initial increment) := by
            simpa [event] using hincrement
          have hcanonical : InRestartedWindows (n := n) cutoff window
              (fun k : Fin (n + 1) =>
                initial + AdditivePath.displacement k increment) := by
            simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using hprop
          simp [restartedWindowTest, hcanonical, hincrement]
        · have hnot : ¬InRestartedWindows cutoff window
              (history n initial increment) := by
            simpa [event] using hincrement
          have hcanonical : ¬InRestartedWindows (n := n) cutoff window
              (fun k : Fin (n + 1) =>
                initial + AdditivePath.displacement k increment) := by
            simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using hnot
          simp [restartedWindowTest, hcanonical, hincrement]]
      rw [MeasureTheory.lintegral_indicator hevent]
      apply MeasureTheory.setLIntegral_mono measurable_const
      intro increment hincrement
      have hsum := displacement_le_of_inRestartedWindows cutoff window upper
        hupper initial increment hincrement
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum)
    _ = _ := by
      rw [MeasureTheory.setLIntegral_const]

/-- The exponential first moment in restarted windows is bounded below by the
ordinary window measure times the deterministic minimal endpoint weight. This
is the lower-bound companion of `restartedWindowFirstMoment_le`.

It is the first-moment step used for the lower bound in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 3.4, proof, pp. 9–10. There, on the event
`V(w_n) ≤ (ε-θ)a_n` together with the window and sibling-budget conditions,
the weight satisfies `e^{-V(w_n)} ≥ e^{(θ-ε)a_n}`, so
`\mathbb{E}(X_n) ≥ e^{(θ-ε)a_n}\hat{\mathbb{P}}[V(w_n) ≤ (ε-θ)a_n, …]`. The
statement below isolates that exponential-weight comparison for arbitrary
restarted windows, with the lower window edges as the hypotheses; it does not
by itself supply the Markov restart or the spine integration. -/
theorem restartedWindowFirstMoment_ge
    (incrementLaw : Measure (ℕ → ℝ)) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (lower : ℕ → ℝ) (hlower : ∀ k, window k ⊆ Set.Ici (lower k))
    (n : ℕ) (initial : ℝ) :
    ENNReal.ofReal (Real.exp
        (if n ≤ cutoff then lower n else lower cutoff + lower n)) *
        restartedWindowProbability incrementLaw cutoff window n initial ≤
      restartedWindowFirstMoment incrementLaw cutoff window n initial := by
  let event : Set (ℕ → ℝ) :=
    {increment | InRestartedWindows cutoff window
      (history n initial increment)}
  have hevent : MeasurableSet event :=
    (measurableSet_inRestartedWindows cutoff window hwindow).preimage
      (history_measurable n initial)
  have hprobability :
      restartedWindowProbability incrementLaw cutoff window n initial =
        incrementLaw event := rfl
  have hmoment :
      restartedWindowFirstMoment incrementLaw cutoff window n initial =
        ∫⁻ increment,
          ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
            restartedWindowTest cutoff window
              (history n initial increment) ∂incrementLaw := rfl
  rw [hprobability, hmoment]
  calc
    ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then lower n else lower cutoff + lower n)) *
        incrementLaw event =
        ∫⁻ _increment in event,
          ENNReal.ofReal (Real.exp
            (if n ≤ cutoff then lower n else lower cutoff + lower n))
          ∂incrementLaw := by
      rw [MeasureTheory.setLIntegral_const]
    _ ≤ ∫⁻ increment in event,
          ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment))
          ∂incrementLaw := by
      apply MeasureTheory.setLIntegral_mono
        (displacement_measurable (E := ℝ) n).exp.ennreal_ofReal
      intro increment hincrement
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (le_displacement_of_inRestartedWindows cutoff window lower hlower
          initial increment hincrement))
    _ = ∫⁻ increment,
          ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
            restartedWindowTest cutoff window
              (history n initial increment) ∂incrementLaw := by
      rw [show (fun increment =>
            ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
              restartedWindowTest cutoff window
                (history n initial increment)) =
            event.indicator (fun increment =>
              ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment))) by
        funext increment
        by_cases hincrement : increment ∈ event
        · have hprop : InRestartedWindows cutoff window
              (history n initial increment) := by
            simpa [event] using hincrement
          have hcanonical : InRestartedWindows (n := n) cutoff window
              (fun k : Fin (n + 1) =>
                initial + AdditivePath.displacement k increment) := by
            simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using hprop
          simp [restartedWindowTest, hcanonical, hincrement]
        · have hnot : ¬InRestartedWindows cutoff window
              (history n initial increment) := by
            simpa [event] using hincrement
          have hcanonical : ¬InRestartedWindows (n := n) cutoff window
              (fun k : Fin (n + 1) =>
                initial + AdditivePath.displacement k increment) := by
            simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using hnot
          simp [restartedWindowTest, hcanonical, hincrement]]
      rw [MeasureTheory.lintegral_indicator hevent]

/-- A time-dependent bound for the restarted-window first moment, uniform
over the stated set of initial positions. This is the interface supplied by
a random-walk tube estimate. -/
def HasRestartedWindowFirstMomentBound
    (incrementLaw : Measure (ℕ → ℝ)) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (initial : Set ℝ)
    (bound : ℕ → ENNReal) : Prop :=
  ∀ n x, x ∈ initial →
    restartedWindowFirstMoment incrementLaw cutoff window n x ≤ bound n

/-- Any uniform probability estimate for the restarted windows supplies the
first-moment bound needed by the selected branching population, after inserting
the deterministic exponential endpoint factor. -/
theorem hasRestartedWindowFirstMomentBound_of_probability
    (incrementLaw : Measure (ℕ → ℝ)) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (upper : ℕ → ℝ) (hupper : ∀ k, window k ⊆ Set.Iic (upper k))
    (initial : Set ℝ) (probabilityBound : ℕ → ENNReal)
    (hprobability : ∀ n x, x ∈ initial →
      restartedWindowProbability incrementLaw cutoff window n x ≤
        probabilityBound n) :
    HasRestartedWindowFirstMomentBound incrementLaw cutoff window initial
      (fun n => ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then upper n else upper cutoff + upper n)) *
        probabilityBound n) := by
  intro n x hx
  calc
    restartedWindowFirstMoment incrementLaw cutoff window n x ≤
        ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then upper n else upper cutoff + upper n)) *
          restartedWindowProbability incrementLaw cutoff window n x :=
      restartedWindowFirstMoment_le incrementLaw cutoff window hwindow
        upper hupper n x
    _ ≤ ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then upper n else upper cutoff + upper n)) *
          probabilityBound n := by
      simpa [mul_comm] using mul_le_mul_left (hprobability n x hx)
        (ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then upper n else upper cutoff + upper n)))

/-- It suffices to prove the restarted-window probability estimate for a
walk started at zero; translation invariance makes the resulting first-moment
bound uniform over every requested initial position. -/
theorem hasRestartedWindowFirstMomentBound_of_zero_probability
    (incrementLaw : Measure (ℕ → ℝ)) (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (upper : ℕ → ℝ) (hupper : ∀ k, window k ⊆ Set.Iic (upper k))
    (initial : Set ℝ) (probabilityBound : ℕ → ENNReal)
    (hprobability : ∀ n,
      restartedWindowProbability incrementLaw cutoff window n 0 ≤
        probabilityBound n) :
    HasRestartedWindowFirstMomentBound incrementLaw cutoff window initial
      (fun n => ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then upper n else upper cutoff + upper n)) *
        probabilityBound n) := by
  apply hasRestartedWindowFirstMomentBound_of_probability incrementLaw
    cutoff window hwindow upper hupper initial probabilityBound
  intro n x _
  rw [restartedWindowProbability_eq_zeroInitial]
  exact hprobability n

/-- For canonical IID increments, the first moment in a constant restarted
horizontal tube is controlled entirely by the two ordinary horizontal-tube
probabilities.  This is the direct interface from a Mogulskii estimate to the
restarted selected-population argument. -/
theorem hasRestartedWindowFirstMomentBound_horizontal
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a width : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hwidth : 0 ≤ width)
    (cutoff : ℕ) (initial : Set ℝ) :
    HasRestartedWindowFirstMomentBound
      (iidSequenceLaw ν) cutoff
      (fun _ => Set.Icc (-a * width) ((1 - a) * width)) initial
      (fun n => ENNReal.ofReal (Real.exp
          (if n ≤ cutoff then (1 - a) * width
            else (1 - a) * width + (1 - a) * width)) *
        if n ≤ cutoff then
          horizontalTubeProbability
            (iidSequenceLaw ν) a width n
        else
          horizontalTubeProbability
              (iidSequenceLaw ν) a width cutoff *
          horizontalTubeProbability
              (iidSequenceLaw ν) a width
                (n - cutoff)) := by
  apply hasRestartedWindowFirstMomentBound_of_zero_probability
    (iidSequenceLaw ν) cutoff
    (fun _ => Set.Icc (-a * width) ((1 - a) * width))
    (fun _ => measurableSet_Icc)
    (fun _ => (1 - a) * width)
    (fun _ => Set.Icc_subset_Iic_self) initial
  intro n
  exact le_of_eq (restartedWindowProbability_horizontal_eq
    ν ha0 ha1 hwidth cutoff n 0)

end ProbabilityTheory.RandomWalk
