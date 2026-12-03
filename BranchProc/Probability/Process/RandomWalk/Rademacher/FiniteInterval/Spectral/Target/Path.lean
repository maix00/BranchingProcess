/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Rademacher.FiniteInterval.Path
public import BranchProc.Probability.Kernel.FiniteState.Matrix
public import BranchProc.Probability.Kernel.Step.Endpoint

namespace BranchProc

/-!
# Path interpretation of finite spectral target masses

## Public declarations

The public declarations in this module are:

All names below are declarations in
`ProbabilityTheory.RandomWalk.Rademacher.FiniteInterval`.

For $T\subseteq\operatorname{Fin}(N)$, write
$T_{\mathrm{site}}=\{i.val+1:i\in T\}$,
$P_N=\texttt{intervalRademacherKernel}(N)$,
$K_N=\texttt{intervalKernel}(N)$, $x=start.val+1$, and
$S_j=\texttt{AdditivePath.displacement}(j,\texttt{rademacherIncrementPath}(\omega))$.

- `intervalRademacher_endsInPrefix_iff_pathEvent` identifies a finite
  killed path ending in a target after $n$ steps with survival of all its
  partial sums and membership of its terminal coordinate in that target:
  $\mathrm{EndsInPrefix}(start,T,n,\omega)\iff
  (\forall j\le n,\ 1\le x+S_j\le N)\land x+S_n\in T_{\mathrm{site}}$.
- `intervalRademacherKernel_pow_apply_finset_eq_iidPathEvent` states that
  the killed-kernel mass of a finite target equals the IID Rademacher
  probability of staying in the interval and ending in that target:
  $P_N^n(start,T)=\mathbb P(\forall j\le n,\ 1\le x+S_j\le N,
  \ x+S_n\in T_{\mathrm{site}})$.
- `ofReal_intervalKernel_pow_apply_finset_eq_iidPathEvent` gives the same
  equality for the real-valued interval matrix, after applying
  $\operatorname{ENNReal.ofReal}$ to its finite mass:
  $\operatorname{ENNReal.ofReal}(\sum_{y\in T}K_N^n(start,y))=
  \mathbb P(\forall j\le n,\ 1\le x+S_j\le N,\ x+S_n\in T_{\mathrm{site}})$.

A target mass of the killed interval matrix is exactly the Rademacher
probability of staying in the finite interval and ending in the target.
This is the bridge needed before applying the closed-event Portmanteau
inequality to spectral lower bounds.
-/

open _root_.MeasureTheory _root_.Set
open scoped _root_.BigOperators _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.RandomWalk.Rademacher.FiniteInterval
open _root_.ProbabilityTheory


private lemma intervalRademacher_runPartialSteps_eq_some_iff
    {interiorCount n : ℕ} (start finish : Fin interiorCount)
    (branch : ℕ → Bool) :
    Kernel.runPartialSteps intervalRademacherStep n start
        (Combinatorics.Sequence.blockCoordinates 0 n branch) = some finish ↔
      rademacherStaysInInterval interiorCount n (intervalSite start) branch ∧
        intervalSite finish = intervalSite start +
          AdditivePath.displacement n (rademacherIncrementPath branch) := by
  induction n generalizing start finish branch with
  | zero =>
      simp only [Kernel.runPartialSteps,
        Option.some.injEq, rademacherStaysInInterval,
        AdditivePath.displacement_zero, add_zero]
      constructor
      · intro h
        subst finish
        simp [intervalSite]
      · intro h
        apply Fin.ext
        have h' := h
        simp [intervalSite] at h'
        exact_mod_cast h'.symm
  | succ n ih =>
      change
        (intervalRademacherStep start (branch 0)).bind
          (fun next => Kernel.runPartialSteps intervalRademacherStep n next
            (Combinatorics.Sequence.blockCoordinates 0 n (fun k => branch (k + 1)))) =
          some finish ↔ _
      cases hstep : intervalRademacherStep start (branch 0) with
      | none =>
          have hkill : ¬ (1 ≤ intervalSite start + rademacherOfBool (branch 0) ∧
              intervalSite start + rademacherOfBool (branch 0) ≤ interiorCount) := by
            rw [← intervalRademacherStep_isSome_iff]
            simp [hstep]
          simp only [Option.bind_none, rademacherStaysInInterval]
          constructor
          · intro h
            simp at h
          · intro h
            have hvalid' :
                1 ≤ intervalSite start + rademacherOfBool (branch 0) ∧
                  intervalSite start + rademacherOfBool (branch 0) ≤ interiorCount :=
              ⟨h.1.1, h.1.2.1⟩
            exact False.elim (hkill hvalid')
      | some next =>
          have hsite : intervalSite next =
              intervalSite start + rademacherOfBool (branch 0) :=
            (intervalRademacherStep_eq_some_iff start (branch 0) next).mp hstep
          have hvalid :
              1 ≤ intervalSite start + rademacherOfBool (branch 0) ∧
                intervalSite start + rademacherOfBool (branch 0) ≤ interiorCount :=
            (intervalRademacherStep_isSome_iff start (branch 0)).mp (by simp [hstep])
          simp only [Option.bind_some]
          rw [ih next finish (fun k => branch (k + 1))]
          have hsum : AdditivePath.displacement (n + 1) (rademacherIncrementPath branch) =
              rademacherOfBool (branch 0) +
                AdditivePath.displacement n (fun k => rademacherOfBool (branch (k + 1))) := by
            rw [AdditivePath.displacement_succ_eq_head_add_tail]
            change rademacherIncrementPath branch 0 +
                AdditivePath.displacement n (incrementTail (rademacherIncrementPath branch)) = _
            congr 1
          have htailSum :
              AdditivePath.displacement n (rademacherIncrementPath (fun k => branch (k + 1))) =
                AdditivePath.displacement n (fun k => rademacherOfBool (branch (k + 1))) := by
            rfl
          constructor
          · rintro ⟨hstay, hend⟩
            refine ⟨⟨hvalid.1, hvalid.2, ?_⟩, ?_⟩
            · simpa [hsite] using hstay
            · calc
                intervalSite finish = intervalSite next +
                    AdditivePath.displacement n (rademacherIncrementPath fun k => branch (k + 1)) := hend
                _ = intervalSite start +
                    (rademacherOfBool (branch 0) +
                      AdditivePath.displacement n (rademacherIncrementPath fun k => branch (k + 1))) := by
                  rw [hsite]
                  ring
                _ = intervalSite start +
                    AdditivePath.displacement (n + 1) (rademacherIncrementPath branch) := by
                  rw [htailSum, hsum]
          · rintro ⟨⟨hlo, hhi, hstay⟩, hend⟩
            refine ⟨?_, ?_⟩
            · simpa [hsite] using hstay
            · calc
                intervalSite finish = intervalSite start +
                    AdditivePath.displacement (n + 1) (rademacherIncrementPath branch) := hend
                _ = intervalSite start +
                    (rademacherOfBool (branch 0) +
                      AdditivePath.displacement n (rademacherIncrementPath fun k => branch (k + 1))) := by
                  rw [hsum, htailSum]
                _ = intervalSite next +
                    AdditivePath.displacement n (rademacherIncrementPath fun k => branch (k + 1)) := by
                  rw [← add_assoc, hsite]

private lemma runPartialSteps_endsIn_iff_exists_eq
    {α ξ : Type*} (step : α → ξ → Option α)
    {target : Set α} {n : ℕ} {start : α} {history : Fin n → ξ} :
    Kernel.EndsIn step target n start history ↔
      ∃ finish, finish ∈ target ∧
    Kernel.runPartialSteps step n start history = some finish := by
  simp only [Kernel.EndsIn, Set.mem_image]
  constructor
  · rintro ⟨finish, hfinish, hEq⟩
    exact ⟨finish, hfinish, hEq.symm⟩
  · rintro ⟨finish, hfinish, hEq⟩
    exact ⟨finish, hfinish, hEq.symm⟩

/-- The endpoint set of a finite killed Rademacher history is exactly the
set of sums of its surviving increments whose terminal state is selected. -/
theorem intervalRademacher_endsInPrefix_iff_pathEvent
    {interiorCount n : ℕ} (start : Fin interiorCount)
    (target : Finset (Fin interiorCount)) (branch : ℕ → Bool) :
    Kernel.EndsInPrefix intervalRademacherStep (target : Set (Fin interiorCount))
        n start branch ↔
      rademacherStaysInInterval interiorCount n (intervalSite start) branch ∧
        intervalSite start + AdditivePath.displacement n (rademacherIncrementPath branch) ∈
          intervalSite '' (target : Set (Fin interiorCount)) := by
  rw [Kernel.EndsInPrefix, runPartialSteps_endsIn_iff_exists_eq]
  constructor
  · rintro ⟨finish, hfinish, hrun⟩
    have hpath := (intervalRademacher_runPartialSteps_eq_some_iff
      start finish branch).mp hrun
    refine ⟨hpath.1, ?_⟩
    rw [← hpath.2]
    exact ⟨finish, hfinish, rfl⟩
  · rintro ⟨hstay, ⟨finish, hfinish, hend⟩⟩
    refine ⟨finish, hfinish, ?_⟩
    exact (intervalRademacher_runPartialSteps_eq_some_iff
      start finish branch).mpr ⟨hstay, hend⟩

private lemma measurableSet_intervalRademacherPathTarget
    {interiorCount n : ℕ} (start : Fin interiorCount)
    (target : Finset (Fin interiorCount)) :
    MeasurableSet {increment : ℕ → ℝ |
      InClosedInterval 1 interiorCount n (intervalSite start) increment ∧
        intervalSite start + AdditivePath.displacement n increment ∈
          intervalSite '' (target : Set (Fin interiorCount))} := by
  rw [Set.ofPred_and]
  apply (measurableSet_inClosedInterval 1 interiorCount n
    (intervalSite start)).inter
  have hfinite : (intervalSite '' (target : Set (Fin interiorCount))).Finite :=
    target.finite_toSet.image intervalSite
  exact hfinite.measurableSet.preimage
    (measurable_const.add (displacement_measurable n))

/-- Target mass of the killed Rademacher kernel equals the IID increment
probability of staying in the interval and ending in a chosen finite set. -/
theorem intervalRademacherKernel_pow_apply_finset_eq_iidPathEvent
    (interiorCount n : ℕ) (start : Fin interiorCount)
    (target : Finset (Fin interiorCount)) :
    (intervalRademacherKernel interiorCount ^ n) start (target : Set (Fin interiorCount)) =
      iidSequenceLaw rademacherMeasure
        {increment : ℕ → ℝ |
          InClosedInterval 1 interiorCount n (intervalSite start) increment ∧
            intervalSite start + AdditivePath.displacement n increment ∈
              intervalSite '' (target : Set (Fin interiorCount))} := by
  rw [intervalRademacherKernel_eq_ofPartialStep]
  rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw
    (ν := fairBoolMeasure) (step := intervalRademacherStep)
    (hstep := measurable_of_countable _)
    (target := (target : Set (Fin interiorCount)))
    (htarget := target.finite_toSet.measurableSet) n start]
  rw [← ProbabilityTheory.RandomWalk.map_iidSequenceLaw_rademacherIncrementPath]
  rw [Measure.map_apply measurable_rademacherIncrementPath
    (measurableSet_intervalRademacherPathTarget start target)]
  congr 1
  ext branch
  change Kernel.EndsInPrefix intervalRademacherStep
      (target : Set (Fin interiorCount)) n start branch ↔
    InClosedInterval 1 interiorCount n (intervalSite start)
        (rademacherIncrementPath branch) ∧
      intervalSite start +
          AdditivePath.displacement n (rademacherIncrementPath branch) ∈
        intervalSite '' (target : Set (Fin interiorCount))
  rw [intervalRademacher_endsInPrefix_iff_pathEvent]
  rw [rademacherStaysInInterval_iff_inClosedInterval n start branch]

/-- The matrix-power sum over a finite target set has the same path
interpretation as its measure-valued killed-kernel target mass. -/
theorem ofReal_intervalKernel_pow_apply_finset_eq_iidPathEvent
    (interiorCount n : ℕ) (start : Fin interiorCount)
    (target : Finset (Fin interiorCount)) :
    ENNReal.ofReal
        (∑ finish ∈ target, (intervalKernel interiorCount ^ n) start finish) =
      iidSequenceLaw rademacherMeasure
        {increment : ℕ → ℝ |
          InClosedInterval 1 interiorCount n (intervalSite start) increment ∧
            intervalSite start + AdditivePath.displacement n increment ∈
              intervalSite '' (target : Set (Fin interiorCount))} := by
  rw [← Kernel.ofRealMatrix_pow_apply_finset
      (intervalKernel_nonneg interiorCount) n start target]
  rw [← intervalRademacherKernel_eq_ofRealMatrix]
  exact intervalRademacherKernel_pow_apply_finset_eq_iidPathEvent
    interiorCount n start target

end ProbabilityTheory.RandomWalk.Rademacher.FiniteInterval
