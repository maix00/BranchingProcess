/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Rademacher.FiniteInterval.Path
public import BranchProc.Probability.Process.RandomWalk.Rademacher.FiniteInterval.Spectral.Modes
public import BranchProc.Probability.Kernel.Survival.Basic
import BranchProc.LinearAlgebra.Matrix.FiniteKernel.Eigenfunction
import BranchProc.Algebra.Order.BigOperators.WeightedSum

namespace BranchProc

/-!
# Uniform survival bounds for the killed symmetric walk

## Public declarations

The positive ground state gives bounds uniform in both the starting state and
the elapsed time.  This is the finite-interval input required by the abstract
kernel blocking lemmas.  For $N>1$, write $K_N$ for the simple symmetric
walk transition matrix killed outside $\{0,\ldots,N-1\}$, and put
$\lambda_N=\cos(\pi/(N+1))$ and $s_N=\sin(\pi/(N+1))$.  The public
declarations are:

* `intervalSineWeight_endpoint_le` proves
  $s_N\le\sin(\pi(i+1)/(N+1))$ for every $N>0$ and interior site $i$.
* `intervalKernel_pow_rowSum_uniform_bounds` proves, for every time $t$ and
  interior site $i$,
  $s_N\lambda_N^t\le\sum_j K_N^t(i,j)\le\lambda_N^t/s_N$.
* `intervalRademacherKernel_remainingMass_uniform_bounds` gives the same
  bounds for the killed kernel's remaining mass, with both endpoints mapped
  through `ENNReal.ofReal`.
* `rademacherIncrement_intervalProbability_uniform_bounds` gives these
  bounds for the probability that the Rademacher walk started at $i$ stays
  in the interval through time $t$.
-/

open _root_.MeasureTheory _root_.Set
open scoped _root_.BigOperators _root_.ENNReal _root_.Matrix

@[expose] public section

namespace ProbabilityTheory.RandomWalk.Rademacher.FiniteInterval
open _root_.ProbabilityTheory

/-- The endpoint value of the sine ground state is its minimum over all
interior lattice sites. -/
theorem intervalSineWeight_endpoint_le {interiorCount : ℕ}
    (hcount : 0 < interiorCount) (i : Fin interiorCount) :
    Real.sin (Real.pi / (interiorCount + 1 : ℕ)) ≤
      intervalSineWeight interiorCount i := by
  let length : ℝ := (interiorCount + 1 : ℕ)
  let coordinate : ℝ := (i.val + 1 : ℕ)
  let base := Real.pi / length
  let x := base * coordinate
  have hlength : 0 < length := by positivity
  have hlengthTwo : (2 : ℝ) ≤ length := by
    dsimp [length]
    exact_mod_cast Nat.add_le_add_right hcount 1
  have hcoordinateOne : 1 ≤ coordinate := by
    dsimp [coordinate]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)
  have hcoordinateLt : coordinate < length := by
    dsimp [coordinate, length]
    exact_mod_cast Nat.add_lt_add_right i.isLt 1
  have hbasePos : 0 < base := div_pos Real.pi_pos hlength
  have hbaseLeX : base ≤ x := by
    dsimp [x]
    nlinarith
  have hxLtPi : x < Real.pi := by
    dsimp [x, base]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlength]
    nlinarith [Real.pi_pos]
  have hxNonneg : 0 ≤ x := le_of_lt (hbasePos.trans_le hbaseLeX)
  have hbaseHalf : base ≤ Real.pi / 2 := by
    dsimp [base]
    rw [div_le_iff₀ hlength]
    nlinarith [Real.pi_pos]
  change Real.sin base ≤ Real.sin x
  by_cases hxHalf : x ≤ Real.pi / 2
  · apply Real.monotoneOn_sin
    · exact ⟨by nlinarith [Real.pi_pos, hbasePos], hbaseHalf⟩
    · exact ⟨by nlinarith [Real.pi_pos], hxHalf⟩
    · exact hbaseLeX
  · rw [← Real.sin_pi_sub x]
    apply Real.monotoneOn_sin
    · exact ⟨by nlinarith [Real.pi_pos, hbasePos], hbaseHalf⟩
    · constructor
      · nlinarith [hxLtPi]
      · nlinarith [Real.pi_pos]
    · have hxUpper : x ≤ Real.pi - base := by
        have hcoordinateLe : coordinate ≤ length - 1 := by
          have hnat : i.val + 1 ≤ interiorCount := by omega
          have hlengthSub : length - 1 = (interiorCount : ℝ) := by
            simp [length]
          rw [hlengthSub]
          dsimp [coordinate]
          exact_mod_cast hnat
        calc
          x = base * coordinate := rfl
          _ ≤ base * (length - 1) :=
            mul_le_mul_of_nonneg_left hcoordinateLe hbasePos.le
          _ = Real.pi - base := by
            dsimp [base]
            field_simp
      linarith

/-- The explicit endpoint sine weight controls every row sum and every power
of the killed interval matrix. -/
theorem intervalKernel_pow_rowSum_uniform_bounds
    {interiorCount : ℕ} (hcount : 1 < interiorCount) :
    ∀ (n : ℕ) (start : Fin interiorCount),
        Real.sin (Real.pi / (interiorCount + 1 : ℕ)) *
          Real.cos (Real.pi / (interiorCount + 1 : ℕ)) ^ n ≤
            ∑ finish, (intervalKernel interiorCount ^ n) start finish ∧
        (∑ finish, (intervalKernel interiorCount ^ n) start finish) ≤
          Real.cos (Real.pi / (interiorCount + 1 : ℕ)) ^ n /
            Real.sin (Real.pi / (interiorCount + 1 : ℕ)) := by
  intro n start
  let lower := Real.sin (Real.pi / (interiorCount + 1 : ℕ))
  let eigenvalue := Real.cos (Real.pi / (interiorCount + 1 : ℕ))
  have hlowerPos : 0 < lower := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hden : (1 : ℝ) < (interiorCount + 1 : ℕ) := by
        exact_mod_cast Nat.succ_lt_succ (Nat.zero_lt_of_lt hcount)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (interiorCount + 1 : ℕ))]
      nlinarith [Real.pi_pos]
  have hlower : ∀ i, lower ≤ intervalSineWeight interiorCount i :=
    intervalSineWeight_endpoint_le (Nat.zero_lt_of_lt hcount)
  have heigenNonneg : 0 ≤ eigenvalue := (intervalEigenvalue_pos hcount).le
  have heigenPowNonneg : 0 ≤ eigenvalue ^ n := pow_nonneg heigenNonneg n
  have hweighted := Matrix.sum_pow_apply_mul_weight
    (intervalKernel interiorCount) (intervalSineWeight interiorCount)
    eigenvalue (intervalKernel_mulVec_sine interiorCount) n start
  constructor
  · calc
      lower * eigenvalue ^ n ≤
          eigenvalue ^ n * intervalSineWeight interiorCount start := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left
          (hlower start) heigenPowNonneg
      _ ≤ ∑ finish, (intervalKernel interiorCount ^ n) start finish := by
        have hbounds := Matrix.pow_rowSum_bounds_of_bounded_eigenfunction
          (intervalKernel interiorCount) (intervalSineWeight interiorCount)
          eigenvalue lower 1 (intervalKernel_nonneg interiorCount)
          (intervalKernel_mulVec_sine interiorCount) hlower
          (intervalSineWeight_le_one interiorCount) n start
        simpa using hbounds.2
  · calc
      (∑ finish, (intervalKernel interiorCount ^ n) start finish) ≤
          (eigenvalue ^ n * intervalSineWeight interiorCount start) /
            lower := by
        apply Finset.sum_le_div_of_weightedSum_eq Finset.univ
          (fun finish => (intervalKernel interiorCount ^ n) start finish)
          (intervalSineWeight interiorCount) lower
          (eigenvalue ^ n * intervalSineWeight interiorCount start)
          hlowerPos
        · intro finish _
          exact Matrix.pow_apply_nonneg (intervalKernel_nonneg interiorCount)
            n start finish
        · exact fun finish _ => hlower finish
        · exact hweighted
      _ ≤ eigenvalue ^ n / lower := by
        apply (div_le_div_iff_of_pos_right hlowerPos).2
        simpa using mul_le_mul_of_nonneg_left
          (intervalSineWeight_le_one interiorCount start) heigenPowNonneg

/-- The same explicit uniform bounds stated directly for the sub-Markov
kernel's remaining mass. -/
theorem intervalRademacherKernel_remainingMass_uniform_bounds
    {interiorCount : ℕ} (hcount : 1 < interiorCount) :
    ∀ (n : ℕ) (start : Fin interiorCount),
        ENNReal.ofReal
            (Real.sin (Real.pi / (interiorCount + 1 : ℕ)) * Real.cos
              (Real.pi / (interiorCount + 1 : ℕ)) ^ n) ≤
          Kernel.remainingMass (intervalRademacherKernel interiorCount)
            n start ∧
        Kernel.remainingMass (intervalRademacherKernel interiorCount)
            n start ≤
          ENNReal.ofReal
            (Real.cos (Real.pi / (interiorCount + 1 : ℕ)) ^ n /
              Real.sin (Real.pi / (interiorCount + 1 : ℕ))) := by
  intro n start
  have hbounds := intervalKernel_pow_rowSum_uniform_bounds hcount n start
  have hmass : Kernel.remainingMass
      (intervalRademacherKernel interiorCount) n start =
      ENNReal.ofReal
        (∑ finish, (intervalKernel interiorCount ^ n) start finish) := by
    unfold Kernel.remainingMass
    rw [intervalRademacherKernel_eq_ofRealMatrix,
      intervalKernel_pow_apply_univ]
  rw [hmass]
  exact ⟨ENNReal.ofReal_le_ofReal hbounds.1,
    ENNReal.ofReal_le_ofReal hbounds.2⟩

/-- The spectral bounds as bounds for the interval event under the
Rademacher random-walk process.  The starting point is an interior lattice
site; no assertion is made here for a nonintegral starting point. -/
theorem rademacherIncrement_intervalProbability_uniform_bounds
    {interiorCount : ℕ} (hcount : 1 < interiorCount) (n : ℕ)
    (start : Fin interiorCount) :
    ENNReal.ofReal
        (Real.sin (Real.pi / (interiorCount + 1 : ℕ)) * Real.cos
          (Real.pi / (interiorCount + 1 : ℕ)) ^ n) ≤
      iidSequenceLaw rademacherMeasure
        {increment | InClosedInterval 1 interiorCount n (intervalSite start) increment} ∧
    iidSequenceLaw rademacherMeasure
        {increment | InClosedInterval 1 interiorCount n (intervalSite start) increment} ≤
      ENNReal.ofReal
        (Real.cos (Real.pi / (interiorCount + 1 : ℕ)) ^ n /
          Real.sin (Real.pi / (interiorCount + 1 : ℕ))) := by
  have hbounds :=
    intervalRademacherKernel_remainingMass_uniform_bounds hcount n start
  constructor
  · rw [← intervalRademacherKernel_pow_apply_univ_eq_randomWalkInterval]
    exact hbounds.1
  · rw [← intervalRademacherKernel_pow_apply_univ_eq_randomWalkInterval]
    exact hbounds.2

end ProbabilityTheory.RandomWalk.Rademacher.FiniteInterval
