/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Kernel.SubMarkov
public import Mathlib.Probability.Kernel.Composition.Comp

namespace BranchProc

/-!
# Remaining mass of iterated kernels

For a kernel $K$, write $M_n(x)=(K^n)(x,S)$.

## Public declarations

- `remainingMass` defines $M_n(x)=(K^n)(x,S)$; `remainingMass_zero` and
  `remainingMass_add` give $M_0(x)=1$ and
  $M_{m+n}(x)=\int M_n(y)\,(K^m)(x,dy)$.
- `mul_mul_le_pow_add_add_apply_of_mem` combines three block masses, without a
  normalization hypothesis on the kernel.
- `mul_pow_apply_le_pow_add_apply_of_mem` and
  `mul_pow_apply_le_remainingMass_add_of_mem` give the two-block lower bound
  $c(K^m)(x,E)\le(K^{m+n})(x,B)$ when the second-block mass is at least $c$
  on the measurable entrance set $E$; the latter takes $B=S$.
  `mul_remainingMass_le_remainingMass_add` is the uniform-survival case.
- `remainingMass_add_le_mul_remainingMass` gives the corresponding upper
  bound $M_{m+n}(x)\le uM_m(x)$ from a uniform second-block upper bound $u$.
- For a sub-Markov kernel, `remainingMass_le_one`,
  `remainingMass_add_le_left`, and `antitone_remainingMass` show
  $M_n(x)\le1$ and that $M_n(x)$ decreases with $n$.
- `pow_le_remainingMass_mul` and `remainingMass_mul_le_pow` iterate a uniform
  one-block lower or upper bound to the exact horizon $rb$.

The identities and block inequalities apply to arbitrary kernels; the
sub-Markov assumption is used only for bounds that interpret total mass as
survival probability.
-/

@[expose] public section

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- Total mass remaining after `n` iterations of a kernel. -/
noncomputable def remainingMass (K : Kernel S S) (n : ℕ) (start : S) : ENNReal :=
  (K ^ n) start univ

@[simp]
theorem remainingMass_zero (K : Kernel S S) (start : S) :
    remainingMass K 0 start = 1 := by
  change Kernel.id start univ = 1
  rw [Kernel.id_apply]
  simp

/-- Chapman--Kolmogorov decomposition of remaining mass into two time
blocks. -/
theorem remainingMass_add (K : Kernel S S) (m n : ℕ) (start : S) :
    remainingMass K (m + n) start =
      ∫⁻ state, remainingMass K n state ∂(K ^ m) start := by
  exact Kernel.pow_add_apply_eq_lintegral K m n start MeasurableSet.univ

/-- If the first block reaches a measurable entrance set with some mass and
the second block reaches a measurable target with a uniform lower bound on
that entrance set, their product bounds the mass reaching the target after
the concatenated blocks.  This is the lower-bound form of the
Chapman--Kolmogorov equation. -/
theorem mul_pow_apply_le_pow_add_apply_of_mem
    (K : Kernel S S) (m n : ℕ) (start : S)
    (entrance target : Set S)
    (hentrance : MeasurableSet entrance) (htarget : MeasurableSet target)
    (lower : ENNReal)
    (hlower : ∀ state ∈ entrance, lower ≤ (K ^ n) state target) :
    lower * (K ^ m) start entrance ≤ (K ^ (m + n)) start target := by
  rw [Kernel.pow_add_apply_eq_lintegral K m n start htarget,
    ← MeasureTheory.setLIntegral_const,
    ← MeasureTheory.lintegral_indicator hentrance]
  apply MeasureTheory.lintegral_mono
  intro state
  by_cases hstate : state ∈ entrance
  · simpa [hstate] using hlower state hstate
  · simp [hstate]

/-- Entrance, a uniform middle transition within a measurable set, and a
uniform final transition multiply to a three-block lower bound. No Markov
normalization is needed for this kernel inequality. -/
theorem mul_mul_le_pow_add_add_apply_of_mem
    (K : Kernel S S) (first middle last : ℕ) (start : S)
    (core target : Set S) (hcore : MeasurableSet core) (htarget : MeasurableSet target)
    (entrance middleMass terminalMass : ENNReal)
    (henter : entrance ≤ (K ^ first) start core)
    (hmid : ∀ x ∈ core, middleMass ≤ (K ^ middle) x core)
    (hend : ∀ x ∈ core, terminalMass ≤ (K ^ last) x target) :
    entrance * middleMass * terminalMass ≤
      (K ^ (first + middle + last)) start target := by
  have htail (x : S) (hx : x ∈ core) :
      terminalMass * middleMass ≤ (K ^ (middle + last)) x target :=
    (mul_le_mul' le_rfl (hmid x hx)).trans
      (mul_pow_apply_le_pow_add_apply_of_mem K middle last x
        core target hcore htarget terminalMass hend)
  have h := (mul_le_mul' (le_refl (terminalMass * middleMass)) henter).trans
    (mul_pow_apply_le_pow_add_apply_of_mem K first (middle + last)
      start core target hcore htarget _ htail)
  simpa only [Nat.add_assoc, mul_comm, mul_left_comm, mul_assoc] using h

/-- A uniform lower bound for the second block multiplies the mass surviving
the first block. -/
theorem mul_remainingMass_le_remainingMass_add
    (K : Kernel S S) (m n : ℕ) (start : S) (lower : ENNReal)
    (hlower : ∀ state, lower ≤ remainingMass K n state) :
    lower * remainingMass K m start ≤ remainingMass K (m + n) start := by
  rw [remainingMass_add]
  change lower * (K ^ m) start univ ≤ _
  rw [← MeasureTheory.lintegral_const]
  exact MeasureTheory.lintegral_mono hlower

/-- If the first block reaches a measurable entrance set with some mass and
the second block has a uniform survival lower bound on that set, their
product bounds the survival mass of the concatenated blocks. -/
theorem mul_pow_apply_le_remainingMass_add_of_mem
    (K : Kernel S S) (m n : ℕ) (start : S) (entrance : Set S)
    (hentrance : MeasurableSet entrance) (lower : ENNReal)
    (hlower : ∀ state ∈ entrance, lower ≤ remainingMass K n state) :
    lower * (K ^ m) start entrance ≤ remainingMass K (m + n) start := by
  exact mul_pow_apply_le_pow_add_apply_of_mem K m n start entrance univ
    hentrance MeasurableSet.univ lower hlower

/-- A uniform upper bound for the second block multiplies the mass surviving
the first block. -/
theorem remainingMass_add_le_mul_remainingMass
    (K : Kernel S S) (m n : ℕ) (start : S) (upper : ENNReal)
    (hupper : ∀ state, remainingMass K n state ≤ upper) :
    remainingMass K (m + n) start ≤
      upper * remainingMass K m start := by
  rw [remainingMass_add]
  change _ ≤ upper * (K ^ m) start univ
  rw [← MeasureTheory.lintegral_const]
  exact MeasureTheory.lintegral_mono hupper

/-- A sub-Markov kernel has at most unit mass after every number of steps. -/
theorem remainingMass_le_one (K : Kernel S S) [IsSubMarkovKernel K]
    (n : ℕ) (start : S) :
    remainingMass K n start ≤ 1 := by
  unfold remainingMass
  exact IsSubMarkovKernel.measure_univ_le_one start

/-- Killing can only decrease total mass as more time blocks are appended. -/
theorem remainingMass_add_le_left (K : Kernel S S) [IsSubMarkovKernel K]
    (m n : ℕ) (start : S) :
    remainingMass K (m + n) start ≤ remainingMass K m start := by
  have h := remainingMass_add_le_mul_remainingMass
    K m n start 1 (remainingMass_le_one K n)
  simpa using h

/-- Remaining mass of a sub-Markov kernel is antitone in elapsed time. -/
theorem antitone_remainingMass (K : Kernel S S) [IsSubMarkovKernel K]
    (start : S) :
    Antitone (fun n => remainingMass K n start) := by
  intro m n hmn
  rw [show n = m + (n - m) by omega]
  exact remainingMass_add_le_left K m (n - m) start

/-- Repeating a block with a uniform lower survival bound gives the
corresponding power lower bound. -/
theorem pow_le_remainingMass_mul
    (K : Kernel S S) (block repetitions : ℕ) (start : S) (lower : ENNReal)
    (hlower : ∀ state, lower ≤ remainingMass K block state) :
    lower ^ repetitions ≤ remainingMass K (repetitions * block) start := by
  induction repetitions with
  | zero => simp
  | succ repetitions ih =>
      rw [Nat.succ_mul]
      calc
        lower ^ (repetitions + 1) =
            lower * lower ^ repetitions := by rw [pow_succ']
        _ ≤ lower * remainingMass K (repetitions * block) start :=
          by simpa [mul_comm] using mul_le_mul_left ih lower
        _ ≤ remainingMass K (repetitions * block + block) start :=
          mul_remainingMass_le_remainingMass_add
            K (repetitions * block) block start lower hlower

/-- Repeating a block with a uniform upper survival bound gives the
corresponding power upper bound. -/
theorem remainingMass_mul_le_pow
    (K : Kernel S S) (block repetitions : ℕ) (start : S) (upper : ENNReal)
    (hupper : ∀ state, remainingMass K block state ≤ upper) :
    remainingMass K (repetitions * block) start ≤ upper ^ repetitions := by
  induction repetitions with
  | zero => simp
  | succ repetitions ih =>
      rw [Nat.succ_mul]
      calc
        remainingMass K (repetitions * block + block) start ≤
            upper * remainingMass K (repetitions * block) start :=
          remainingMass_add_le_mul_remainingMass
            K (repetitions * block) block start upper hupper
        _ ≤ upper * upper ^ repetitions := by
          simpa [mul_comm] using mul_le_mul_left ih upper
        _ = upper ^ (repetitions + 1) := by rw [pow_succ']

end ProbabilityTheory.Kernel

end
