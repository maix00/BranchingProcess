/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.Floor.Semifield

namespace BranchProc

/-!
# Complete block counts

## Public declarations

`blockCount blockLength n = n / blockLength n` is the number of complete
blocks of the given length that fit in a horizon of `n` steps. The module
records the quotient/remainder bounds and the resulting asymptotic fraction
of the horizon covered by complete blocks. In particular, if
`blockLength n / n → 0` and the block length is eventually positive, the
complete blocks occupy an asymptotic fraction one of the horizon.

Public declarations: `tendsto_floorBlockCount_mul_length_div_nat` (real-duration
blocks and horizons), `blockCount`, `blockCount_mul_blockLength_le`,
`blockCount_mul_blockLength_le_lt_succ`,
`sub_blockLength_lt_blockCount_mul_blockLength`,
`blockCount_mul_blockLength_div_sub_one_abs_le`,
`tendsto_blockCount_mul_blockLength_div_nat`,
`tendsto_quotientBlockCount_mul_blockLength_div_nat`, and
`tendsto_div_nat_mul_quotientBlockCount`, and
`tendsto_succ_quotientBlockCount_mul_scale_div`: if `bₙ/sₙ→T>0` and
`sₙ/Hₙ→0`, with nonnegative `sₙ` and positive `bₙ,Hₙ` eventually, then
`(⌊Hₙ/bₙ⌋+1)sₙ/Hₙ→1/T`.

For block length `\ell_n>0`, the count `c_n=\lfloor n/\ell_n\rfloor` obeys
\[
  c_n\ell_n\le n<(c_n+1)\ell_n.
\]
If `\ell_n/n → 0`, then `c_n\ell_n/n → 1`; more generally, for
`H_n/n → τ`, `\ell_n/n → 0`, and eventually positive `\ell_n`,
\[
  \frac{\lfloor H_n/\ell_n\rfloor\ell_n}{n}\longrightarrow\tau.
\]
-/

public section

open _root_.Filter _root_.Topology
open scoped _root_.NNReal

namespace Asymptotics

/-- The largest number of complete blocks of the given length that fit in a
horizon of `n` steps. -/
@[expose] noncomputable def blockCount (blockLength : ℕ → ℕ) (n : ℕ) : ℕ :=
  n / blockLength n

/-- Complete blocks fit in the available horizon. -/
theorem blockCount_mul_blockLength_le (blockLength : ℕ → ℕ) (n : ℕ) :
    blockCount blockLength n * blockLength n ≤ n :=
  Nat.div_mul_le_self n _

/-- When a block has positive length, the number of complete blocks brackets
the horizon: one more block would be too long. -/
theorem blockCount_mul_blockLength_le_lt_succ (blockLength : ℕ → ℕ) (n : ℕ)
    (hpos : 0 < blockLength n) :
    blockCount blockLength n * blockLength n ≤ n ∧
      n < (blockCount blockLength n + 1) * blockLength n := by
  refine ⟨blockCount_mul_blockLength_le blockLength n, ?_⟩
  have hdecomp : blockLength n * blockCount blockLength n +
      n % blockLength n = n := by
    rw [blockCount]
    exact Nat.div_add_mod n _
  have hr := Nat.mod_lt n hpos
  nlinarith [hdecomp, hr]

/-- The complete blocks cover all but less than one block length. -/
theorem sub_blockLength_lt_blockCount_mul_blockLength
    (blockLength : ℕ → ℕ) (n : ℕ) (hpos : 0 < blockLength n) :
    (n : ℝ) - blockLength n <
      (blockCount blockLength n : ℝ) * blockLength n := by
  have h := (blockCount_mul_blockLength_le_lt_succ blockLength n hpos).2
  have hcast : (n : ℝ) <
      ((blockCount blockLength n : ℝ) + 1) * blockLength n := by
    exact_mod_cast h
  nlinarith [hcast]

/-- The relative error in the number of covered steps is at most one block
length divided by the horizon. -/
theorem blockCount_mul_blockLength_div_sub_one_abs_le
    (blockLength : ℕ → ℕ) (n : ℕ)
    (hpos : 0 < blockLength n) (hn : 0 < n) :
    |((blockCount blockLength n * blockLength n : ℕ) : ℝ) / n - 1| ≤
      (blockLength n : ℝ) / n := by
  set c : ℕ := blockCount blockLength n with hc
  set l : ℕ := blockLength n with hl
  have hbr := blockCount_mul_blockLength_le_lt_succ blockLength n hpos
  have hle : ((c * l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbr.1
  have hlt : (n : ℝ) < (((c + 1) * l : ℕ) : ℝ) := by exact_mod_cast hbr.2
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlen : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hpos
  have hcast : (((c + 1) * l : ℕ) : ℝ) = ((c * l : ℕ) : ℝ) + (l : ℝ) := by
    have : (c + 1) * l = c * l + l := by ring
    rw [this]
    push_cast
    ring
  have hkey : (n : ℝ) - (l : ℝ) < ((c * l : ℕ) : ℝ) := by linarith [hlt, hcast]
  have h1 : ((c * l : ℕ) : ℝ) - (n : ℝ) ≤ 0 := by linarith
  have h2 : -(((c * l : ℕ) : ℝ) - (n : ℝ)) ≤ (l : ℝ) := by linarith
  have habs : |((c * l : ℕ) : ℝ) - (n : ℝ)| ≤ (l : ℝ) := by
    rw [abs_of_nonpos h1]
    exact h2
  rw [div_sub_one (ne_of_gt hnpos), abs_div, abs_of_pos hnpos]
  exact (div_le_div_iff_of_pos_right hnpos).mpr habs

/-- Complete real-duration blocks cover all but one block. Their covered
horizon has the same macroscopic limit, with no integrality restriction. -/
theorem tendsto_floorBlockCount_mul_length_div_nat
    {horizon length : ℕ → ℝ≥0} {τ : ℝ}
    (hhorizon : Tendsto (fun n => (horizon n : ℝ) / n) atTop (nhds τ))
    (hblock : Tendsto (fun n => (length n : ℝ) / n) atTop (nhds 0))
    (hpositive : ∀ᶠ n in atTop, 0 < length n) :
    Tendsto (fun n => ((⌊(horizon n : ℝ) / (length n : ℝ)⌋₊ : ℝ) * length n) / n)
      atTop (nhds τ) := by
  have hlower : Tendsto (fun n => (horizon n : ℝ) / n - (length n : ℝ) / n)
      atTop (nhds τ) := by simpa only [sub_zero] using hhorizon.sub hblock
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hhorizon
  all_goals
    filter_upwards [hpositive, eventually_gt_atTop (0 : ℕ)] with n hm hn
    have hmR : 0 < (length n : ℝ) := hm
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlo := (mul_lt_mul_iff_of_pos_right hmR).2
      (Nat.lt_floor_add_one ((horizon n : ℝ) / (length n : ℝ)))
    have hup := (mul_le_mul_iff_of_pos_right hmR).2
      (Nat.floor_le (div_nonneg (horizon n).property hmR.le))
    rw [div_mul_cancel₀ _ hmR.ne'] at hlo hup
    first
    | exact (div_le_div_iff_of_pos_right hnR).2 hup
    | rw [← sub_div]
      apply (div_le_div_iff_of_pos_right hnR).2
      linarith

/-- If the block length is `o(n)`, the number of covered steps is
asymptotic to the horizon. -/
theorem tendsto_blockCount_mul_blockLength_div_nat
    {blockLength : ℕ → ℕ}
    (hpos : ∀ᶠ n in atTop, 0 < blockLength n)
    (hscale : Tendsto (fun n => (blockLength n : ℝ) / n)
      atTop (nhds 0)) :
    Tendsto (fun n => ((blockCount blockLength n * blockLength n : ℕ) : ℝ) / n)
      atTop (nhds 1) := by
  have hhorizon : Tendsto (fun n : ℕ => ((n : ℝ≥0) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [NNReal.coe_natCast, div_self (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  have h := tendsto_floorBlockCount_mul_length_div_nat
    (horizon := fun n => (n : ℝ≥0)) (length := fun n => (blockLength n : ℝ≥0))
    hhorizon hscale (hpos.mono fun _ hn => by exact_mod_cast hn)
  simpa only [blockCount, NNReal.coe_natCast, Nat.floor_div_eq_div, Nat.cast_mul] using h

/-- Complete equal-length blocks occupy the same asymptotic fraction as an
arbitrary horizon sequence. This version is used for subintervals of a finite
partition, where the horizon is `⌊nt₁⌋ - ⌊nt₀⌋` rather than `n` itself. -/
theorem tendsto_quotientBlockCount_mul_blockLength_div_nat
    {horizon blockLength : ℕ → ℕ} {τ : ℝ}
    (hhorizon : Tendsto (fun n => (horizon n : ℝ) / n) atTop (nhds τ))
    (hblock : Tendsto (fun n => (blockLength n : ℝ) / n)
      atTop (nhds 0))
    (hpositive : ∀ᶠ n in atTop, 0 < blockLength n) :
    Tendsto (fun n =>
      ((horizon n / blockLength n * blockLength n : ℕ) : ℝ) / n)
      atTop (nhds τ) := by
  have h := tendsto_floorBlockCount_mul_length_div_nat
    (horizon := fun n => (horizon n : ℝ≥0))
    (length := fun n => (blockLength n : ℝ≥0)) hhorizon hblock
    (hpositive.mono fun _ hn => by exact_mod_cast hn)
  simpa only [NNReal.coe_natCast, Nat.floor_div_eq_div, Nat.cast_mul] using h

/-- A macroscopic horizon made of complete blocks has the expected scaled
count. If `horizon / n → τ`, `blockLength / n → 0`, and
`scale / blockLength → L`, then `scale / n * (horizon / blockLength) → L * τ`.
This combines the quotient estimate with ordinary multiplication of limits. -/
theorem tendsto_div_nat_mul_quotientBlockCount
    {horizon blockLength : ℕ → ℕ} {scale : ℕ → ℝ} {limit τ : ℝ}
    (hhorizon : Tendsto (fun n => (horizon n : ℝ) / n)
      atTop (nhds τ))
    (hpositive : ∀ᶠ n in atTop, 0 < blockLength n)
    (hblockLength : Tendsto (fun n => (blockLength n : ℝ) / n)
      atTop (nhds 0))
    (hscale : Tendsto (fun n => scale n / (blockLength n : ℝ))
      atTop (nhds limit)) :
    Tendsto (fun n => scale n / (n : ℝ) *
      ((horizon n / blockLength n : ℕ) : ℝ)) atTop (nhds (limit * τ)) := by
  have hcovered := tendsto_quotientBlockCount_mul_blockLength_div_nat
    hhorizon hblockLength hpositive
  have hproduct := hscale.mul hcovered
  have heq : (fun n => scale n / (n : ℝ) *
      ((horizon n / blockLength n : ℕ) : ℝ)) =ᶠ[atTop]
      fun n => scale n / (blockLength n : ℝ) *
        (((horizon n / blockLength n * blockLength n : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpositive] with n hn hlen
    have hnNe : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hlenNe : (blockLength n : ℝ) ≠ 0 := by
      exact_mod_cast hlen.ne'
    change scale n / (n : ℝ) *
        ((horizon n / blockLength n : ℕ) : ℝ) =
      scale n / (blockLength n : ℝ) *
        (((horizon n / blockLength n * blockLength n : ℕ) : ℝ) / (n : ℝ))
    push_cast
    field_simp [hnNe, hlenNe]
  simpa using hproduct.congr' heq.symm
/-- Rounding a covering block count costs at most one additional block.
The horizon need not equal the sequence index or be monotone. -/
theorem tendsto_succ_quotientBlockCount_mul_scale_div
    {horizon blockLength : ℕ → ℕ} {scale : ℕ → ℝ} {limit : ℝ}
    (hscale : ∀ᶠ n in atTop, 0 ≤ scale n)
    (hblock : ∀ᶠ n in atTop, 0 < blockLength n)
    (horizonPos : ∀ᶠ n in atTop, 0 < horizon n)
    (hratio : Tendsto (fun n => (blockLength n : ℝ) / scale n)
      atTop (nhds limit)) (hlimit : 0 < limit)
    (hsmall : Tendsto (fun n => scale n / (horizon n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => ((horizon n / blockLength n + 1 : ℕ) : ℝ) *
      scale n / (horizon n : ℝ)) atTop (nhds (1 / limit)) := by
  have hinv : Tendsto (fun n => scale n / (blockLength n : ℝ))
      atTop (nhds (1 / limit)) := by
    simpa only [inv_div, one_div] using hratio.inv₀ hlimit.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv
    (by simpa only [add_zero] using hinv.add hsmall)
  · filter_upwards [hscale, hblock, horizonPos] with n hs hb hh
    have hbR : (0 : ℝ) < blockLength n := by exact_mod_cast hb
    have hhR : (0 : ℝ) < horizon n := by exact_mod_cast hh
    have hnat := (Nat.lt_mul_div_succ (horizon n) hb).le
    have hcast : (horizon n : ℝ) ≤ (blockLength n : ℝ) *
        ((horizon n / blockLength n + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hq : (horizon n : ℝ) / (blockLength n : ℝ) ≤
        ((horizon n / blockLength n + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hbR).2 (by simpa only [mul_comm] using hcast)
    have h := mul_le_mul_of_nonneg_right hq (div_nonneg hs hhR.le)
    convert h using 1 <;> field_simp [hbR.ne', hhR.ne']
  · filter_upwards [hscale, hblock, horizonPos] with n hs hb hh
    have hbR : (0 : ℝ) < blockLength n := by exact_mod_cast hb
    have hhR : (0 : ℝ) < horizon n := by exact_mod_cast hh
    have hq : ((horizon n / blockLength n + 1 : ℕ) : ℝ) ≤
        (horizon n : ℝ) / (blockLength n : ℝ) + 1 := by
      push_cast
      exact add_le_add Nat.cast_div_le le_rfl
    have h := mul_le_mul_of_nonneg_right hq (div_nonneg hs hhR.le)
    convert h using 1 <;> field_simp [hbR.ne', hhR.ne']

end Asymptotics
