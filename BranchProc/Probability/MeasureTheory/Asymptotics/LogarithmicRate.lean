/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Monoid

namespace BranchProc

/-!
# Asymptotic logarithmic rates for probability sequences

## Public declarations

* `BranchProc.ProbabilityTheory.eventually_log_bounds_of_liminf_limsup`: positive finite
  lower/upper bounds on liminf/limsup yield eventual log bounds with any
  fixed multiplicative slack greater than one.
* `BranchProc.ProbabilityTheory.eventually_probabilityRate_ge_finiteProductRate`:
  for an ENNReal-valued probability sequence $p_n\le1$, if
  $r_nm_i(n)\to c_i$ and $\prod_i \exp(a_i m_i(n))\le p_n$ eventually,
  then for every $\varepsilon>0$ eventually $p_n>0$ and
  $\sum_i c_i a_i-\varepsilon\le r_n\log p_n$.
* `BranchProc.ProbabilityTheory.limsup_probabilityRate_le_of_eventually_le_pow`:
  if $p_n\le q^{m_n}$ eventually, $r_n\ge0$ eventually, $r_nm_n\to c$,
  $p_n>0$ eventually, and $r_n\log p_n$ is lower-cobounded, then
  \[
    \limsup_{n\to\infty} r_n\log p_n\le c\log q.
  \]

These rate transfers apply to arbitrary probability sequences and natural
block counts, without random-walk hypotheses.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- Finite positive liminf/limsup bounds give eventual
logarithmic comparisons with any fixed multiplicative slack `c>1`.
The values need not be at most one; eventual finiteness suffices. -/
theorem eventually_log_bounds_of_liminf_limsup
    {ι : Type*} {l : Filter ι} {p : ι → ℝ≥0∞} {lower upper : ℝ≥0∞}
    (hlower : 0 < lower) (hlowerTop : lower ≠ ⊤)
    (hupper : 0 < upper) (hupperTop : upper ≠ ⊤)
    (hfinite : ∀ᶠ i in l, p i ≠ ⊤)
    (hlo : lower ≤ l.liminf p) (hup : l.limsup p ≤ upper)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ i in l, 0 < p i ∧
      Real.log lower.toReal - Real.log c ≤ Real.log (p i).toReal ∧
      Real.log (p i).toReal ≤ Real.log upper.toReal + Real.log c := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hl : 0 < lower.toReal := ENNReal.toReal_pos hlower.ne' hlowerTop
  have hu : 0 < upper.toReal := ENNReal.toReal_pos hupper.ne' hupperTop
  have hsmall : ENNReal.ofReal (lower.toReal / c) < lower := by
    calc
      ENNReal.ofReal (lower.toReal / c) < ENNReal.ofReal lower.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hl).2 ((div_lt_iff₀ hc0).2 (by nlinarith))
      _ = lower := ENNReal.ofReal_toReal hlowerTop
  have hlarge : upper < ENNReal.ofReal (upper.toReal * c) := by
    calc
      upper = ENNReal.ofReal upper.toReal := (ENNReal.ofReal_toReal hupperTop).symm
      _ < ENNReal.ofReal (upper.toReal * c) :=
        (ENNReal.ofReal_lt_ofReal_iff (mul_pos hu hc0)).2 (by nlinarith)
  have hlo' := eventually_lt_of_lt_liminf (hsmall.trans_le hlo)
  have hup' := eventually_lt_of_limsup_lt (hup.trans_lt hlarge)
  filter_upwards [hlo', hup', hfinite] with i hiLo hiUp hiFinite
  have hrealLo : lower.toReal / c < (p i).toReal := by
    have ht := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hiFinite).2 hiLo
    simpa only [ENNReal.toReal_ofReal (div_pos hl hc0).le] using ht
  have hrealUp : (p i).toReal ≤ upper.toReal * c := by
    have ht := (ENNReal.toReal_lt_toReal hiFinite ENNReal.ofReal_ne_top).2 hiUp
    have ht' : (p i).toReal < upper.toReal * c := by
      simpa only [ENNReal.toReal_ofReal (mul_pos hu hc0).le] using ht
    exact ht'.le
  have hpi : 0 < (p i).toReal := lt_trans (div_pos hl hc0) hrealLo
  refine ⟨(ENNReal.toReal_pos_iff.1 hpi).1, ?_, ?_⟩
  · simpa only [Real.log_div hl.ne' hc0.ne'] using
      Real.log_le_log (div_pos hl hc0) hrealLo.le
  · simpa only [Real.log_mul hu.ne' hc0.ne'] using Real.log_le_log hpi hrealUp

/-- An eventual power bound on probabilities gives the corresponding upper
bound on any normalized logarithmic limsup when the normalization times the
power exponent converges. -/
theorem limsup_probabilityRate_le_of_eventually_le_pow
    {probability : ℕ → ENNReal} {rate : ℕ → ℝ} {blockCount : ℕ → ℕ}
    {q limit : ℝ} (hq : 0 < q)
    (hprobabilityOne : ∀ n, probability n ≤ 1)
    (hblockBound : ∀ᶠ n : ℕ in atTop,
      probability n ≤ ENNReal.ofReal q ^ blockCount n)
    (hpositive : ∀ᶠ n : ℕ in atTop, 0 < probability n)
    (hrateNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ rate n)
    (hcoefficient : Tendsto (fun n => rate n * (blockCount n : ℝ))
      atTop (nhds limit))
    (hlowerCobounded : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n => rate n * Real.log (probability n).toReal)) :
    atTop.limsup (fun n => rate n * Real.log (probability n).toReal) ≤
      limit * Real.log q := by
  let coefficient : ℕ → ℝ := fun n => rate n * (blockCount n : ℝ)
  have hlogBound : ∀ᶠ n : ℕ in atTop,
      rate n * Real.log (probability n).toReal ≤ coefficient n * Real.log q := by
    filter_upwards [hblockBound, hpositive, hrateNonneg] with n hprob hpos hrate
    have hprobTop : probability n ≠ ⊤ := ne_of_lt ((hprobabilityOne n).trans_lt
      ENNReal.one_lt_top)
    have hpowTop : (ENNReal.ofReal q) ^ blockCount n ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hrealBound : (probability n).toReal ≤ q ^ blockCount n := by
      have hrealENN : (probability n).toReal ≤
          ((ENNReal.ofReal q) ^ blockCount n).toReal :=
        (ENNReal.toReal_le_toReal hprobTop hpowTop).2 hprob
      simpa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le] using hrealENN
    have hrealPos : 0 < (probability n).toReal :=
      ENNReal.toReal_pos hpos.ne' hprobTop
    have hlog := Real.log_le_log hrealPos hrealBound
    rw [Real.log_pow] at hlog
    exact calc
      rate n * Real.log (probability n).toReal ≤
          rate n * ((blockCount n : ℝ) * Real.log q) :=
            mul_le_mul_of_nonneg_left hlog hrate
      _ = coefficient n * Real.log q := by
        dsimp [coefficient]
        ring
  have hright : Tendsto (fun n => coefficient n * Real.log q) atTop
      (nhds (limit * Real.log q)) := hcoefficient.mul_const _
  calc
    atTop.limsup (fun n => rate n * Real.log (probability n).toReal) ≤
      atTop.limsup (fun n => coefficient n * Real.log q) :=
        Filter.limsup_le_limsup hlogBound hlowerCobounded hright.isBoundedUnder_le
    _ = limit * Real.log q := hright.limsup_eq

/-- A finite product of exponential lower bounds gives a lower bound on the
limiting logarithmic rate of any probability-valued sequence. -/
theorem eventually_probabilityRate_ge_finiteProductRate
    {ι : Type*} [Fintype ι] {rate : ℕ → ℝ}
    {probability : ℕ → ENNReal}
    (exponent : ι → ℝ) (count : ι → ℕ → ℕ)
    (countRate : ι → ℝ)
    (hcount : ∀ i, Tendsto (fun n => rate n * (count i n : ℝ))
      atTop (nhds (countRate i)))
    (hproduct : ∀ᶠ n : ℕ in atTop,
      (∏ i : ι, ENNReal.ofReal (Real.exp (exponent i)) ^ count i n) ≤
        probability n)
    (hrateNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ rate n)
    (hprobabilityLeOne : ∀ n, probability n ≤ 1)
    {error : ℝ} (herror : 0 < error) :
    ∀ᶠ n : ℕ in atTop,
      0 < probability n ∧
        (∑ i : ι, countRate i * exponent i) - error ≤
          rate n * Real.log (probability n).toReal := by
  classical
  let factor (i : ι) (n : ℕ) : ENNReal :=
    ENNReal.ofReal (Real.exp (exponent i)) ^ count i n
  let logarithmicLower (n : ℕ) : ℝ :=
    ∑ i : ι, rate n * (count i n : ℝ) * exponent i
  let limitingLower : ℝ := ∑ i : ι, countRate i * exponent i
  have hterm (i : ι) : Tendsto
      (fun n => rate n * (count i n : ℝ) * exponent i)
      atTop (nhds (countRate i * exponent i)) := by
    exact (hcount i).mul_const (exponent i)
  have hlogarithmicLower : Tendsto logarithmicLower atTop (nhds limitingLower) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => hterm i)
    simpa [logarithmicLower, limitingLower] using hsum
  have hlogProductLe : ∀ᶠ n : ℕ in atTop,
      Real.log (∏ i : ι, factor i n).toReal ≤
        Real.log (probability n).toReal := by
    filter_upwards [hproduct] with n hproductN
    have hfactorPos (i : ι) : 0 < factor i n := by
      dsimp [factor]
      exact (ENNReal.pow_pos
        (ENNReal.ofReal_pos.mpr (Real.exp_pos (exponent i))) _)
    have hproductPos : 0 < ∏ i : ι, factor i n := by
      apply pos_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact (hfactorPos i).ne'
    have hprobabilityPos : 0 < probability n :=
      lt_of_lt_of_le hproductPos hproductN
    have hproductTop : (∏ i : ι, factor i n) ≠ ⊤ := by
      have hbound : (∏ i : ι, factor i n) ≤ 1 :=
        hproductN.trans (hprobabilityLeOne n)
      exact ne_of_lt (hbound.trans_lt ENNReal.one_lt_top)
    have hprobabilityTop : probability n ≠ ⊤ :=
      ne_of_lt ((hprobabilityLeOne n).trans_lt ENNReal.one_lt_top)
    have hrealLe : (∏ i : ι, factor i n).toReal ≤ (probability n).toReal :=
      (ENNReal.toReal_le_toReal hproductTop hprobabilityTop).2 hproductN
    have hrealPos : 0 < (∏ i : ι, factor i n).toReal :=
      ENNReal.toReal_pos hproductPos.ne' hproductTop
    exact Real.log_le_log hrealPos hrealLe
  have hfactorPos (i : ι) (n : ℕ) : 0 < (factor i n).toReal := by
    dsimp [factor]
    have hbase : 0 < ENNReal.ofReal (Real.exp (exponent i)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hbaseTop : ENNReal.ofReal (Real.exp (exponent i)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    exact ENNReal.toReal_pos (ENNReal.pow_pos hbase _).ne'
      (ENNReal.pow_ne_top hbaseTop)
  have hlogProduct (n : ℕ) :
      Real.log (∏ i : ι, factor i n).toReal =
        ∑ i : ι, (count i n : ℝ) * exponent i := by
    rw [ENNReal.toReal_prod]
    rw [Real.log_prod (fun i _ => (hfactorPos i n).ne')]
    apply Finset.sum_congr rfl
    intro i hi
    have hfactor : (factor i n).toReal =
        Real.exp (exponent i) ^ count i n := by
      dsimp [factor]
      simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal, Real.exp_nonneg]
    rw [hfactor, Real.log_pow, Real.log_exp]
  have hlogarithmicIdentity (n : ℕ) :
      logarithmicLower n =
        rate n * Real.log (∏ i : ι, factor i n).toReal := by
    rw [hlogProduct]
    dsimp [logarithmicLower]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hrateLogLower : ∀ᶠ n : ℕ in atTop,
      logarithmicLower n ≤ rate n * Real.log (probability n).toReal := by
    filter_upwards [hlogProductLe, hrateNonneg] with n hlog hrate
    rw [hlogarithmicIdentity]
    exact mul_le_mul_of_nonneg_left hlog hrate
  have hnear : ∀ᶠ n : ℕ in atTop,
      limitingLower - error < logarithmicLower n := by
    have hlt : limitingLower - error < limitingLower := by linarith
    have hmem := hlogarithmicLower.eventually (isOpen_Ioi.mem_nhds hlt)
    simpa only [Set.mem_Ioi] using hmem
  filter_upwards [hproduct, hnear, hrateLogLower] with n hproductN hnearN hrateN
  have hfactorPos' (i : ι) : 0 < factor i n := by
    dsimp [factor]
    exact (ENNReal.pow_pos
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (exponent i))) _)
  have hproductPos : 0 < ∏ i : ι, factor i n := by
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact (hfactorPos' i).ne'
  exact ⟨lt_of_lt_of_le hproductPos hproductN,
    le_of_lt hnearN |>.trans hrateN⟩


end ProbabilityTheory

end
