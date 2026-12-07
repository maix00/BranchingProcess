/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked.Corridor
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Affine
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.AffineStable
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.FirstMoment.MarkedEntrance
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.DomainOfAttraction.Support
import BranchProc.MeasureTheory.Measure.Windows.Marked
import BranchProc.Probability.Distributions.Stable.Attraction.Strictness
import BranchProc.Probability.Distributions.Stable.Support.Sign

/-!
# The actual marked-count second-moment exponent

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate.exists_eventually_firstMoment_lower`:
  the positive box and exact floor entrance yield E[C_n]≥exp(q a_n)
  for every q<θ−c under the original rare-mark cutoff condition.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate.eventually_secondMoment_le_exp`:
  at the original critical clock, the actual marked tube count has
  E[C_n²]≤exp((2θ+width+δ−2c+η)a_n) eventually for every η>0,
  c=(−d C 2^α)width^(−α), provided θ≥c and δ≥0.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.11. The common finite suffix
mesh is inserted in the already proved actual MRCA integral estimate.
The finite sum has at most n terms; its logarithmic prefactor vanishes
by the existing truncated-moment critical-balance result, not an extra
regular-variation or moment assumption. The count is the existing actual
state-tree markedPathCount. No finite family or cross moment is added.
The first/second-moment probability ratio and physical barrier-survival
assembly are derived in BarrierLower, rather than duplicated here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

/-- Mallein v2 Lemma 3.4, p.10: the positive entrance box follows
from the original marked law and its two-sided stable attraction; no box
probability or independence between the coordinates is an extra premise. -/
private theorem exists_entrance_box_of_stable_attraction
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ x y A : ℝ, 0 < x ∧ x < y ∧ 0 < A ∧
      0 < ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} := by
  have hstrict := hDOA.isStrictlyAlphaStable_of_zeroCenter hStable
  have hm := hDOA.measure_Iio_pos_of_limit (hstrict.twoSidedMass_of_cdfAtZero hcdf).1
  have hneg : 0 < ν {z | z.1 < 0} := by
    rw [Measure.map_apply measurable_fst measurableSet_Iio] at hm
    exact hm
  exact BranchProc.MeasureTheory.Measure.exists_negativeWindow_with_bounded_mark ν hneg

/-- The floor prefix contributes precisely ε log r to the normalized
logarithmic cost; this is Mallein v2 Lemma 3.4's entrance cost on p.10.
This is an identity/limit, not a claim that a positive box mass exists. -/
private theorem floor_entrance_log_cost {scale : ℕ → ℝ}
    (hscale : _root_.Filter.Tendsto scale _root_.Filter.atTop _root_.Filter.atTop)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    (∀ n, 0 < r ^ ⌊ε * scale n⌋₊) ∧ _root_.Filter.Tendsto
      (fun n => Real.log (r ^ ⌊ε * scale n⌋₊) / scale n)
      _root_.Filter.atTop (nhds (ε * Real.log r)) := by
  refine ⟨fun n => pow_pos hr _, ?_⟩
  have h := ((tendsto_nat_floor_mul_div_atTop hε).comp hscale).mul_const (Real.log r)
  simpa only [Real.log_pow, Function.comp_def, div_mul_eq_mul_div] using h

private theorem denominator_le_exp (n : ℕ) (hn : 0 < n)
    (a θ width δ c τ : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ width) (hδ : 0 ≤ δ)
    (hτ : 0 ≤ τ) (hcθ : c ≤ θ)
    (hfactor : (n : ℝ≥0∞)+1 ≤ ENNReal.ofReal (Real.exp (τ*a))) :
    ENNReal.ofReal (Real.exp (θ*a)) *
      ((1+∑ k ∈ Finset.range n,
        ENNReal.ofReal (Real.exp ((θ-θ*((k+1 : ℕ):ℝ)/n+width+δ)*a)) *
          ENNReal.ofReal (Real.exp ((τ-c*(1-((k+1 : ℕ):ℝ)/n))*a))) *
        ENNReal.ofReal (Real.exp ((τ-c)*a))) ≤
      ENNReal.ofReal (Real.exp ((2*θ+width+δ-2*c+3*τ)*a)) := by
  let b := θ-c+width+δ+τ
  let W := ENNReal.ofReal (Real.exp (b*a))
  have hW : 1 ≤ W := by
    have hb : 0 ≤ b := by dsimp [b]; linarith
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_nonneg hb ha))
  have hsum : (∑ k ∈ Finset.range n,
      ENNReal.ofReal (Real.exp ((θ-θ*((k+1 : ℕ):ℝ)/n+width+δ)*a)) *
        ENNReal.ofReal (Real.exp ((τ-c*(1-((k+1 : ℕ):ℝ)/n))*a))) ≤ (n : ℝ≥0∞)*W := by
    calc
      _ ≤ ∑ _k ∈ Finset.range n, W := by
        apply Finset.sum_le_sum
        intro k hk
        have hnR : (0 : ℝ)<n := by exact_mod_cast hn
        have ht : 0 ≤ ((k+1 : ℕ):ℝ)/n ∧ ((k+1 : ℕ):ℝ)/n ≤ 1 :=
          ⟨by positivity,(div_le_one hnR).2 (by exact_mod_cast (show k+1≤n by simpa using Finset.mem_range.mp hk))⟩
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hh := mul_nonneg (sub_nonneg.mpr hcθ) ht.1
        calc
          _ = b*a-((θ-c)*(((k+1 : ℕ):ℝ)/n))*a := by dsimp [b]; ring
          _ ≤ b*a := sub_le_self _ (mul_nonneg hh ha)
      _ = _ := by simp
  have hbracket : 1+∑ k ∈ Finset.range n,
      ENNReal.ofReal (Real.exp ((θ-θ*((k+1 : ℕ):ℝ)/n+width+δ)*a)) *
        ENNReal.ofReal (Real.exp ((τ-c*(1-((k+1 : ℕ):ℝ)/n))*a)) ≤
      ((n : ℝ≥0∞)+1)*W := by
    calc
      _ ≤ 1+(n : ℝ≥0∞)*W := add_le_add le_rfl hsum
      _ ≤ W+(n : ℝ≥0∞)*W := add_le_add hW le_rfl
      _ = _ := by ring
  calc
    _ ≤ ENNReal.ofReal (Real.exp (θ*a))*
        ((((n : ℝ≥0∞)+1)*W)*ENNReal.ofReal (Real.exp ((τ-c)*a))) :=
      mul_le_mul' le_rfl (mul_le_mul' hbracket le_rfl)
    _ = ((n : ℝ≥0∞)+1)*ENNReal.ofReal (Real.exp ((2*θ+width+δ-2*c+2*τ)*a)) := by
      calc
        _ = ((n : ℝ≥0∞)+1)*(ENNReal.ofReal (Real.exp (θ*a))*W*
            ENNReal.ofReal (Real.exp ((τ-c)*a))) := by ring
        _ = _ := by
          congr 1
          dsimp [W]
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
          congr 1
          congr 1
          dsimp [b]
          ring
    _ ≤ ENNReal.ofReal (Real.exp (τ*a))*
        ENNReal.ofReal (Real.exp ((2*θ+width+δ-2*c+2*τ)*a)) := mul_le_mul' hfactor le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 1
      congr 1
      ring

private theorem exists_entrance_parameters (α θ width K x y r q : ℝ)
    (hw : 0 < width) (hx : 0 < x) (hxy : x < y)
    (hq : q < θ+K*width^(-α)) :
    ∃ ε η D : ℝ, 0 < ε ∧ 0 < η ∧ y*ε < width ∧
      2*y*ε+η < width ∧ η < x*ε/4 ∧ ε/2+η < width ∧ η < ε/2 ∧
      D < K*(width-2*η)^(-α) ∧ q < θ-ε+ε*Real.log r+D := by
  let gap := θ+K*width^(-α)-q
  have hgap : 0 < gap := sub_pos.mpr hq
  have hy : 0 < y := hx.trans hxy
  have hlog : 0 < 1+|Real.log r| := by positivity
  have hepos : 0 < min (width/(4*(y+1))) (gap/(4*(1+|Real.log r|))) := by positivity
  obtain ⟨ε,hε,he⟩ := exists_between hepos
  have hew := he.trans_le (min_le_left _ _)
  have hegap := he.trans_le (min_le_right _ _)
  have hwε := (lt_div_iff₀ (by positivity : 0 < 4*(y+1))).mp hew
  have hcost := (lt_div_iff₀ (by positivity : 0 < 4*(1+|Real.log r|))).mp hegap
  let D := K*width^(-α)-gap/4
  have hD0 : D < K*width^(-α) := by dsimp [D]; linarith
  have hc : ContinuousAt (fun η : ℝ => K*(width-2*η)^(-α)) 0 := by
    fun_prop (disch := first | exact Or.inl (by simpa using hw.ne') | positivity)
  have hnear : ∀ᶠ η : ℝ in 𝓝 0,
      2*y*ε+η < width ∧ η < x*ε/4 ∧ ε/2+η < width ∧ η < ε/2 ∧
      D < K*(width-2*η)^(-α) := by
    filter_upwards [hc.tendsto.eventually (Ioi_mem_nhds (by simpa using hD0)),
      (show ContinuousAt (fun η : ℝ => 2*y*ε+η) 0 by fun_prop).tendsto.eventually
        (gt_mem_nhds (by nlinarith : 2*y*ε+0 < width)),
      gt_mem_nhds (by positivity : 0 < x*ε/4),
      (show ContinuousAt (fun η : ℝ => ε/2+η) 0 by fun_prop).tendsto.eventually
        (gt_mem_nhds (by nlinarith : ε/2+0 < width)),
      gt_mem_nhds (by positivity : 0 < ε/2)] with η hD h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄,hD⟩
  obtain ⟨η,hη,h₁,h₂,h₃,h₄,hD⟩ := hnear.exists_gt
  refine ⟨ε,η,D,hε,hη,by nlinarith,h₁,h₂,h₃,h₄,hD,?_⟩
  have hl := neg_le_abs (Real.log r)
  have hm := mul_le_mul_of_nonneg_left hl hε.le
  dsimp [D,gap] at *
  nlinarith

/-- The actual second-moment rate of Mallein v2 Lemma 3.4, p.11,
with the original raw clock and its full finite suffix sum. -/
theorem eventually_secondMoment_le_exp {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α limit P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ))
      atTop (𝓝 d))
    (θ width δ : ℝ) (hw : 0 < width) (hδ : 0 ≤ δ)
    (hcθ : (-d*C*2^α)*width^(-α) ≤ θ)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n*stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
      (scale n)/n) atTop (𝓝 1))
    (F : (n : ℕ) → (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hF : ∀ n, Measurable (F n)) (hunit : ∀ n p, F n p ≤ 1)
    (hpath : ∀ n p, F n p ≠ 0 → ∀ j : Fin (n+1),
      (θ*((j : ℝ)/n)-width)*scale n ≤ p.1 j ∧ p.1 j ≤ θ*((j : ℝ)/n)*scale n)
    (hmark : ∀ n p, F n p ≠ 0 → ∀ j : Fin n,
      p.2 j ≤ Real.log (1+Real.exp (δ*scale n)))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n (F n) t)^2
        ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp ((2*θ+width+δ-2*((-d*C*2^α)*width^(-α))+η)*scale n)) := by
  let ν := tiltedPotentialLaw φ (-1) μ
  let : IsProbabilityMeasure ν := tiltedPotentialLaw_isProbability φ μ hb
  let c := (-d*C*2^α)*width^(-α)
  let τ := η/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hupper := BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.AffineStable.eventually_uniform_suffix_upper ν hDOA hEscape hd hclock
    θ width hw scale hscale hbalance τ hτ
  have hbal : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ scale n*stableScaleTime α ν (scale n)/n :=
    (hbalance.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ)<1))).mono (fun _ h => h.le)
  have hlog := StableScaleTime.tendsto_log_nat_div (by norm_num : (0 : ℝ)<1/2) hscale hbal
  have hlogFactor : Tendsto (fun n : ℕ => (Real.log 2+Real.log (n : ℝ))/scale n) atTop (𝓝 0) := by
    have h := (show Tendsto (fun n => Real.log 2/scale n) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop hscale).add hlog
    simpa only [zero_add,add_div] using h
  filter_upwards [hupper,hscale.eventually_gt_atTop 0,eventually_ge_atTop (1 : ℕ),
    hlogFactor.eventually (gt_mem_nhds hτ)] with n hn ha hn1 hsmall
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ)<n := by exact_mod_cast hnpos
  let L := fun k : ℕ => (θ*((k : ℝ)/n)-width)*scale n
  let V := fun k : ℕ => θ*((k : ℝ)/n)*scale n
  let b := fun k : ℕ => (τ-c*(1-(k : ℝ)/n))*scale n
  have hprob : ∀ k ≤ n, ∀ y : ℝ, tiltedIncrementFieldLaw φ μ {increment |
      ∀ j : Fin (n-k+1), L (k+j) ≤ history (n-k) y increment j ∧
        history (n-k) y increment j ≤ V (k+j)} ≤ ENNReal.ofReal (Real.exp (b k)) := by
    intro k hk y
    have h := hn (n-k) (Nat.sub_le n k) (y/scale n-θ*((k : ℝ)/n))
    apply le_trans (measure_mono ?_) (h.trans_eq ?_)
    · intro increment hi j
      have hj := hi j
      simp only [history_eq_fromIncrements,AdditivePath.fromIncrements] at hj
      have he : y/scale n-θ*((k : ℝ)/n)+(scale n)⁻¹*AdditivePath.displacement j increment =
          (y+AdditivePath.displacement j increment)/scale n-θ*((k : ℝ)/n) := by ring
      rw [he]
      constructor
      · apply (le_sub_iff_add_le).2
        apply (le_div_iff₀ ha).2
        convert hj.1 using 1; dsimp [L]; push_cast; ring
      · apply (sub_le_iff_le_add).2
        apply (div_le_iff₀ ha).2
        convert hj.2 using 1; dsimp [V]; push_cast; ring
    · congr 1
      congr 1
      dsimp [b]
      rw [Nat.cast_sub hk,sub_div,div_self hnR.ne']
  obtain ⟨_,_,hsecond,_⟩ :=
    BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.markedCount_probability_ratio_of_exponentialTubeBounds φ μ hb n L V
      (δ*scale n) (hF n) (hunit n) (hpath n) (hmark n) b hprob
  have hfactor : (n : ℝ≥0∞)+1 ≤ ENNReal.ofReal (Real.exp (τ*scale n)) := by
    have hln := (div_lt_iff₀ ha).mp hsmall
    have hnn : (n : ℝ)+1 ≤ 2*(n : ℝ) := by exact_mod_cast (show n+1≤2*n by omega)
    have hexp : 2*(n : ℝ)=Real.exp (Real.log 2+Real.log (n : ℝ)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ)<2),Real.exp_log hnR]
    have hh := hnn.trans (hexp.trans_le (Real.exp_le_exp.mpr hln.le))
    simpa only [ENNReal.ofReal_add (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.ofReal_natCast,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
  have hnum := denominator_le_exp n hnpos (scale n) θ width δ c τ ha.le hw.le hδ hτ.le hcθ hfactor
  have hs : (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n (F n) t)^2
      ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (Real.exp ((2*θ+width+δ-2*c+3*τ)*scale n)) := by
    have hV : V n=θ*scale n := by simp [V,hnR.ne']
    have hb0 : b 0=(τ-c)*scale n := by simp [b]
    have he (k : ℕ) : θ*scale n-L (k+1)+δ*scale n =
        (θ-θ*((k+1 : ℕ):ℝ)/n+width+δ)*scale n := by
      dsimp [L]
      ring
    rw [hV,hb0] at hsecond
    simp_rw [he] at hsecond
    exact hsecond.trans hnum
  apply hs.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp [τ,c] at *
  nlinarith

/-- The actual first-moment lower exponent of Mallein v2 Lemma 3.4,
p.10. The rare-mark input is at the original cutoff and original scale;
no first-moment estimate or entrance probability is assumed. -/
theorem exists_eventually_firstMoment_lower {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧
          ∀ θ width δ : ℝ, 0 ≤ θ → 0 < width → 0 < δ →
          ∀ (scale : ℕ → ℝ), Tendsto scale atTop atTop →
          Tendsto (fun n => scale n*stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
            (scale n)/n) atTop (𝓝 1) →
          Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (scale n) *
            (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
              {z | Real.log (1+Real.exp (δ*scale n)) < z.2}) atTop (𝓝 0) →
          ∀ q < θ+d*C*2^α*width^(-α),
          ∀ᶠ n in atTop,
            let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
              {p | (∀ j, -(width*scale n)+(θ*scale n/n)*j ≤ p.1 j ∧
                  p.1 j ≤ (θ*scale n/n)*j) ∧
                ∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*scale n))}
            ENNReal.ofReal (Real.exp (q*scale n)) ≤
              ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
                n (G.indicator (fun _ => 1)) t
                ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let : IsProbabilityMeasure ν :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  have hfst : ν.map Prod.fst=tiltedPotentialLaw φ (-1) μ :=
    tiltedMarkedPotentialLaw_fst φ (-1) μ (relativeSpinalWeight_measurable φ)
  let : IsProbabilityMeasure (tiltedPotentialLaw φ (-1) μ) :=
    tiltedPotentialLaw_isProbability φ μ hb
  have hDOAν : IsInDomainOfAttractionAlong (ν.map Prod.fst) limit B (fun _ => 0) := by
    simpa only [hfst] using hDOA
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hLower⟩ :=
    BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.Moving.Affine.exists_remaining_endpoint_lower ν hDOAν hStable hcdf
  refine ⟨d,hd,by simpa only [hfst] using hclock,P,hP,C,hEscape,?_⟩
  intro θ width δ hθ hw hδ scale hscale hbalance htail q hq
  have hbalν : Tendsto (fun n => scale n*stableScaleTime α (ν.map Prod.fst) (scale n)/n)
      atTop (𝓝 1) := by simpa only [hfst] using hbalance
  obtain ⟨x,y,A,hx,hxy,hA,hbox⟩ :=
    exists_entrance_box_of_stable_attraction ν hDOAν hStable hcdf
  let box := {z : ℝ × ℝ | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A}
  let r := (ν box).toReal
  have hr : 0 < r := ENNReal.toReal_pos hbox.ne' (measure_ne_top _ _)
  obtain ⟨ε,η,D,hε,hη,hyε,hl,hu,htl,htu,hD,hqlimit⟩ :=
    exists_entrance_parameters α θ width (d*C*2^α) x y r q hw hx hxy hq
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOAν.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOAν.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hscale
  have haRatio : Tendsto (fun n => scale n/(n : ℝ)) atTop (𝓝 0) := by
    have h := hbalν.div_atTop hκ
    apply h.congr'
    filter_upwards [hκ.eventually_gt_atTop 0] with n hn
    change (scale n*κ n/n)/κ n=scale n/(n : ℝ)
    field_simp
  have hsmall : Tendsto (fun n => κ n/(n : ℝ)) atTop (𝓝 0) := by
    have h := hbalν.div_atTop hscale
    apply h.congr'
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    change (scale n*κ n/n)/scale n=κ n/(n : ℝ)
    field_simp
  let p := fun n => ⌊ε*scale n⌋₊
  let H := fun n => n-p n
  have hp : Tendsto (fun n => (p n : ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_
      (show Tendsto (fun n => ε*scale n/n) atTop (𝓝 0) by
        simpa only [mul_zero,mul_div_assoc] using haRatio.const_mul ε)
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact Nat.floor_le (mul_nonneg hε.le hn.le)
  have htailν : Tendsto (fun n => κ n*ν.real
      {z | Real.log (1+Real.exp (δ*scale n)) < z.2}) atTop (𝓝 0) := by
    simpa only [κ,hfst,ν] using htail
  have hsuffix := hLower θ width ε x y η D hθ hε hx hxy.le hη hl hu htl htu hD
    scale (fun n => Real.log (1+Real.exp (δ*scale n))) p hscale hsmall hp htailν
  have htotal : Tendsto (fun n : ℕ => (n : ℝ)/n) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [div_self (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  have hH := Asymptotics.tendsto_nat_sub_div_nat_of_horizon_and_vanishingBlock htotal hp
    (by norm_num : (0 : ℝ)<1)
  have hratio : Tendsto (fun n => (D*(H n : ℝ)/κ n)/scale n) atTop (𝓝 D) := by
    have ht := (hH.div hbalν (by norm_num : (1 : ℝ) ≠ 0)).const_mul D
    simp only [div_one,mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ),hscale.eventually_gt_atTop 0,
      hκ.eventually_gt_atTop 0] with n hn ha hk
    change D*(((H n : ℝ)/n)/(scale n*κ n/n))=(D*(H n : ℝ)/κ n)/scale n
    field_simp [ha.ne',hk.ne',show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have hpow := floor_entrance_log_cost hscale hε.le hr
  let exponent := fun n => (θ-ε)*scale n+Real.log (r^(p n))+D*(H n : ℝ)/κ n
  have hexponent : Tendsto (fun n => exponent n/scale n) atTop
      (𝓝 (θ-ε+ε*Real.log r+D)) := by
    have hconstant : Tendsto (fun n => ((θ-ε)*scale n)/scale n) atTop (𝓝 (θ-ε)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hscale.eventually_gt_atTop 0] with n hn
      field_simp
    have ht := (hconstant.add hpow.2).add hratio
    simpa only [exponent,add_div,p] using ht
  have hdrift : Tendsto (fun n => θ*scale n/n) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using haRatio.const_mul θ
  have hfit := ((hdrift.const_add y).mul_const ε).eventually
    (gt_mem_nhds (by simpa only [add_zero] using hyε))
  have htime := (haRatio.const_mul ε).eventually
    (gt_mem_nhds (by norm_num : ε*(0 : ℝ)<1))
  filter_upwards [hsuffix,hexponent.eventually (Ioi_mem_nhds hqlimit),
    hscale.eventually_gt_atTop 0,hκ.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ),
    (hscale.const_mul_atTop hε).eventually_ge_atTop 2,
    hdrift.eventually (gt_mem_nhds (hx.trans hxy)),hfit,htime,
    (hscale.const_mul_atTop hδ).eventually_ge_atTop A]
    with n hS hExp ha hk hn hsize hdy hfitN htimeN hAn
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hAcut : A ≤ Real.log (1+Real.exp (δ*scale n)) := hAn.trans (by
    conv_lhs => rw [← Real.log_exp (δ*scale n)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_nonneg (δ*scale n)]))
  have htimeN' : ε*scale n ≤ (n : ℝ) := by
    have hh := (div_lt_iff₀ hnR).mp (show ε*scale n/n < 1 by simpa only [mul_div_assoc] using htimeN)
    simpa only [one_mul] using hh.le
  have hfinite := BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.floor_entrance_firstMoment_lower φ μ hb n
    (scale n) ε x y (θ*scale n/n) width A (δ*scale n) (-ε*scale n) 0
    ha hε hx.le hxy.le (by positivity) hdy.le hsize hfitN.le htimeN' hAcut
    (ENNReal.ofReal (Real.exp (D*(H n : ℝ)/κ n))) hS
  have hweight : (θ*scale n/n)*(n : ℝ)+(-ε*scale n)=(θ-ε)*scale n := by
    field_simp [hnR.ne']
    ring
  rw [hweight] at hfinite
  have hrmass : ν box=ENNReal.ofReal r := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hproduct : ENNReal.ofReal (Real.exp ((θ-ε)*scale n)) *
      ((ν box)^(p n)*ENNReal.ofReal (Real.exp (D*(H n : ℝ)/κ n))) =
      ENNReal.ofReal (Real.exp (exponent n)) := by
    rw [hrmass,← ENNReal.ofReal_pow hr.le]
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _),← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    have hpown : 0 < r^(p n) := hpow.1 n
    simp only [exponent,Real.exp_add]
    rw [Real.exp_log hpown]
    ring
  rw [hproduct] at hfinite
  apply le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hfinite
  exact (lt_div_iff₀ ha).mp hExp |>.le

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate

end BranchProc
