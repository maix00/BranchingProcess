/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.ManyToOne
public import BranchProc.MeasureTheory.Integral.Moments.FiniteSum
public import BranchProc.Probability.MeasureTheory.Moments.PaleyZygmund
public import BranchProc.Combinatorics.UlamHarris.Line.RayBoundary

namespace BranchProc
/-!
# Second moments from actual spinal MRCA contributions

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_sq_le_spinal_mrca`
  lets C=Σ_u g(u,T), with measurable 0≤g≤1 supported in generation n.
  If 1≤D R_u whenever g(u,T)>0 almost surely under the original tree law,
  then
  E[C²]≤D(E_hat[g(w_n,T)]+Σ_(k<n)E_hat[g(w_n,T)Σ_(i≠w_(k+1))Λ(w_k i)]),
  where Λ(v)=Σ_z g(vz,T) is the actual descendant payoff on the same tree.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_generationPayoff_sq_le_spinal_mrca_aggregated`
  replaces the sibling sum by its finite-bin bound: if each `Λ(k)` is at most
  `bound k` on `g(w_n,T) ≠ 0`, then
  `E[C²] ≤ D (1 + Σ_(k<n) bound k) E_hat[g(w_n,T)]`.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.measure_generationPayoff_ne_zero_ge_of_spinal_mrca`
  adds a first-moment lower bound `a ≤ E[C]` and concludes
  `a² / (D (1 + Σ bound) E_hat[A]) ≤ P(C ≠ 0)` by Paley--Zygmund.

The only probabilistic assumptions are the original Markov offspring kernel
and the existing admissible local family bias. Infinite offspring, unbounded
counts and infinite moments are allowed. The inverse-density budget is explicit;
no expectation-preservation or integrability premise replaces an unproved bound.
There is no second count or tree law. Fixed-generation many-to-one and the
existing first-exit line reindexing supply the whole proof.

This is the change-of-measure and MRCA integration step in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11, extended to arbitrary admissible local bias.
The subsequent ordinary-subtree conditional bounds and stable asymptotic
estimates are separate mathematical steps; this result does not assume them.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem lintegral_generationPayoff_sq_le_spinal_mrca {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (s : B.domain)
    (defaultChild : ι) (n : ℕ)
    (g : List ι → (List ι → Option S) → ℝ≥0∞)
    (hg : ∀ u, Measurable[State.treeFiltration u.length] (g u))
    (hdepth : ∀ t u, g u t ≠ 0 → u.length = n)
    (hunit : ∀ u t, g u t ≤ 1) (D : ℝ≥0∞)
    (hbudget : ∀ᵐ t ∂State.treeKernel Q (some s.1), ∀ u, g u t ≠ 0 →
      1 ≤ D * addressWeight B u.length u.get (State.treeHistory u.length t)) :
    (∫⁻ t, (∑' u, g u t) ^ 2 ∂State.treeKernel Q (some s.1)) ≤
      D * ((∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun v => (t v).map (Sum.elim id Subtype.val)) ∂treeKernel Q B hB (some (Sum.inr s))) +
        ∑ k ∈ Finset.range n, ∫⁻ t,
          g (List.ofFn (spinePrefix defaultChild t n))
            (fun v => (t v).map (Sum.elim id Subtype.val)) *
          (∑' i : ι, if i ≠ spineRay defaultChild t k then
            ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v)
              (fun w => (t w).map (Sum.elim id Subtype.val)) else 0)
          ∂treeKernel Q B hB (some (Sum.inr s))) := by
  let : MeasurableSpace (List ι) := ⊤
  let : MeasurableSingletonClass (List ι) := by infer_instance
  let C (t : List ι → Option S) := ∑' u, g u t
  have hC : Measurable[State.treeFiltration n] C := by
    let : MeasurableSpace (List ι → Option S) := State.treeFiltration n
    change Measurable (fun t => ∑' u, g u t)
    apply Measurable.tsum
    intro u
    by_cases hu : u.length = n
    · change @Measurable _ _ (State.treeFiltration n) _ (g u)
      rw [← hu]
      exact hg u
    · have hz : g u = fun _ => 0 := by
        funext t
        by_contra h
        exact hu (hdepth t u h)
      rw [hz]
      exact measurable_const
  have hCg := hC.mono (State.treeFiltration.le n) le_rfl
  have hG (u : List ι) (hu : u.length = n) :
      Measurable[State.treeFiltration u.length] (fun t => g u t * C t) := by
    have hh : Measurable[State.treeFiltration u.length] C := by
      rw [hu]
      exact hC
    exact (hg u).mul hh
  have hi := lintegral_generationPayoff_eq Q B hB s defaultChild n
    (fun u t => g u t * C t) hG
  let W (t : List ι → Option S) := ∑' u : List ι, if u.length = n then
    addressWeight B u.length u.get (State.treeHistory u.length t) * (g u t * C t) else 0
  have hW : Measurable W := by
    apply Measurable.tsum
    intro u
    by_cases hu : u.length = n
    · simp only [hu,ite_true]
      exact ((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density _ _).comp
        (State.measurable_treeHistory _)).mul
        (((hg u).mono (State.treeFiltration.le _) le_rfl).mul hCg)
    · simp only [hu,ite_false]
      exact measurable_const
  have hp : ∀ᵐ t ∂State.treeKernel Q (some s.1), C t ^ 2 ≤ D * W t := by
    filter_upwards [hbudget] with t ht
    dsimp only [C,W]
    rw [pow_two, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro u
    by_cases hz : g u t = 0
    · simp only [hz,zero_mul,mul_zero,ite_self,le_refl]
    · have hu := hdepth t u hz
      simp only [hu,ite_true]
      calc
        _ = 1 * (g u t * ∑' v, g v t) := (one_mul _).symm
        _ ≤ (D * addressWeight B u.length u.get (State.treeHistory u.length t)) *
            (g u t * ∑' v, g v t) := mul_le_mul' (ht u hz) le_rfl
        _ = _ := mul_assoc _ _ _
  let erase (t : List ι → Option (S ⊕ B.domain)) :=
    fun u => (t u).map (Sum.elim id Subtype.val)
  let A (t : List ι → Option (S ⊕ B.domain)) :=
    g (List.ofFn (spinePrefix defaultChild t n)) (erase t)
  let G (k : ℕ) (t : List ι → Option (S ⊕ B.domain)) :=
    ∑' i : ι, if i ≠ spineRay defaultChild t k then
      ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v) (erase t) else 0
  have he : Measurable erase := Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hj : Measurable (fun p : (List ι → Option S) × List ι => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun u => (hg u).mono (State.treeFiltration.le _) le_rfl)
  have hn (k : ℕ) : Measurable (fun t : List ι → Option (S ⊕ B.domain) =>
      List.ofFn (spinePrefix defaultChild t k)) :=
    (measurable_of_countable List.ofFn).comp (measurable_spinePrefix defaultChild k)
  have hA : Measurable A := hj.comp (he.prodMk (hn n))
  have hGG (k : ℕ) : Measurable (G k) := by
    apply Measurable.tsum
    intro i
    apply Measurable.ite
    · exact (measurableSet_eq_fun measurable_const
        ((measurable_pi_apply k).comp (measurable_spineRay defaultChild))).compl
    · apply Measurable.tsum
      intro v
      exact hj.comp (he.prodMk ((measurable_of_countable
        (fun u : List ι => (u ++ [i]) ++ v)).comp (hn k)))
    · exact measurable_const
  have hs : ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      A t * C (erase t) ≤ A t + ∑ k ∈ Finset.range n, A t * G k t := by
    filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t ht
    obtain ⟨f,⟨hf,hcarrier⟩,_⟩ := ht
    have hfn (k : ℕ) := spinePrefix_eq_of_isRay defaultChild t f hf hcarrier k
    have hfr := spineRay_eq_of_isRay defaultChild t f hf hcarrier
    have hc := tsum_generation_eq_ray_add_siblings f n (fun u => g u (erase t))
      (hdepth (erase t))
    have hscalar : g (lineagePrefix f n) (erase t) * C (erase t) ≤
        g (lineagePrefix f n) (erase t) +
          ∑ k ∈ Finset.range n, g (lineagePrefix f n) (erase t) *
            (∑' i : ι, if i ≠ f k then ∑' v : List ι,
              g ((lineagePrefix f k ++ [i]) ++ v) (erase t) else 0) := by
      change g (lineagePrefix f n) (erase t) * (∑' u, g u (erase t)) ≤ _
      rw [hc, mul_add, Finset.mul_sum]
      apply add_le_add _ le_rfl
      exact (mul_le_mul' le_rfl (hunit _ _)).trans_eq (mul_one _)
    simpa only [A,G,hfn,hfr] using hscalar
  calc
    _ ≤ ∫⁻ t, D * W t ∂State.treeKernel Q (some s.1) := lintegral_mono_ae hp
    _ = D * ∫⁻ t, W t ∂State.treeKernel Q (some s.1) := lintegral_const_mul _ hW
    _ = D * ∫⁻ t, A t * C (erase t) ∂treeKernel Q B hB (some (Sum.inr s)) := by
      rw [show (∫⁻ t, W t ∂State.treeKernel Q (some s.1)) = _ from hi]
    _ ≤ D * ∫⁻ t, A t + ∑ k ∈ Finset.range n, A t * G k t
        ∂treeKernel Q B hB (some (Sum.inr s)) := mul_le_mul' le_rfl (lintegral_mono_ae hs)
    _ = _ := by
      rw [lintegral_add_left hA]
      have hsum := lintegral_finsetSum (μ := treeKernel Q B hB (some (Sum.inr s)))
        (Finset.range n) (f := fun k t => A t * G k t) (fun k _ => hA.mul (hGG k))
      exact congrArg (fun z => D * ((∫⁻ t, A t
        ∂treeKernel Q B hB (some (Sum.inr s))) + z)) hsum

/-- The spinal MRCA second-moment bound with the sibling sum aggregated by
finite bins: if each sibling continuation `G k` is bounded by `bound k` on the
support of the spine factor `A`, then the second moment is at most
`D * (1 + sum_{k<n} bound k) * integral A`. -/
theorem lintegral_generationPayoff_sq_le_spinal_mrca_aggregated
    {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (s : B.domain)
    (defaultChild : ι) (n : ℕ)
    (g : List ι → (List ι → Option S) → ℝ≥0∞)
    (hg : ∀ u, Measurable[State.treeFiltration u.length] (g u))
    (hdepth : ∀ t u, g u t ≠ 0 → u.length = n)
    (hunit : ∀ u t, g u t ≤ 1) (D : ℝ≥0∞)
    (hbudget : ∀ᵐ t ∂State.treeKernel Q (some s.1), ∀ u, g u t ≠ 0 →
      1 ≤ D * addressWeight B u.length u.get (State.treeHistory u.length t))
    (bound : ℕ → ℝ≥0∞)
    (hbound : ∀ k < n, ∀ t : List ι → Option (S ⊕ B.domain),
      g (List.ofFn (spinePrefix defaultChild t n))
        (fun u => (t u).map (Sum.elim id Subtype.val)) ≠ 0 →
      (∑' i : ι, if i ≠ spineRay defaultChild t k then
        ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v)
          (fun u => (t u).map (Sum.elim id Subtype.val)) else 0) ≤ bound k) :
    (∫⁻ t, (∑' u, g u t) ^ 2 ∂State.treeKernel Q (some s.1)) ≤
      D * ((1 + ∑ k ∈ Finset.range n, bound k) *
        ∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
          (fun u => (t u).map (Sum.elim id Subtype.val))
          ∂treeKernel Q B hB (some (Sum.inr s))) := by
  let : MeasurableSpace (List ι) := ⊤
  let : MeasurableSingletonClass (List ι) := by infer_instance
  let erase (t : List ι → Option (S ⊕ B.domain)) :=
    fun u => (t u).map (Sum.elim id Subtype.val)
  let A (t : List ι → Option (S ⊕ B.domain)) :=
    g (List.ofFn (spinePrefix defaultChild t n)) (erase t)
  let G (k : ℕ) (t : List ι → Option (S ⊕ B.domain)) :=
    ∑' i : ι, if i ≠ spineRay defaultChild t k then
      ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v) (erase t) else 0
  have he : Measurable erase := Step.map_measurable (measurable_id.sumElim measurable_subtype_coe)
  have hj : Measurable (fun p : (List ι → Option S) × List ι => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun u => (hg u).mono (State.treeFiltration.le _) le_rfl)
  have hn (k : ℕ) : Measurable (fun t : List ι → Option (S ⊕ B.domain) =>
      List.ofFn (spinePrefix defaultChild t k)) :=
    (measurable_of_countable List.ofFn).comp (measurable_spinePrefix defaultChild k)
  have hA : Measurable A := hj.comp (he.prodMk (hn n))
  have hagg := MeasureTheory.lintegral_mul_sum_le_sum_mul_lintegral
    (treeKernel Q B hB (some (Sum.inr s))) A hA G bound n
    (fun k hk t ht => hbound k hk t ht)
  have hmain := lintegral_generationPayoff_sq_le_spinal_mrca Q B hB s defaultChild n
    g hg hdepth hunit D hbudget
  calc (∫⁻ t, (∑' u, g u t) ^ 2 ∂State.treeKernel Q (some s.1))
      ≤ D * ((∫⁻ t, A t ∂treeKernel Q B hB (some (Sum.inr s))) +
          ∑ k ∈ Finset.range n, ∫⁻ t, A t * G k t
            ∂treeKernel Q B hB (some (Sum.inr s))) := hmain
    _ ≤ D * ((∫⁻ t, A t ∂treeKernel Q B hB (some (Sum.inr s))) +
          (∑ k ∈ Finset.range n, bound k) *
            ∫⁻ t, A t ∂treeKernel Q B hB (some (Sum.inr s))) := by
        gcongr
    _ = D * ((1 + ∑ k ∈ Finset.range n, bound k) *
          ∫⁻ t, A t ∂treeKernel Q B hB (some (Sum.inr s))) := by
        ring

/-- Survival lower bound for the generation-`n` payoff: a first-moment lower
bound and the aggregated spinal MRCA second moment give
`a^2 / second <= P(C != 0)` with `second = D (1 + sum bound) integral A`.
This is the Paley-Zygmund step of the sparse-survival lower bound. -/
theorem measure_generationPayoff_ne_zero_ge_of_spinal_mrca
    {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (s : B.domain)
    (defaultChild : ι) (n : ℕ)
    (g : List ι → (List ι → Option S) → ℝ≥0∞)
    (hg : ∀ u, Measurable[State.treeFiltration u.length] (g u))
    (hdepth : ∀ t u, g u t ≠ 0 → u.length = n)
    (hunit : ∀ u t, g u t ≤ 1) (D : ℝ≥0∞)
    (hbudget : ∀ᵐ t ∂State.treeKernel Q (some s.1), ∀ u, g u t ≠ 0 →
      1 ≤ D * addressWeight B u.length u.get (State.treeHistory u.length t))
    (hmeas : Measurable (fun t => ∑' u, g u t))
    (bound : ℕ → ℝ≥0∞)
    (hbound : ∀ k < n, ∀ t : List ι → Option (S ⊕ B.domain),
      g (List.ofFn (spinePrefix defaultChild t n))
        (fun u => (t u).map (Sum.elim id Subtype.val)) ≠ 0 →
      (∑' i : ι, if i ≠ spineRay defaultChild t k then
        ∑' v : List ι, g ((List.ofFn (spinePrefix defaultChild t k) ++ [i]) ++ v)
          (fun u => (t u).map (Sum.elim id Subtype.val)) else 0) ≤ bound k)
    (a : ℝ≥0∞)
    (hfirst : a ≤ ∫⁻ t, ∑' u, g u t ∂State.treeKernel Q (some s.1))
    (hb : 0 < D * ((1 + ∑ k ∈ Finset.range n, bound k) *
      ∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun u => (t u).map (Sum.elim id Subtype.val))
        ∂treeKernel Q B hB (some (Sum.inr s))))
    (hb_top : D * ((1 + ∑ k ∈ Finset.range n, bound k) *
      ∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun u => (t u).map (Sum.elim id Subtype.val))
        ∂treeKernel Q B hB (some (Sum.inr s))) ≠ ∞) :
    a ^ 2 / (D * ((1 + ∑ k ∈ Finset.range n, bound k) *
      ∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
        (fun u => (t u).map (Sum.elim id Subtype.val))
        ∂treeKernel Q B hB (some (Sum.inr s)))) ≤
      State.treeKernel Q (some s.1) {t | (∑' u, g u t) ≠ 0} := by
  let b : ℝ≥0∞ := D * ((1 + ∑ k ∈ Finset.range n, bound k) *
    ∫⁻ t, g (List.ofFn (spinePrefix defaultChild t n))
      (fun u => (t u).map (Sum.elim id Subtype.val))
      ∂treeKernel Q B hB (some (Sum.inr s)))
  have hsecond := lintegral_generationPayoff_sq_le_spinal_mrca_aggregated Q B hB s
    defaultChild n g hg hdepth hunit D hbudget bound hbound
  exact sq_div_le_measure_ne_zero_of_first_moment_ge (State.treeKernel Q (some s.1))
    (fun t => ∑' u, g u t) hmeas a b hfirst hsecond hb hb_top

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
end
