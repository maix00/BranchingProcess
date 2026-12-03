/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BranchProc.Probability.Process.IndepIncrements.Disjoint

namespace BranchProc

/-!
# Independent vectors of finite block positions

## Public declarations

* `finiteBlockPartialSums`: the vector
  `i ↦ ∑ j ∈ (Finset.univ.filter (fun j : S => j.val ≤ i.val)), v j` on a
  finite set `S : Finset ℕ`.
* `HasIndepIncrements.indepFun_finiteBlockPartialSums`: for disjoint finite
  sets of increment indices and a.e.-measurable process coordinates, the two
  partial-sum vectors formed from a monotone grid are independent.
* `HasIndepIncrements.indepFun_adjacentBlockPartialSums`: for `a ≤ b ≤ c`,
  the partial-sum vectors of increments on `[a,b)` and `[b,c)` are
  independent.
* `HasIndepIncrements.indepFun_adjacentBlockPositionVectors`: positions
  relative to the initial point of each of two consecutive blocks satisfy
  `(i ∈ [a,b) ↦ X (t (i+1))-X (t a)) ⟂ᵢ[P]
  (i ∈ [b,c) ↦ X (t (i+1))-X (t b))`, assuming a.e.-measurability of the
  grid coordinates.

The state space is an additive commutative group with measurable subtraction;
no topology, scalar multiplication, completeness or separability is required.
For a finite increment vector `v` indexed by `S`, let
`B_S(i)=\sum_{j\in S,\ j\le i}v_j`. Disjoint increment blocks give
independent partial-sum paths and, for consecutive intervals, independent
positions measured from each interval's left endpoint:

\[\begin{aligned}
B_S(i)&=\sum_{j\in S,\ j\le i}v_j,\\
[a,b)\cap[b,c)&=\varnothing
&\Longrightarrow\quad
  \bigl(X_{t(i+1)}-X_{t(a)}\bigr)_{i\in[a,b)}
  \text{ and }
  \bigl(X_{t(i+1)}-X_{t(b)}\bigr)_{i\in[b,c)}
  \text{ are independent under }P.
\end{aligned}\]
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory

/-- Partial sums of a finite increment vector, ordered by its natural-number
grid indices. The index set need not be an interval. -/
noncomputable def finiteBlockPartialSums {E : Type*} [AddCommMonoid E]
    (S : Finset ℕ) (v : S → E) : S → E :=
  fun i => ∑ j ∈ (Finset.univ : Finset S).filter (fun j => j.val ≤ i.val), v j

private lemma measurable_finiteBlockPartialSums {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (S : Finset ℕ) :
    Measurable (finiteBlockPartialSums (E := E) S) := by
  rw [measurable_pi_iff]
  intro i
  exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)

/-- Telescoping elementary increments across a contiguous block. -/
private lemma sum_Ico_consecutive_sub {E : Type*} [AddCommGroup E]
    (f : ℕ → E) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  rw [Finset.sum_Ico_eq_sub _ hab]
  simp only [Finset.sum_range_sub]
  abel

/-- At a selected grid index, the finite block partial-sum vector recovers
the process displacement from the first block endpoint. -/
private lemma finiteBlockPartialSums_Ico_eq_sub {E : Type*} [AddCommGroup E] (f : ℕ → E)
    (a b : ℕ) (i : Finset.Ico a b) :
    finiteBlockPartialSums (Finset.Ico a b)
      (fun j => f (j.val + 1) - f j.val) i = f (i.val + 1) - f a := by
  let s : Finset (Finset.Ico a b) :=
    (Finset.univ : Finset (Finset.Ico a b)).filter (fun j => j.val ≤ i.val)
  have hmap : s.map (Function.Embedding.subtype _) = Finset.Ico a (i.val + 1) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_Ico, Finset.mem_filter,
      Finset.mem_univ, true_and, s]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Finset.mem_Ico.mp k.property).1, Nat.lt_succ_of_le hk⟩
    · intro hj
      refine ⟨⟨j, Finset.mem_Ico.mpr ⟨hj.1, ?_⟩⟩,
        Nat.le_of_lt_succ hj.2, rfl⟩
      exact lt_of_le_of_lt (Nat.le_of_lt_succ hj.2) (Finset.mem_Ico.mp i.property).2
  have ha : a ≤ i.val + 1 := Nat.le_succ_of_le (Finset.mem_Ico.mp i.property).1
  calc
    finiteBlockPartialSums (Finset.Ico a b)
        (fun j => f (j.val + 1) - f j.val) i =
      ∑ j ∈ s, (f (j.val + 1) - f j.val) := rfl
    _ = ∑ j ∈ Finset.Ico a (i.val + 1), (f (j + 1) - f j) := by
      rw [← hmap, Finset.sum_map]
      rfl
    _ = f (i.val + 1) - f a := sum_Ico_consecutive_sub f a (i.val + 1) ha

/-- The partial-sum paths over two disjoint finite collections of elementary
grid intervals are independent as vectors, not merely coordinatewise. -/
theorem HasIndepIncrements.indepFun_finiteBlockPartialSums
    {Ω Time E : Type*} [MeasurableSpace Ω] [Preorder Time]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P) (t : ℕ → Time) (ht : Monotone t)
    (hXt : ∀ i, AEMeasurable (X (t i)) P)
    (S T : Finset ℕ) (hST : Disjoint S T) :
    (fun ω => finiteBlockPartialSums S
      (fun i => X (t (i.val + 1)) ω - X (t i.val) ω)) ⟂ᵢ[P]
    (fun ω => finiteBlockPartialSums T
      (fun i => X (t (i.val + 1)) ω - X (t i.val) ω)) := by
  let : MeasurableAdd₂ E := ⟨by
    have hm : Measurable (fun p : E × E => p.1 - (0 - p.2)) :=
      measurable_fst.sub (measurable_const.sub measurable_snd)
    simpa only [zero_sub, sub_neg_eq_add] using hm⟩
  exact (BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_increment_vectors (hX := hX) t ht hXt S T hST).comp
    (measurable_finiteBlockPartialSums S)
    (measurable_finiteBlockPartialSums T)

/-- Consecutive finite time blocks have independent partial-sum paths. The
left endpoint of the second block may coincide with the right endpoint of
the first. -/
theorem HasIndepIncrements.indepFun_adjacentBlockPartialSums
    {Ω Time E : Type*} [MeasurableSpace Ω] [Preorder Time]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P) (t : ℕ → Time) (ht : Monotone t)
    (hXt : ∀ i, AEMeasurable (X (t i)) P) (a b c : ℕ) :
    (fun ω => finiteBlockPartialSums (Finset.Ico a b)
      (fun i => X (t (i.val + 1)) ω - X (t i.val) ω)) ⟂ᵢ[P]
    (fun ω => finiteBlockPartialSums (Finset.Ico b c)
      (fun i => X (t (i.val + 1)) ω - X (t i.val) ω)) := by
  apply BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_finiteBlockPartialSums (hX := hX) t ht hXt
  apply Finset.disjoint_left.mpr
  intro i hi₁ hi₂
  simp only [Finset.mem_Ico] at hi₁ hi₂
  omega

/-- On consecutive finite blocks, the vectors of actual positions relative
to each block's initial position are independent. -/
theorem HasIndepIncrements.indepFun_adjacentBlockPositionVectors
    {Ω Time E : Type*} [MeasurableSpace Ω] [Preorder Time]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {X : Time → Ω → E} {P : Measure Ω}
    (hX : HasIndepIncrements X P) (t : ℕ → Time) (ht : Monotone t)
    (hXt : ∀ i, AEMeasurable (X (t i)) P) (a b c : ℕ) :
    (fun ω (i : Finset.Ico a b) => X (t (i.val + 1)) ω - X (t a) ω) ⟂ᵢ[P]
    (fun ω (i : Finset.Ico b c) => X (t (i.val + 1)) ω - X (t b) ω) := by
  have h := BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_adjacentBlockPartialSums (hX := hX) t ht hXt a b c
  convert h using 1
  · funext ω i
    exact (finiteBlockPartialSums_Ico_eq_sub (fun k => X (t k) ω) a b i).symm
  · funext ω i
    exact (finiteBlockPartialSums_Ico_eq_sub (fun k => X (t k) ω) b c i).symm

end ProbabilityTheory
