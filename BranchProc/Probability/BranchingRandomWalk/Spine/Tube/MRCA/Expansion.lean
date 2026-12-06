/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.MRCAExpansion
public import BranchProc.Probability.Process.RandomWalk.Path.Corridor.Affine

namespace BranchProc

/-!
# Corridor tests across an ancestral prefix

## Public declarations

Let \(A_{k}(a,v,\Delta,U)\) be the affine corridor through time \(k\),
with lower boundary \(a+vj\), width \(\Delta\), and terminal bound \(U\).
For a node \(u\) with \(|u|=m\), let \(H_m(u)\) be its ancestral history
and let \(\eta\) be a continuation path starting at its endpoint. Then
`pathGenerationPrefixTest_affineCorridorThrough` gives
\[
  T_{m,n}(\mathbf 1_{A_{m+n+1}})(x,\omega,u;\eta)
    =\mathbf 1_{\{H_m(u)\in\operatorname{Prefix}_m(a,v,\Delta)\}}
      \mathbf 1_{\{\eta\in A_{n+1}(a+vm,v,\Delta,U)\}},
\]
where \(T_{m,n}\) is `pathGenerationPrefixTest` and
\(\operatorname{Prefix}_m\) is `affineCorridorPrefix`. This is the
pathwise factorization used to pass from a global corridor test to the
conditional continuation contribution at a fixed ancestor.

- `movingCorridorThrough N lower upper` is the time-dependent corridor
  `lower k ≤ h k ≤ upper k` for every `k ≤ N`.
- `prependHistory_mem_movingCorridorThrough_iff` splits it at the initial
  position into the initial window and the shifted continuation corridor,
  without affine arithmetic. This is the set-level factorization for the
  moving marked corridor.
- `pathGenerationPrefixTest_movingCorridorThrough` is the pathwise
  factorization of the moving corridor indicator at a fixed ancestor: the
  sliced test is the prefix corridor indicator times the shifted continuation
  corridor indicator. Its `succ` step uses
  `prependHistory_mem_movingCorridorThrough_iff` in place of the affine split.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal
open _root_.Classical

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk

/-- The moving (time-dependent) corridor through time `N`: the position stays
in `[lower k, upper k]` at every time `k ≤ N`. This is the target of the
moving marked corridor payoff, in contrast to the affine corridor. -/
def movingCorridorThrough (N : ℕ) (lower upper : ℕ → ℝ) : Set (Fin (N + 1) → ℝ) :=
  {h | ∀ k : Fin (N + 1), h k ∈ Set.Icc (lower (k : ℕ)) (upper (k : ℕ))}

/-- Splitting a moving corridor at the initial position: the full corridor
through time `N + 1` is the initial window together with the shifted corridor
through time `N` for the continuation. This is the set-level factorization
underlying the moving MRCA contribution, without affine arithmetic. -/
theorem prependHistory_mem_movingCorridorThrough_iff
    {N : ℕ} (initial : ℝ) (tail : Fin (N + 1) → ℝ) (lower upper : ℕ → ℝ) :
    prependHistory initial tail ∈ movingCorridorThrough (N + 1) lower upper ↔
      initial ∈ Set.Icc (lower 0) (upper 0) ∧
        tail ∈ movingCorridorThrough N
          (fun k => lower (k + 1)) (fun k => upper (k + 1)) := by
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · have h0 := h ⟨0, Nat.succ_pos (N + 1)⟩
      simpa using h0
    · have hk := h k.succ
      simpa using hk
  · rintro ⟨h0, ht⟩ k
    refine Fin.cases ?_ ?_ k
    · simpa using h0
    · intro k
      simpa using ht k

/-- A moving corridor is measurable: it is the finite intersection of the
coordinate windows `[lower k, upper k]`. -/
theorem measurableSet_movingCorridorThrough (N : ℕ) (lower upper : ℕ → ℝ) :
    MeasurableSet (movingCorridorThrough N lower upper) := by
  have hEq : movingCorridorThrough N lower upper =
      ⋂ k : Fin (N + 1),
        (fun h : Fin (N + 1) → ℝ => h k) ⁻¹' Set.Icc (lower (k : ℕ)) (upper (k : ℕ)) := by
    ext h
    simp [movingCorridorThrough]
  rw [hEq]
  exact MeasurableSet.iInter fun k =>
    measurableSet_Icc.preimage (measurable_pi_apply k)

/-- Restricting the full tube indicator to a fixed ancestral address gives
the prefix test times the shifted continuation test. The continuation path
starts at the endpoint of that address. -/
private lemma pathGenerationPrefixTest_zero
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (m n : ℕ) (x : ℝ)
    (ω : StepField ℕ X) (u : TreeNode ℕ) :
    pathGenerationPrefixTest φ m n (fun _ => 0) x ω u = fun _ => 0 := by
  induction m generalizing x ω u with
  | zero =>
      cases u <;> rfl
  | succ m ih =>
      cases u with
      | nil => rfl
      | cons i u =>
          simpa [pathGenerationPrefixTest] using
            ih (x + (ω []).potentialValue' φ i) (subtreeStepField [i] ω) u

theorem pathGenerationPrefixTest_affineCorridorThrough
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (m n : ℕ) (initial lower drift width endpointUpper : ℝ)
    (ω : StepField ℕ X) (u : TreeNode ℕ) (hu : u.length = m)
    (tail : Fin (n + 2) → ℝ)
    (htail : tail ⟨0, by omega⟩ =
      pathHistory φ m initial ω u ⟨m, Nat.lt_succ_self m⟩) :
    pathGenerationPrefixTest φ m n
      ((affineCorridorThrough (n + 1 + m) lower drift width endpointUpper).indicator
        (fun _ => (1 : ℝ≥0∞))) initial ω u tail =
      if pathHistory φ m initial ω u ∈
          affineCorridorPrefix m lower drift width then
        (affineCorridorThrough (n + 1)
          (lower + drift * (m : ℝ)) drift width endpointUpper).indicator
            (fun _ => (1 : ℝ≥0∞)) tail
      else 0 := by
  classical
  induction m generalizing n initial lower ω u tail with
  | zero =>
      cases u with
      | nil =>
          let k₀ : Fin (n + 2) := ⟨0, by omega⟩
          have htail0 : tail k₀ = initial := by
            simpa [k₀, pathHistory, pathPotential] using htail
          have hpref : pathHistory φ 0 initial ω [] ∈
              affineCorridorPrefix 0 lower drift width ↔
                initial ∈ affineCorridorInitialWindow lower width := by
            simp [pathHistory, pathPotential, affineCorridorPrefix,
              affineCorridorInitialWindow]
          change (affineCorridorThrough (n + 1) lower drift width endpointUpper).indicator
              (fun _ => (1 : ℝ≥0∞)) tail =
            if pathHistory φ 0 initial ω [] ∈
                affineCorridorPrefix 0 lower drift width then
              (affineCorridorThrough (n + 1)
                (lower + drift * (0 : ℕ)) drift width endpointUpper).indicator
                  (fun _ => (1 : ℝ≥0∞)) tail
            else 0
          by_cases hx : initial ∈ affineCorridorInitialWindow lower width
          · have hmem : pathHistory φ 0 initial ω [] ∈
                affineCorridorPrefix 0 lower drift width := hpref.mpr hx
            rw [ite_eq_left hmem]
            simp only [Nat.cast_zero, mul_zero, add_zero]
          · have hnot : tail ∉
                affineCorridorThrough (n + 1) lower drift width endpointUpper := by
              intro ht
              have hcoord := ht.1 k₀
              have hlow : lower ≤ tail k₀ := by
                simpa [k₀] using hcoord.1
              have hupp : tail k₀ ≤ lower + width := by
                simpa [k₀] using hcoord.2
              apply hx
              exact ⟨by simpa [htail0] using hlow,
                by simpa [htail0] using hupp⟩
            have hprefixFalse : pathHistory φ 0 initial ω [] ∉
                affineCorridorPrefix 0 lower drift width := mt hpref.mp hx
            rw [ite_eq_right hprefixFalse]
            simp [Set.indicator_apply, hnot]
      | cons i u => simp at hu
  | succ m ih =>
      cases u with
      | nil => simp at hu
      | cons i u =>
          have hu' : u.length = m := by simpa using hu
          let x' := initial + (ω []).potentialValue' φ i
          let ω' := subtreeStepField [i] ω
          have htail' : tail ⟨0, by omega⟩ =
              pathHistory φ m x' ω' u ⟨m, Nat.lt_succ_self m⟩ := by
            calc
              tail ⟨0, by omega⟩ =
                  pathHistory φ (m + 1) initial ω (i :: u)
                    ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := htail
              _ = initial + pathPotential φ ω (i :: u) :=
                pathHistory_last φ (m + 1) initial ω (i :: u) hu
              _ = x' + pathPotential φ ω' u := by
                rw [pathPotential_cons]
                ring
              _ = pathHistory φ m x' ω' u ⟨m, Nat.lt_succ_self m⟩ :=
                (pathHistory_last φ m x' ω' u hu').symm
          let tailCorridor : Set (Fin ((n + 1 + m) + 1) → ℝ) :=
            affineCorridorThrough (n + 1 + m) (lower + drift) drift width endpointUpper
          have houter (tail' : Fin ((n + 1 + m) + 1) → ℝ) :
              ((affineCorridorThrough (n + 1 + (m + 1)) lower drift width
                endpointUpper).indicator (fun _ => (1 : ℝ≥0∞))
                (prependHistory initial tail')) =
              if initial ∈ affineCorridorInitialWindow lower width then
                tailCorridor.indicator (fun _ => (1 : ℝ≥0∞)) tail' else 0 := by
            rw [Set.indicator_apply, Set.indicator_apply]
            rw [show prependHistory initial tail' ∈
                affineCorridorThrough (n + 1 + (m + 1)) lower drift width endpointUpper ↔
                  initial ∈ affineCorridorInitialWindow lower width ∧
                    tail' ∈ tailCorridor by
                  simpa only [Nat.add_succ, tailCorridor] using
                    (affineCorridorThrough_prependHistory_iff
                      (n + 1 + m) lower drift width endpointUpper initial tail')]
            by_cases hx : initial ∈ affineCorridorInitialWindow lower width <;>
              simp [hx, tailCorridor]
          have houterFun :
              (fun tail' : Fin ((n + 1 + m) + 1) → ℝ =>
                (affineCorridorThrough (n + 1 + (m + 1)) lower drift width
                  endpointUpper).indicator (fun _ => (1 : ℝ≥0∞))
                  (prependHistory initial tail')) =
              (fun tail' => if initial ∈ affineCorridorInitialWindow lower width then
                tailCorridor.indicator (fun _ => (1 : ℝ≥0∞)) tail' else 0) := by
            funext tail'
            exact houter tail'
          have htest := ih n x' (lower + drift) ω' u hu' tail htail'
          dsimp [pathGenerationPrefixTest]
          change pathGenerationPrefixTest φ m n
            (fun tail' : Fin ((n + 1 + m) + 1) → ℝ =>
              (affineCorridorThrough (n + 1 + (m + 1)) lower drift width
                endpointUpper).indicator (fun _ => (1 : ℝ≥0∞))
                (prependHistory initial tail'))
            x' ω' u tail = _
          rw [houterFun]
          by_cases hx : initial ∈ affineCorridorInitialWindow lower width
          · simp only [hx, ite_eq_left]
            rw [htest]
            have hprefix :
                pathHistory φ (m + 1) initial ω (i :: u) ∈
                    affineCorridorPrefix (m + 1) lower drift width ↔
                  pathHistory φ m x' ω' u ∈
                    affineCorridorPrefix m (lower + drift) drift width := by
              rw [pathHistory_cons]
              simpa [affineCorridorPrefix_prependHistory_iff, hx, x', ω']
            have hshift :
                lower + drift + drift * (m : ℝ) =
                  lower + drift * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [← hprefix, hshift]
          · have hprefixFalse :
                pathHistory φ (m + 1) initial ω (i :: u) ∉
                    affineCorridorPrefix (m + 1) lower drift width := by
              rw [pathHistory_cons]
              intro hmem
              exact hx ((affineCorridorPrefix_prependHistory_iff m lower drift width
                initial (pathHistory φ m x' ω' u)).mp hmem).1
            simp only [hx, hprefixFalse]
            simp [pathGenerationPrefixTest_zero]

/-- Restricting the moving corridor indicator to a fixed ancestral address
gives the prefix corridor times the shifted continuation corridor. The
continuation path starts at the endpoint of that address. This is the moving
analogue of `pathGenerationPrefixTest_affineCorridorThrough`; the `succ` step
uses `prependHistory_mem_movingCorridorThrough_iff` instead of the affine
split, and no drift or width arithmetic is involved. -/
theorem pathGenerationPrefixTest_movingCorridorThrough
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (m n : ℕ) (initial : ℝ) (lower upper : ℕ → ℝ)
    (ω : StepField ℕ X) (u : TreeNode ℕ) (hu : u.length = m)
    (tail : Fin (n + 2) → ℝ)
    (htail : tail ⟨0, by omega⟩ =
      pathHistory φ m initial ω u ⟨m, Nat.lt_succ_self m⟩) :
    pathGenerationPrefixTest φ m n
      ((movingCorridorThrough (n + 1 + m) lower upper).indicator
        (fun _ => (1 : ℝ≥0∞))) initial ω u tail =
      if pathHistory φ m initial ω u ∈ movingCorridorThrough m lower upper then
        (movingCorridorThrough (n + 1)
          (fun k => lower (m + k)) (fun k => upper (m + k))).indicator
            (fun _ => (1 : ℝ≥0∞)) tail
      else 0 := by
  classical
  induction m generalizing n initial lower upper ω u tail with
  | zero =>
      cases u with
      | nil =>
          let k₀ : Fin (n + 2) := ⟨0, by omega⟩
          have htail0 : tail k₀ = initial := by
            simpa [k₀, pathHistory, pathPotential] using htail
          have hpref : pathHistory φ 0 initial ω [] ∈
              movingCorridorThrough 0 lower upper ↔
                initial ∈ Set.Icc (lower 0) (upper 0) := by
            simp [pathHistory, pathPotential, movingCorridorThrough]
          have hcontL : (fun k => lower (0 + k)) = lower := by
            funext k
            simp
          have hcontU : (fun k => upper (0 + k)) = upper := by
            funext k
            simp
          change (movingCorridorThrough (n + 1) lower upper).indicator
              (fun _ => (1 : ℝ≥0∞)) tail =
            if pathHistory φ 0 initial ω [] ∈
                movingCorridorThrough 0 lower upper then
              (movingCorridorThrough (n + 1)
                (fun k => lower (0 + k)) (fun k => upper (0 + k))).indicator
                  (fun _ => (1 : ℝ≥0∞)) tail
            else 0
          rw [hcontL, hcontU]
          by_cases hx : initial ∈ Set.Icc (lower 0) (upper 0)
          · rw [ite_eq_left (hpref.mpr hx)]
          · rw [ite_eq_right (mt hpref.mp hx)]
            rw [Set.indicator_apply, if_neg]
            intro hmem
            exact hx (by
              have h0 := hmem k₀
              simpa [htail0] using h0)
      | cons i u => simp at hu
  | succ m ih =>
      cases u with
      | nil => simp at hu
      | cons i u =>
          have hu' : u.length = m := by simpa using hu
          let x' := initial + (ω []).potentialValue' φ i
          let ω' := subtreeStepField [i] ω
          have htail' : tail ⟨0, by omega⟩ =
              pathHistory φ m x' ω' u ⟨m, Nat.lt_succ_self m⟩ := by
            calc
              tail ⟨0, by omega⟩ =
                  pathHistory φ (m + 1) initial ω (i :: u)
                    ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := htail
              _ = initial + pathPotential φ ω (i :: u) :=
                pathHistory_last φ (m + 1) initial ω (i :: u) hu
              _ = x' + pathPotential φ ω' u := by
                rw [pathPotential_cons]
                ring
              _ = pathHistory φ m x' ω' u ⟨m, Nat.lt_succ_self m⟩ :=
                (pathHistory_last φ m x' ω' u hu').symm
          have houter (tail' : Fin ((n + 1 + m) + 1) → ℝ) :
              ((movingCorridorThrough ((n + 1 + m) + 1) lower upper).indicator
                (fun _ => (1 : ℝ≥0∞)) (prependHistory initial tail')) =
              if initial ∈ Set.Icc (lower 0) (upper 0) then
                (movingCorridorThrough (n + 1 + m) (fun k => lower (k + 1))
                  (fun k => upper (k + 1))).indicator (fun _ => (1 : ℝ≥0∞)) tail'
              else 0 := by
            rw [Set.indicator_apply, Set.indicator_apply]
            rw [prependHistory_mem_movingCorridorThrough_iff (N := n + 1 + m)]
            by_cases hx : initial ∈ Set.Icc (lower 0) (upper 0) <;>
              simp [hx]
          have houterFun :
              (fun tail' : Fin ((n + 1 + m) + 1) → ℝ =>
                (movingCorridorThrough (n + 1 + (m + 1)) lower upper).indicator
                  (fun _ => (1 : ℝ≥0∞)) (prependHistory initial tail')) =
              (fun tail' => if initial ∈ Set.Icc (lower 0) (upper 0) then
                (movingCorridorThrough (n + 1 + m) (fun k => lower (k + 1))
                  (fun k => upper (k + 1))).indicator (fun _ => (1 : ℝ≥0∞)) tail'
                else 0) := by
            funext tail'
            exact houter tail'
          have htest := ih n x' (fun k => lower (k + 1)) (fun k => upper (k + 1))
            ω' u hu' tail htail'
          dsimp only [pathGenerationPrefixTest]
          change pathGenerationPrefixTest φ m n
            (fun tail' : Fin ((n + 1 + m) + 1) → ℝ =>
              (movingCorridorThrough (n + 1 + (m + 1)) lower upper).indicator
                (fun _ => (1 : ℝ≥0∞)) (prependHistory initial tail'))
            x' ω' u tail = _
          rw [houterFun]
          by_cases hx : initial ∈ Set.Icc (lower 0) (upper 0)
          · simp only [hx, ite_eq_left]
            rw [htest]
            have hprefix :
                pathHistory φ (m + 1) initial ω (i :: u) ∈
                    movingCorridorThrough (m + 1) lower upper ↔
                  pathHistory φ m x' ω' u ∈
                    movingCorridorThrough m (fun k => lower (k + 1))
                      (fun k => upper (k + 1)) := by
              rw [pathHistory_cons]
              rw [prependHistory_mem_movingCorridorThrough_iff (N := m)]
              constructor
              · intro hmem
                exact hmem.2
              · intro hmem
                exact ⟨hx, hmem⟩
            have hcontL : (fun k => (fun j => lower (j + 1)) (m + k)) =
                fun k => lower ((m + 1) + k) := by
              funext k
              exact congrArg lower (by omega)
            have hcontU : (fun k => (fun j => upper (j + 1)) (m + k)) =
                fun k => upper ((m + 1) + k) := by
              funext k
              exact congrArg upper (by omega)
            rw [← hprefix]
            rw [hcontL, hcontU]
          · have hprefixFalse :
                pathHistory φ (m + 1) initial ω (i :: u) ∉
                    movingCorridorThrough (m + 1) lower upper := by
              rw [pathHistory_cons]
              rw [prependHistory_mem_movingCorridorThrough_iff (N := m)]
              intro hmem
              exact hx hmem.1
            simp only [hx, hprefixFalse]
            simp [pathGenerationPrefixTest_zero]

end ProbabilityTheory.BranchingRandomWalk.Spine

end
