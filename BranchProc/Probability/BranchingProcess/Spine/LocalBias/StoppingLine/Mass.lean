/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight
public import BranchProc.Probability.BranchingProcess.State.Observation.History
public import BranchProc.Combinatorics.UlamHarris.Line.Truncation
public import BranchProc.Probability.Process.Tree.Line.Basic

namespace BranchProc

/-!
# Ancestral mass on a line and its generation truncations

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `mass_ne_zero_of_meets_weightedRay` derives nonzero line mass when a ray
  of nonzero ancestral products meets the line, with no probability premise.
* `mass bias L` is the sum of ancestral local-density products on `L`.
* `measurable_mass` observes this mass for countable slots and measurable node membership;
  neither an antichain nor a probability law is needed.
* `measurable_generationMass` proves measurability of each generation contribution.
* `unexitedMass_eq_generationMass_add_avoiding` separates strict and inclusive avoidance.
* `generationMass bias L n` is its contribution at depth `n`.
* `unexitedMass bias L n` sums weights at depth `n` before any
  strict ancestor has reached `L`.
* `sum_generation_toReal_le_mass` and `tendsto_sum_generation_toReal` give
  finite partial-sum bounds and convergence whenever full line mass is finite.
* `mass_eq_tsum_generation` identifies `W_L = ∑_n A_n`.
* `mass_generation` identifies generation-line mass with total generation weight.
* `mass_truncate` identifies the existing combinatorial cut exactly:
  `W_(L_n) = ∑_(k<n) A_k + U_n`, for every realized line.
* `truncatedMass_empty` recovers the ordinary generation density.
* `truncatedMass_zero` gives the deterministic normalization `S_0 = 1`.
* `truncatedMass bias L n` is the real mass
  `∑_(k<n) (generationMass bias L k).toReal + (unexitedMass bias L n).toReal`.

These read the original tree and reuse `addressWeight`, including its ancestral
eligibility guard; no auxiliary population process is defined. The decomposition
is that of J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*
(2004), §14, Lemma 14.3, pp. 578–579, DOI 10.1239/aap/1086957585.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory _root_.Finset
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S]

/-- Normalized ancestral mass on a line of the existing original state tree. -/
noncomputable def mass (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S) : ℝ≥0∞ :=
  ∑' u : List ι, if ((), u) ∈ L t then
    addressWeight bias u.length u.get (State.treeHistory u.length t) else 0

omit [MeasurableSpace S] in
/-- A ray with positive ancestral products gives positive mass at every line
it meets. No optionality, moment or normalization is involved. -/
theorem mass_ne_zero_of_meets_weightedRay (B : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S)
    (f : ℕ → ι)
    (hf : ∀ n, addressWeight B (Combinatorics.UlamHarris.lineagePrefix f n).length
      (Combinatorics.UlamHarris.lineagePrefix f n).get
      (State.treeHistory (Combinatorics.UlamHarris.lineagePrefix f n).length t) ≠ 0)
    (hhit : ∃ n, ((), Combinatorics.UlamHarris.lineagePrefix f n) ∈ L t) :
    mass B L t ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ := hhit
  intro hz
  have hle := le_tsum (fun u : List ι => if ((), u) ∈ L t then
    addressWeight B u.length u.get (State.treeHistory u.length t) else 0)
    (Combinatorics.UlamHarris.lineagePrefix f n)
  change _ ≤ mass B L t at hle
  rw [ite_eq_left hn, hz] at hle
  exact hf n (le_antisymm hle bot_le)

/-- The part of the line mass lying in a single generation. -/
noncomputable def generationMass (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (n : ℕ) (t : List ι → Option S) : ℝ≥0∞ :=
  ∑' z : Fin n → ι, if ((), List.ofFn z) ∈ L t then
    addressWeight bias n z (State.treeHistory n t) else 0

/-- Generation mass before any strict ancestor has reached the line. -/
noncomputable def unexitedMass (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (n : ℕ) (t : List ι → Option S) : ℝ≥0∞ := by
  classical
  exact ∑' z : Fin n → ι, @ite ℝ≥0∞
    (∀ k < n, ((), (List.ofFn z).take k) ∉ L t) (Classical.propDecidable _)
    (addressWeight bias n z (State.treeHistory n t)) 0

/-- Frozen masses before depth `n`, together with the still unexited generation. -/
noncomputable def truncatedMass (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (n : ℕ) (t : List ι → Option S) : ℝ :=
  ∑ k ∈ range n, (generationMass bias L k t).toReal +
    (unexitedMass bias L n t).toReal


/-- The line mass is measurable, independently of harmonicity or any law. -/
@[fun_prop] theorem measurable_mass [Countable ι] (bias : LocalBias S ι) (hD : MeasurableSet bias.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => bias.density s ξ i)))
    {L : (List ι → Option S) → Set (Unit × List ι)} (hL : ∀ u : List ι, MeasurableSet {t | ((), u) ∈ L t}) :
    Measurable (mass bias L) := by
  apply Measurable.tsum
  intro u
  exact ((measurable_addressWeight bias hD hr u.length u.get).comp
    (State.measurable_treeHistory u.length)).ite
      (hL u) measurable_const

/-- Measurability of the contribution from one generation requires only
measurable membership; neither a line nor a probability law is needed. -/
@[fun_prop] theorem measurable_generationMass [Countable ι]
    (B : LocalBias S ι) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : ∀ u : List ι, MeasurableSet {t | ((), u) ∈ L t}) (n : ℕ) :
    Measurable (generationMass B L n) := by
  apply Measurable.tsum
  intro z
  exact ((measurable_addressWeight B hD hr n z).comp
    (State.measurable_treeHistory n)).ite (hL _) measurable_const


omit [MeasurableSpace S] in
/-- Regroup the same node weights by their generations, using the native
list/finite-tuple equivalence rather than another population representation. -/
theorem mass_eq_tsum_generation (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S) :
    mass bias L t = ∑' n, generationMass bias L n t := by
  let f (p : Sigma (fun n : ℕ => Fin n → ι)) : ℝ≥0∞ :=
    if ((), List.ofFn p.2) ∈ L t then addressWeight bias p.1 p.2 (State.treeHistory p.1 t) else 0
  have he := (List.equivSigmaTuple (α := ι)).tsum_eq f
  have hs := tsum_sigma' f
  have hterm (u : List ι) : f (List.equivSigmaTuple u) =
      if ((), u) ∈ L t then
        addressWeight bias u.length u.get (State.treeHistory u.length t) else 0 := by
    change (if ((), List.ofFn u.get) ∈ L t then
      addressWeight bias u.length u.get (State.treeHistory u.length t) else 0) = _
    rw [List.ofFn_get]
  calc
    _ = ∑' u : List ι, f (List.equivSigmaTuple u) := tsum_congr fun u => (hterm u).symm
    _ = _ := he.trans hs

omit [MeasurableSpace S] in
/-- The total density of a single generation: the mass of the addresses of
generation `n` is `totalWeight` at that generation.

This is the single-generation case of `mass_eq_tsum_generation`. It is the
reindexing that converts a per-address endpoint bound for a generation-`n`
payoff into a bound by `totalWeight`, hence into an integrable quantity. -/
theorem mass_generation_eq_totalWeight (bias : LocalBias S ι) (n : ℕ)
    (t : List ι → Option S) :
    mass bias (fun _ => {p : Unit × List ι | p.2.length = n}) t =
      totalWeight bias n (State.treeHistory n t) := by
  rw [mass_eq_tsum_generation, tsum_eq_single n]
  · simp [generationMass, totalWeight]
  · intro m hm
    simp [generationMass, hm]

omit [MeasurableSpace S] in
/-- The same single-generation identity for the length-restricted address sum.
The generation test is phrased as `u.length = n` so that a payoff supported on
one generation can be compared with it directly. -/
theorem tsum_length_eq_totalWeight (bias : LocalBias S ι) (n : ℕ)
    (t : List ι → Option S) :
    (∑' u : List ι, if u.length = n then
        addressWeight bias u.length u.get (State.treeHistory u.length t) else 0) =
      totalWeight bias n (State.treeHistory n t) := by
  have h := mass_generation_eq_totalWeight bias n t
  simp only [mass] at h
  rw [← h]
  apply tsum_congr
  intro u
  by_cases hu : u.length = n
  · subst hu
    simp
  · simp [hu]

omit [MeasurableSpace S] in
/-- A payoff supported on one generation and dominated by that generation's
density is dominated by `totalWeight` after summing over all addresses.

This turns a per-address endpoint bound into a finite generation mass. -/
theorem tsum_le_mul_totalWeight (bias : LocalBias S ι) (n : ℕ)
    (t : List ι → Option S) (g : List ι → ℝ≥0∞) (D : ℝ≥0∞)
    (hg : ∀ u : List ι, g u ≤ D * (if u.length = n then
      addressWeight bias u.length u.get (State.treeHistory u.length t) else 0)) :
    (∑' u : List ι, g u) ≤ D * totalWeight bias n (State.treeHistory n t) := by
  calc (∑' u : List ι, g u)
      ≤ ∑' u : List ι, D * (if u.length = n then
          addressWeight bias u.length u.get (State.treeHistory u.length t) else 0) :=
        ENNReal.tsum_le_tsum hg
    _ = D * (∑' u : List ι, if u.length = n then
          addressWeight bias u.length u.get (State.treeHistory u.length t) else 0) :=
        ENNReal.tsum_mul_left
    _ = D * totalWeight bias n (State.treeHistory n t) := by
        rw [tsum_length_eq_totalWeight]

omit [MeasurableSpace S] in
/-- The frozen-mass decomposition is exactly the weight of the existing
combinatorial generation truncation, not a different cut construction. -/
theorem mass_truncate (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S)
    (hL : Combinatorics.UlamHarris.RootIndexed.IsLine (L t)) (n : ℕ) :
    mass bias (fun x => Combinatorics.UlamHarris.RootIndexed.Line.truncate (L x) n) t =
      ∑ k ∈ range n, generationMass bias L k t + unexitedMass bias L n t := by
  let L' := fun x => Combinatorics.UlamHarris.RootIndexed.Line.truncate (L x) n
  have hlo (k : ℕ) (hk : k < n) : generationMass bias L' k t =
      generationMass bias L k t := by
    unfold generationMass
    apply tsum_congr
    intro z
    have hm := Combinatorics.UlamHarris.RootIndexed.Line.mem_truncate_iff_of_lt hL
      (u := ((), List.ofFn z)) (by simpa only [List.length_ofFn] using hk)
    simp only [L', hm]
  have heq : generationMass bias L' n t = unexitedMass bias L n t := by
    unfold generationMass unexitedMass
    apply tsum_congr
    intro z
    have hm : ((), List.ofFn z) ∈ L' t ↔
        ∀ k < n, ((), (List.ofFn z).take k) ∉ L t := by
      dsimp only [L']
      rw [Combinatorics.UlamHarris.RootIndexed.Line.truncate,
        Combinatorics.UlamHarris.RootIndexed.Line.mem_firstEntrance_iff]
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.length_ofFn, or_true, true_and,
        not_or]
      constructor
      · intro hm k hk
        exact (hm k hk).1
      · intro hm k hk
        refine ⟨hm k hk, ?_⟩
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hk)]
        omega
    by_cases hc : ∀ k < n, ((), (List.ofFn z).take k) ∉ L t <;> simp [hm, hc]
  have hzero (k : ℕ) (hk : k ∉ range (n + 1)) : generationMass bias L' k t = 0 := by
    have hkn : n < k := by
      simp only [mem_range] at hk
      omega
    have hnot (z : Fin k → ι) : ((), List.ofFn z) ∉ L' t := by
      intro hz
      have hd := Combinatorics.UlamHarris.RootIndexed.Line.truncate_depth_le hz
      simp only [List.length_ofFn] at hd
      omega
    simp only [generationMass, hnot, ite_false, tsum_zero]
  rw [mass_eq_tsum_generation, tsum_eq_sum hzero, sum_range_succ, heq]
  congr 1
  exact sum_congr rfl fun k hk => hlo k (mem_range.mp hk)

omit [MeasurableSpace S] in
/-- Mass on the deterministic generation is the existing total generation
weight, with no normalization or branching-law assumption. -/
theorem mass_generation (B : LocalBias S ι) (n : ℕ) (t : List ι → Option S) :
    mass B (fun _ => {u : Unit × List ι | u.2.length = n}) t =
      totalWeight B n (State.treeHistory n t) := by
  rw [mass_eq_tsum_generation, tsum_eq_single n]
  · simp only [generationMass, List.length_ofFn, Set.mem_ofPred_eq, ↓reduceIte, totalWeight]
  · intro k hk
    simp only [generationMass, List.length_ofFn, Set.mem_ofPred_eq, hk, ite_false, tsum_zero]


omit [MeasurableSpace S] in
/-- Frozen line mass starts at the normalized root weight. -/
@[simp] theorem truncatedMass_zero (bias : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S) :
    truncatedMass bias L 0 t = 1 := by
  simp [truncatedMass, unexitedMass, addressWeight, tsum_fintype]


omit [MeasurableSpace S] in
/-- With no stopping boundary, the same construction is the generation mass. -/
@[simp] theorem truncatedMass_empty (bias : LocalBias S ι) (n : ℕ)
    (t : List ι → Option S) :
    truncatedMass bias (fun _ => ∅) n t = (totalWeight bias n (State.treeHistory n t)).toReal := by
  simp [truncatedMass, generationMass, unexitedMass, totalWeight]

omit [MeasurableSpace S] in
/-- The frozen contribution below a finite generation never exceeds finite
full line mass. No antichain, normalization or probability hypothesis is used. -/
theorem sum_generation_toReal_le_mass (B : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S)
    (hfinite : mass B L t ≠ ∞) (n : ℕ) :
    (∑ k ∈ range n, (generationMass B L k t).toReal) ≤ (mass B L t).toReal := by
  have hf k : generationMass B L k t ≠ ∞ :=
    ne_top_of_le_ne_top hfinite (by rw [mass_eq_tsum_generation]; exact le_tsum (fun j => generationMass B L j t) k)
  rw [← ENNReal.toReal_sum (fun k _ => hf k)]
  apply ENNReal.toReal_mono hfinite
  rw [mass_eq_tsum_generation]
  exact sum_le_tsum _

omit [MeasurableSpace S] in
/-- Summing finite-generation contributions recovers every finite line mass,
independently of a probability law or optionality. -/
theorem tendsto_sum_generation_toReal (B : LocalBias S ι)
    (L : (List ι → Option S) → Set (Unit × List ι)) (t : List ι → Option S)
    (hfinite : mass B L t ≠ ∞) :
    Filter.Tendsto (fun n => ∑ k ∈ range n, (generationMass B L k t).toReal)
      Filter.atTop (nhds (mass B L t).toReal) := by
  have hs : (∑' k, generationMass B L k t) ≠ ∞ := by
    rwa [← mass_eq_tsum_generation]
  have hf k := ne_top_of_tsum_ne_top hs k
  have ht := (ENNReal.hasSum_toReal hs).tendsto_sum_nat
  rwa [← ENNReal.tsum_toReal_eq hf, ← mass_eq_tsum_generation] at ht


omit [MeasurableSpace S] in
/-- Strictly unexited generation mass consists of members on the line itself
and members with no ancestor on the line, including themselves. The second
term is the convention used in Kyprianou (2000), Definition 3, pp. 409–410. -/
theorem unexitedMass_eq_generationMass_add_avoiding
    (B : LocalBias S ι) (L : (List ι → Option S) → Set (Unit × List ι))
    (t : List ι → Option S) (hL : Combinatorics.UlamHarris.RootIndexed.IsLine (L t)) (n : ℕ) :
    unexitedMass B L n t = generationMass B L n t +
      generationMass B (fun t => (Combinatorics.UlamHarris.RootIndexed.Line.descendantClosure
        (L t))ᶜ) n t := by
  classical
  unfold unexitedMass generationMass
  rw [← tsum_add]
  apply tsum_congr
  intro z
  have hlen : (List.ofFn z).length = n := List.length_ofFn
  have hmem : ((), List.ofFn z) ∈ L t →
      ∀ k < n, ((), (List.ofFn z).take k) ∉ L t := by
    intro hz k hk hkm
    have he := hL.eq hkm hz ⟨rfl, List.take_prefix k _⟩
    have hd := congrArg (fun u : Unit × List ι => u.2.length) he
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hk.le] at hd
    omega
  have hdesc : ((), List.ofFn z) ∈
      Combinatorics.UlamHarris.RootIndexed.Line.descendantClosure (L t) ↔
      ∃ k ≤ n, ((), (List.ofFn z).take k) ∈ L t := by
    simpa only [Combinatorics.UlamHarris.RootIndexed.Line.precedes_iff_subset_descendantClosure,
      Set.singleton_subset_iff, Set.mem_singleton_iff, forall_eq, List.length_ofFn] using
      (Combinatorics.UlamHarris.RootIndexed.Line.precedes_iff_prefix
        (L := L t) (M := {((), List.ofFn z)}))
  have htake : (List.ofFn z).take n = List.ofFn z := by
    simpa only [List.length_ofFn] using (List.take_length (l := List.ofFn z))
  by_cases hb : ∀ k < n, ((), (List.ofFn z).take k) ∉ L t
  · by_cases hm : ((), List.ofFn z) ∈ L t
    · have hd := hdesc.mpr ⟨n, le_rfl, by simpa only [htake] using hm⟩
      simp only [hm, hd, Set.mem_compl_iff, not_true_eq_false, ite_true, ite_false, add_zero]
      exact ite_eq_left hb
    · have hd : ((), List.ofFn z) ∉
          Combinatorics.UlamHarris.RootIndexed.Line.descendantClosure (L t) := by
        rintro hd
        obtain ⟨k, hk, hkm⟩ := hdesc.mp hd
        rcases hk.lt_or_eq with hk | rfl
        · exact hb k hk hkm
        · exact hm (by simpa only [htake] using hkm)
      simp only [hm, hd, Set.mem_compl_iff, not_false_eq_true, ite_true, ite_false, zero_add]
      exact ite_eq_left hb
  · have hm : ((), List.ofFn z) ∉ L t := fun h => hb (hmem h)
    have hd : ((), List.ofFn z) ∈
        Combinatorics.UlamHarris.RootIndexed.Line.descendantClosure (L t) := by
      have hex := hb
      push Not at hex
      obtain ⟨k, hk, hkm⟩ := hex
      exact hdesc.mpr ⟨k, hk.le, hkm⟩
    simp only [hb, hm, hd, Set.mem_compl_iff, not_true_eq_false, ite_false, zero_add]


end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
