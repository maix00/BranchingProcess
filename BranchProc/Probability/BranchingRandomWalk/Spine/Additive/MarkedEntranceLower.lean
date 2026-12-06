/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedEntrance
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.StableLower

namespace BranchProc

/-!
# The marked Mogul'skiĭ supply for the floor-restart entrance estimate

## Public declarations

- `blockCoordinates_preimage_tailEntrance` identifies the shifted tail event
  `tailEntrance p n z …` with the existing marked moving-corridor event
  `movingCorridorEndpointEvent (fun k => Icc (corridorLower (p+k)) (corridorUpper (p+k)))`.
  The restart index `p` is the clock offset of the moving event, so the
  identification is exact and not a second corridor framework.
- `measure_pi_tailEntrance_eq_iidSequenceLaw_moving` transfers it to the product
  measure and the IID sequence law.
- `exists_tailEntranceLower_of_partition` turns the existing stable marked
  finite-partition lower bound into a uniform-in-`z` lower bound for each
  individual shifted tail event. This is the supply `s` of
  `markedEntranceProbability_ge_floor`; no common intersection over shifts is
  used.
- `markedEntranceProbability_ge_floor_of_partition` composes that supply with
  the floor-restart probability estimate, giving the actual marked entrance
  lower bound at the source restart.

This is the marked Mogul'skiĭ small-deviation lower estimate used in the proof
of B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 3.4, p.10, following the enriched estimate of
Lemma 2.6, pp.6–7. The hypotheses exposed here are exactly the source's: the
spatial scale diverges, the clock is small compared with every block
(`κ(aₙ)/Hₙ→0`, the `aₙ=o(n)`-type condition), and the marked cutoff tail
vanishes after clock normalization (`κ(aₙ)·ν(ξ>thresholdₙ)→0`, the source's
`aₙ^α/L*(aₙ)·P(ξ₁≥n)→0`). The geometric cell containment is deterministic and
kept explicit.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.BranchProc.Combinatorics.Sequence
open _root_.Filter
open scoped _root_.ENNReal _root_.BigOperators _root_.Topology

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive

/-- The zero-extended block sum of the first block coordinates is the plain
partial sum of the original sequence, as long as the block is long enough. -/
private theorem blockFirstSum_blockCoordinates {m : ℕ} (ω : ℕ → ℝ × ℝ) {j : ℕ} (hj : j ≤ m) :
    blockFirstSum (Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 m ω) j =
      AdditivePath.displacement j (fun i => (ω i).1) := by
  unfold blockFirstSum AdditivePath.displacement Combinatorics.Sequence.blockCoordinates
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
  simp [hi']

/-- The shifted tail event is the existing marked moving-corridor event with
clock offset `p` and the same mark threshold. -/
theorem blockCoordinates_preimage_tailEntrance (p n : ℕ) (z terminalLower budget : ℝ)
    (corridorLower corridorUpper : ℕ → ℝ) :
    Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 (n - p) ⁻¹'
        tailEntrance p n z terminalLower budget corridorLower corridorUpper =
      movingCorridorEndpointEvent
        (fun k => Set.Icc (corridorLower (p + k)) (corridorUpper (p + k)))
        0 budget 0 (n - p) z (Set.Ici terminalLower) := by
  ext ω
  simp only [Set.mem_preimage, tailEntrance, movingCorridorEndpointEvent, Set.mem_ofPred_eq,
    Set.mem_Ici, sub_zero, zero_add]
  constructor
  · rintro ⟨hc, hm, ht⟩
    exact ⟨⟨fun j hj => by
        have h := hc ⟨j, hj⟩
        rwa [blockFirstSum_blockCoordinates ω (Nat.succ_le_of_lt hj)] at h,
      fun j hj => by
        simpa [Combinatorics.Sequence.blockCoordinates] using hm ⟨j, hj⟩⟩,
      by rwa [blockFirstSum_blockCoordinates ω le_rfl] at ht⟩
  · rintro ⟨⟨hc, hm⟩, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [blockFirstSum_blockCoordinates ω (Nat.succ_le_of_lt j.isLt)]
      exact hc j.val j.isLt
    · intro j
      simpa [Combinatorics.Sequence.blockCoordinates] using hm j.val j.isLt
    · rw [blockFirstSum_blockCoordinates ω le_rfl]
      exact ht

/-- The product measure of the shifted tail event equals the IID law of the
existing marked moving-corridor event. -/
theorem measure_pi_tailEntrance_eq_iidSequenceLaw_moving
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (p n : ℕ) (z terminalLower budget : ℝ) (corridorLower corridorUpper : ℕ → ℝ) :
    (Measure.pi (fun _ : Fin (n - p) => ν))
        (tailEntrance p n z terminalLower budget corridorLower corridorUpper) =
      iidSequenceLaw ν (movingCorridorEndpointEvent
        (fun k => Set.Icc (corridorLower (p + k)) (corridorUpper (p + k)))
        0 budget 0 (n - p) z (Set.Ici terminalLower)) := by
  rw [← iidSequenceLaw_measure_blockCoordinates_preimage_eq_pi ν 0 (n - p) _
    (measurableSet_tailEntrance p n z terminalLower budget corridorLower corridorUpper),
    blockCoordinates_preimage_tailEntrance]

/-- The existing stable marked finite-partition lower bound supplies a uniform
lower bound for **each individual** shifted tail event. The restart index is
`p n`, the corridor is the source moving corridor and the mark threshold is
`budget n`; the conclusion is precisely the hypothesis `hs` of
`markedEntranceProbability_ge_floor`, obtained from an already proved
lower-rate theorem rather than assumed. -/
theorem exists_tailEntranceLower_of_partition
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (m : ℕ) (cellLower cellUpper center radius rate : ℕ → ℝ),
          (∀ j < m, 0 ≤ radius j ∧ 0 < radius (j + 1) ∧
            cellLower j < center j - radius j ∧ center j + radius j < cellUpper j ∧
            cellLower j < center (j + 1) ∧ center (j + 1) < cellUpper j) →
          (∀ j < m, rate j < d * (C / (((cellUpper j - cellLower j) / 2) ^ α))) →
          ∀ (p : ℕ → ℕ) (corridorLower corridorUpper : ℕ → ℕ → ℝ)
            (terminalLower budget scale : ℕ → ℝ) (length : ℕ → ℕ → ℕ),
          Tendsto scale atTop atTop →
          (∀ j < m, ∀ᶠ n in atTop, 0 < length n j) →
          (∀ j < m, Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
            (length n j : ℝ)) atTop (𝓝 0)) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | budget n < z.2}) atTop (𝓝 0) →
          (∀ᶠ n in atTop, blockStart (length n) m = n - p n) →
          (∀ᶠ n in atTop, ∀ j < m, ∀ i < length n j,
            Set.Icc (cellLower j * scale n) (cellUpper j * scale n) ⊆
              Set.Icc (corridorLower n (p n + (blockStart (length n) j + (i + 1))))
                (corridorUpper n (p n + (blockStart (length n) j + (i + 1))))) →
          (∀ᶠ n in atTop, terminalLower n ≤ (center m - radius m) * scale n) →
          ∀ᶠ n in atTop,
            ∀ z ∈ Set.Icc ((center 0 - radius 0) * scale n)
              ((center 0 + radius 0) * scale n),
              ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
                rate j * (length n j : ℝ) /
                  stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
                (Measure.pi (fun _ : Fin (n - p n) => ν))
                  (tailEntrance (p n) n z (terminalLower n) (budget n)
                    (corridorLower n) (corridorUpper n)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hpart⟩ :=
    exists_partitionLowerBound_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro m cellLower cellUpper center radius rate hcores hrates p corridorLower corridorUpper
    terminalLower budget scale length hscale hpositive hsmall htail hlen hcell htarget
  have hmain := hpart m cellLower cellUpper center radius rate hcores hrates scale budget length
    (fun n k => Set.Icc (corridorLower n (p n + k)) (corridorUpper n (p n + k)))
    (fun _ _ => measurableSet_Icc) hscale hpositive hsmall htail hcell
  filter_upwards [hmain, hlen, htarget] with n hn hln htg
  intro z hz
  rw [hln] at hn
  rw [measure_pi_tailEntrance_eq_iidSequenceLaw_moving ν (p n) n z (terminalLower n) (budget n)
    (corridorLower n) (corridorUpper n)]
  refine (hn z hz).trans (measure_mono ?_)
  intro ω hω
  exact ⟨hω.1, htg.trans hω.2.1⟩

/-- The actual marked entrance lower bound at the source restart
`p = ⌊ε aₙ⌋`, with the uniform tail bound supplied by the existing marked
finite-partition rate. This composes `exists_tailEntranceLower_of_partition`
with `markedEntranceProbability_ge_floor`; the common-prefix mass and the
per-restart tail factor are both retained. -/
theorem markedEntranceProbability_ge_floor_of_partition
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (m : ℕ) (cellLower cellUpper center radius rate : ℕ → ℝ),
          (∀ j < m, 0 ≤ radius j ∧ 0 < radius (j + 1) ∧
            cellLower j < center j - radius j ∧ center j + radius j < cellUpper j ∧
            cellLower j < center (j + 1) ∧ center (j + 1) < cellUpper j) →
          (∀ j < m, rate j < d * (C / (((cellUpper j - cellLower j) / 2) ^ α))) →
          ∀ (corridorLower corridorUpper : ℕ → ℕ → ℝ)
            (terminalLower budget scale : ℕ → ℝ) (length : ℕ → ℕ → ℕ)
            (a x y markBound ε : ℝ),
          Tendsto scale atTop atTop →
          (∀ j < m, ∀ᶠ n in atTop, 0 < length n j) →
          (∀ j < m, Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
            (length n j : ℝ)) atTop (𝓝 0)) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | budget n < z.2}) atTop (𝓝 0) →
          (∀ᶠ n in atTop, blockStart (length n) m = n - Nat.floor (ε * scale n)) →
          (∀ᶠ n in atTop, ∀ j < m, ∀ i < length n j,
            Set.Icc (cellLower j * scale n) (cellUpper j * scale n) ⊆
              Set.Icc (corridorLower n (Nat.floor (ε * scale n) + (blockStart (length n) j + (i + 1))))
                (corridorUpper n (Nat.floor (ε * scale n) + (blockStart (length n) j + (i + 1))))) →
          (∀ᶠ n in atTop, terminalLower n ≤ (center m - radius m) * scale n) →
          (∀ᶠ n in atTop, Nat.floor (ε * scale n) ≤ n) →
          (∀ᶠ n in atTop, markBound ≤ budget n) →
          (∀ᶠ n in atTop, ∀ k ≤ Nat.floor (ε * scale n),
            Set.Icc (a + k * x) (a + k * y) ⊆
              Set.Icc (corridorLower n k) (corridorUpper n k)) →
          (∀ᶠ n in atTop, Set.Icc (a + (Nat.floor (ε * scale n) : ℝ) * x)
            (a + (Nat.floor (ε * scale n) : ℝ) * y) ⊆
              Set.Icc ((center 0 - radius 0) * scale n) ((center 0 + radius 0) * scale n)) →
          ∀ᶠ n in atTop,
            (ν (prefixBox x y markBound)) ^ (Nat.floor (ε * scale n)) *
              ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
                rate j * (length n j : ℝ) /
                  stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (sourceMarkedEntrance n a (budget n) (terminalLower n)
                (corridorLower n) (corridorUpper n)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hsupply⟩ :=
    exists_tailEntranceLower_of_partition ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro m cellLower cellUpper center radius rate hcores hrates corridorLower corridorUpper
    terminalLower budget scale length a x y markBound ε
    hscale hpositive hsmall htail hlen hcell htarget hp hmark hprefix hrange
  have hsupply' := hsupply m cellLower cellUpper center radius rate hcores hrates
    (fun n => Nat.floor (ε * scale n)) corridorLower corridorUpper terminalLower budget scale
    length hscale hpositive hsmall htail hlen hcell htarget
  filter_upwards [hsupply', hp, hmark, hrange, hprefix] with n hs hn hmn hrn hpf
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
    rate j * (length n j : ℝ) / stableScaleTime α (ν.map Prod.fst) (scale n)))
  have hs' : ∀ z ∈ Set.Icc ((center 0 - radius 0) * scale n)
      ((center 0 + radius 0) * scale n),
      s ≤ (Measure.pi (fun _ : Fin (n - Nat.floor (ε * scale n)) => ν))
        (tailEntrance (Nat.floor (ε * scale n)) n z (terminalLower n) (budget n)
          (corridorLower n) (corridorUpper n)) := hs
  exact markedEntranceProbability_ge_floor ν hmn scale ε hn (corridorLower n) (corridorUpper n)
    hpf hrn s hs'

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end
