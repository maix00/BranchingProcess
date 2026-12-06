/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedCorridor
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.StableLower

namespace BranchProc

/-!
# Marked corridor probability from the Mogul'skiĭ partition rate

## Public declarations

- `blockCoordinates_preimage_shiftedCorridor` identifies the shifted corridor event
  `shiftedCorridor p n z …` with the existing marked moving-corridor event
  `movingCorridorEndpointEvent (fun k => Icc (corridorLower (p+k)) (corridorUpper (p+k)))`.
  The restart index `p` is the clock offset of the moving event, so the
  identification is exact and not a second corridor framework.
- `measure_pi_shiftedCorridor_eq_iidSequenceLaw_moving` transfers it to the product
  measure and the IID sequence law.
- `exists_shiftedCorridorProbability_ge_of_partition` turns the existing stable marked
  finite-partition lower bound into a uniform-in-`z` lower bound for each
  individual shifted corridor event. This is the lower bound `s` for
  `markedCorridorProbability_ge`; no common intersection over shifts is
  used.
- `markedCorridorProbability_ge_floor_of_partition` combines that bound with
  the restart probability estimate, giving the actual marked corridor
  lower bound at the restart.

This is the marked Mogul'skiĭ small-deviation lower estimate used in the proof
of B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 3.4, p.10, following the enriched estimate of
Lemma 2.6, pp.6–7. The exposed hypotheses are the reference's: the
spatial scale diverges, the clock is small compared with every block
(`κ(aₙ)/Hₙ→0`, the `aₙ=o(n)`-type condition), and the marked cutoff tail
vanishes after clock normalization (`κ(aₙ)·ν(ξ>thresholdₙ)→0`, the reference's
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
private theorem blockPartialSum_blockCoordinates {m : ℕ} (ω : ℕ → ℝ × ℝ) {j : ℕ} (hj : j ≤ m) :
    blockPartialSum (Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 m ω) j =
      AdditivePath.displacement j (fun i => (ω i).1) := by
  unfold blockPartialSum AdditivePath.displacement Combinatorics.Sequence.blockCoordinates
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
  simp [hi']

/-- The shifted corridor event is the existing marked moving-corridor event with
clock offset `p` and the same mark threshold. -/
theorem blockCoordinates_preimage_shiftedCorridor (p n : ℕ) (z terminalLower siblingCutoff : ℝ)
    (corridorLower corridorUpper : ℕ → ℝ) :
    Combinatorics.Sequence.blockCoordinates (E := ℝ × ℝ) 0 (n - p) ⁻¹'
        shiftedCorridor p n z terminalLower siblingCutoff corridorLower corridorUpper =
      movingCorridorEndpointEvent
        (fun k => Set.Icc (corridorLower (p + k)) (corridorUpper (p + k)))
        0 siblingCutoff 0 (n - p) z (Set.Ici terminalLower) := by
  ext ω
  simp only [Set.mem_preimage, shiftedCorridor, movingCorridorEndpointEvent, Set.mem_ofPred_eq,
    Set.mem_Ici, sub_zero, zero_add]
  constructor
  · rintro ⟨hc, hm, ht⟩
    exact ⟨⟨fun j hj => by
        have h := hc ⟨j, hj⟩
        rwa [blockPartialSum_blockCoordinates ω (Nat.succ_le_of_lt hj)] at h,
      fun j hj => by
        simpa [Combinatorics.Sequence.blockCoordinates] using hm ⟨j, hj⟩⟩,
      by rwa [blockPartialSum_blockCoordinates ω le_rfl] at ht⟩
  · rintro ⟨⟨hc, hm⟩, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [blockPartialSum_blockCoordinates ω (Nat.succ_le_of_lt j.isLt)]
      exact hc j.val j.isLt
    · intro j
      simpa [Combinatorics.Sequence.blockCoordinates] using hm j.val j.isLt
    · rw [blockPartialSum_blockCoordinates ω le_rfl]
      exact ht

/-- The product measure of the shifted corridor event equals the IID law of the
existing marked moving-corridor event. -/
theorem measure_pi_shiftedCorridor_eq_iidSequenceLaw_moving
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (p n : ℕ) (z terminalLower siblingCutoff : ℝ) (corridorLower corridorUpper : ℕ → ℝ) :
    (Measure.pi (fun _ : Fin (n - p) => ν))
        (shiftedCorridor p n z terminalLower siblingCutoff corridorLower corridorUpper) =
      iidSequenceLaw ν (movingCorridorEndpointEvent
        (fun k => Set.Icc (corridorLower (p + k)) (corridorUpper (p + k)))
        0 siblingCutoff 0 (n - p) z (Set.Ici terminalLower)) := by
  rw [← iidSequenceLaw_measure_blockCoordinates_preimage_eq_pi ν 0 (n - p) _
    (measurableSet_shiftedCorridor p n z terminalLower siblingCutoff corridorLower corridorUpper),
    blockCoordinates_preimage_shiftedCorridor]

/-- The existing stable marked finite-partition lower bound supplies a uniform
lower bound for **each individual** shifted corridor event. The restart index is
`p n`, the corridor is the moving corridor and the mark threshold is
`siblingCutoff n`; the conclusion is precisely the hypothesis `hs` of
`markedCorridorProbability_ge`, obtained from an already proved
lower-rate theorem rather than assumed. -/
theorem exists_shiftedCorridorProbability_ge_of_partition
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
            (terminalLower siblingCutoff scale : ℕ → ℝ) (length : ℕ → ℕ → ℕ),
          Tendsto scale atTop atTop →
          (∀ j < m, ∀ᶠ n in atTop, 0 < length n j) →
          (∀ j < m, Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
            (length n j : ℝ)) atTop (𝓝 0)) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | siblingCutoff n < z.2}) atTop (𝓝 0) →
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
                  (shiftedCorridor (p n) n z (terminalLower n) (siblingCutoff n)
                    (corridorLower n) (corridorUpper n)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hpart⟩ :=
    exists_partitionLowerBound_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro m cellLower cellUpper center radius rate hcores hrates p corridorLower corridorUpper
    terminalLower siblingCutoff scale length hscale hpositive hsmall htail hlen hcell htarget
  have hmain := hpart m cellLower cellUpper center radius rate hcores hrates scale siblingCutoff length
    (fun n k => Set.Icc (corridorLower n (p n + k)) (corridorUpper n (p n + k)))
    (fun _ _ => measurableSet_Icc) hscale hpositive hsmall htail hcell
  filter_upwards [hmain, hlen, htarget] with n hn hln htg
  intro z hz
  rw [hln] at hn
  rw [measure_pi_shiftedCorridor_eq_iidSequenceLaw_moving ν (p n) n z (terminalLower n) (siblingCutoff n)
    (corridorLower n) (corridorUpper n)]
  refine (hn z hz).trans (measure_mono ?_)
  intro ω hω
  exact ⟨hω.1, htg.trans hω.2.1⟩

/-- The actual marked corridor lower bound at the restart
`p = ⌊ε aₙ⌋`, with the uniform tail bound supplied by the existing marked
finite-partition rate. This combines `exists_shiftedCorridorProbability_ge_of_partition`
with `markedCorridorProbability_ge`; the common-prefix mass and the
per-restart tail factor are both retained. -/
theorem markedCorridorProbability_ge_floor_of_partition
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
            (terminalLower siblingCutoff scale : ℕ → ℝ) (length : ℕ → ℕ → ℕ)
            (a x y stepCutoff ε : ℝ),
          Tendsto scale atTop atTop →
          (∀ j < m, ∀ᶠ n in atTop, 0 < length n j) →
          (∀ j < m, Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
            (length n j : ℝ)) atTop (𝓝 0)) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | siblingCutoff n < z.2}) atTop (𝓝 0) →
          (∀ᶠ n in atTop, blockStart (length n) m = n - Nat.floor (ε * scale n)) →
          (∀ᶠ n in atTop, ∀ j < m, ∀ i < length n j,
            Set.Icc (cellLower j * scale n) (cellUpper j * scale n) ⊆
              Set.Icc (corridorLower n (Nat.floor (ε * scale n) + (blockStart (length n) j + (i + 1))))
                (corridorUpper n (Nat.floor (ε * scale n) + (blockStart (length n) j + (i + 1))))) →
          (∀ᶠ n in atTop, terminalLower n ≤ (center m - radius m) * scale n) →
          (∀ᶠ n in atTop, Nat.floor (ε * scale n) ≤ n) →
          (∀ᶠ n in atTop, stepCutoff ≤ siblingCutoff n) →
          (∀ᶠ n in atTop, ∀ k ≤ Nat.floor (ε * scale n),
            Set.Icc (a + k * x) (a + k * y) ⊆
              Set.Icc (corridorLower n k) (corridorUpper n k)) →
          (∀ᶠ n in atTop, Set.Icc (a + (Nat.floor (ε * scale n) : ℝ) * x)
            (a + (Nat.floor (ε * scale n) : ℝ) * y) ⊆
              Set.Icc ((center 0 - radius 0) * scale n) ((center 0 + radius 0) * scale n)) →
          ∀ᶠ n in atTop,
            (ν (oneStepWindow x y stepCutoff)) ^ (Nat.floor (ε * scale n)) *
              ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
                rate j * (length n j : ℝ) /
                  stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (markedCorridorEvent n a (siblingCutoff n) (terminalLower n)
                (corridorLower n) (corridorUpper n)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hsupply⟩ :=
    exists_shiftedCorridorProbability_ge_of_partition ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro m cellLower cellUpper center radius rate hcores hrates corridorLower corridorUpper
    terminalLower siblingCutoff scale length a x y stepCutoff ε
    hscale hpositive hsmall htail hlen hcell htarget hp hmark hprefix hrange
  have hsupply' := hsupply m cellLower cellUpper center radius rate hcores hrates
    (fun n => Nat.floor (ε * scale n)) corridorLower corridorUpper terminalLower siblingCutoff scale
    length hscale hpositive hsmall htail hlen hcell htarget
  filter_upwards [hsupply', hp, hmark, hrange, hprefix] with n hs hn hmn hrn hpf
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
    rate j * (length n j : ℝ) / stableScaleTime α (ν.map Prod.fst) (scale n)))
  have hs' : ∀ z ∈ Set.Icc ((center 0 - radius 0) * scale n)
      ((center 0 + radius 0) * scale n),
      s ≤ (Measure.pi (fun _ : Fin (n - Nat.floor (ε * scale n)) => ν))
        (shiftedCorridor (Nat.floor (ε * scale n)) n z (terminalLower n) (siblingCutoff n)
          (corridorLower n) (corridorUpper n)) := hs
  exact markedCorridorProbability_ge ν hmn (p := Nat.floor (ε * scale n)) hn
    (corridorLower n) (corridorUpper n) hpf hrn s hs'

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end
