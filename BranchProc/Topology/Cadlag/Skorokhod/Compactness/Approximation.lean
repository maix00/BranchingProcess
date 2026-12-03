/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Compactness.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Compactness.StepPath
import BranchProc.Topology.Cadlag.Skorokhod.Compactness.MovingPartition

namespace BranchProc

/-!
# Step approximations and total boundedness in $J_1$

Write `OscillationBoundedOnPartition P f b` for the condition
$\forall s,t\ne1, P.index(s)=P.index(t)\implies
\operatorname{dist}(f(s),f(t))\le b$.

## Public declarations

The declarations are in namespace `Skorokhod`.

- `BranchProc.Skorokhod.totallyBounded_of_uniform_admitsOscillationPartition`: if there
  is a compact $C$ such that $\forall f\in K,\forall t, f(t)\in C$, and
  $\forall\varepsilon>0,\exists\delta>0,\forall f\in K,\exists P,b$ with
  $\delta<\operatorname{mesh}(P)$, $b<\varepsilon$, and
  `OscillationBoundedOnPartition P f b`, then $K$ is totally bounded.
- `BranchProc.Skorokhod.isCompact_iff_isComplete_rangeBounded_uniformAdmitsOscillationPartition`:
  for real-valued paths,
  $\operatorname{IsCompact}(K)\Longleftrightarrow
  \operatorname{IsComplete}(K)\land
  (\exists R\ge0,\forall f\in K,\forall t,|f(t)|\le R)\land
  (\forall\varepsilon>0,\exists\delta>0,\forall f\in K,\exists P,b,
  \delta<\operatorname{mesh}(P)\land b<\varepsilon\land
  \operatorname{OscillationBoundedOnPartition}(P,f,b))$.
- `isCompact_closure_iff_isComplete_closure_rangeBounded_uniformAdmitsOscillationPartition`:
  $\operatorname{IsCompact}(\overline K)\Longleftrightarrow
  \operatorname{IsComplete}(\overline K)\land
  (\exists R\ge0,\forall f\in K,\forall t,|f(t)|\le R)\land
  (\forall\varepsilon>0,\exists\delta>0,\forall f\in K,\exists P,b,
  \delta<\operatorname{mesh}(P)\land b<\varepsilon\land
  \operatorname{OscillationBoundedOnPartition}(P,f,b))$.

The partition criterion is the finite-partition form of the compactness
criterion in Patrick Billingsley, *Convergence of Probability Measures*,
1st ed., Wiley, 1968, Chapter 3, §14, Theorem 14.3, p. 116
([scan](https://ru.djvu.online/file/vaaIHv9IWlVeK)). Billingsley's modulus
$w'_f(\delta)$ is expressed here through a partition whose mesh exceeds
$\delta$ and whose within-cell oscillation is below the tolerance.

Uniform oscillation partitions approximate paths by step paths. When the
number of cells and value range are uniformly controlled, these approximants
lie in a compact family. The completeness hypothesis is stated for the
relevant path family in its induced $J_1$ metric.
-/


@[expose] public section

namespace Skorokhod

/-- A family of càdlàg paths whose ranges lie in a common compact set and
which have uniformly fine oscillation partitions is totally bounded in the
`J₁` metric.

The proof approximates each path by a step path. A common positive cell gap
bounds the number of cells, so at each accuracy all approximants lie in a
finite union of compact moving-partition step-path families. -/
theorem totallyBounded_of_uniform_admitsOscillationPartition
    {E : Type*} [MetricSpace E] {K : Set (CadlagPath unitInterval E)}
    (hrange : ∃ range : Set E, IsCompact range ∧
      ∀ path ∈ K, ∀ t, path t ∈ range)
    (hpartitions : ∀ tolerance > 0, ∃ gap > 0, ∀ path ∈ K,
      ∃ partition : OscillationPartition, gap < partition.mesh ∧
        ∃ oscillation < tolerance,
          OscillationBoundedOnPartition partition path oscillation) :
    TotallyBounded K := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨rangeSet, hrangeCompact, hrange⟩ := hrange
  let radius := ε / 3
  have hradius : 0 < radius := by dsimp [radius]; linarith
  obtain ⟨gap, hgap, hpartitions⟩ := hpartitions radius hradius
  let maxCells := ⌊1 / gap⌋₊
  let approximants := compactRangeMovingPartitionStepPathFamily
    gap rangeSet hgap maxCells
  have hcompact : IsCompact approximants := by
    exact isCompact_compactRangeMovingPartitionStepPathFamily gap rangeSet
      hrangeCompact hgap maxCells
  have htotallyBounded : TotallyBounded approximants := hcompact.totallyBounded
  obtain ⟨centers, hcentersFinite, hcover⟩ :=
    (Metric.totallyBounded_iff.mp htotallyBounded) radius hradius
  refine ⟨centers, hcentersFinite, ?_⟩
  intro path hpath
  obtain ⟨partition, hmesh, oscillation, hoscillation, hosc⟩ :=
    hpartitions path hpath
  have hsizeGap : (partition.size : ℝ) * gap ≤ 1 := by
    calc
      (partition.size : ℝ) * gap ≤ partition.size * partition.mesh :=
        mul_le_mul_of_nonneg_left (le_of_lt hmesh) (Nat.cast_nonneg _)
      _ ≤ 1 := partition.size_mul_mesh_le_one
  have hsizeDiv : (partition.size : ℝ) ≤ 1 / gap :=
    (le_div_iff₀ hgap).2 hsizeGap
  have hsize : partition.size ≤ maxCells := by
    dsimp [maxCells]
    exact Nat.le_floor hsizeDiv
  have happ : partition.stepApproximation path ∈ approximants := by
    exact partition.stepApproximation_mem_compactRangeMovingPartitionStepPathFamily
      path rangeSet hgap hmesh (hrange path hpath) hsize
  have hoscNonneg : 0 ≤ oscillation := by
    have hself := hosc ⊥ ⊥ (ne_of_lt bot_lt_top) (ne_of_lt bot_lt_top) rfl
    simpa using hself
  have hstepDist : dist path (partition.stepApproximation path) ≤ oscillation := by
    calc
      dist path (partition.stepApproximation path) =
          (j1EDist path (partition.stepApproximation path)).toReal := by
        rw [dist_edist, edist_cadlagPath_eq_j1EDist]
      _ ≤ (ENNReal.ofReal oscillation).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (partition.j1EDist_stepApproximation_le path hosc)
      _ = oscillation := ENNReal.toReal_ofReal hoscNonneg
  rcases Set.mem_iUnion.mp (hcover happ) with ⟨center, hcenterCover⟩
  rcases Set.mem_iUnion.mp hcenterCover with ⟨hcenter, hcenterBall⟩
  have hcenterDist : dist (partition.stepApproximation path) center < radius :=
    Metric.mem_ball.mp hcenterBall
  refine Set.mem_iUnion.mpr ⟨center, Set.mem_iUnion.mpr ⟨hcenter, ?_⟩⟩
  rw [Metric.mem_ball]
  calc
    dist path center ≤ dist path (partition.stepApproximation path) +
        dist (partition.stepApproximation path) center := dist_triangle _ _ _
    _ < radius + radius :=
      add_lt_add_of_le_of_lt (hstepDist.trans hoscillation.le) hcenterDist
    _ < ε := by dsimp [radius]; linarith

/-- Compactness of a càdlàg path family is characterized by completeness,
uniform range boundedness, and uniform small-oscillation partitions with a
positive common gap at each tolerance.

Completeness is a property of the path family in its inherited `J₁` metric.
This is the compact-family form of the finite-partition criterion in Patrick
Billingsley, *Convergence of Probability Measures*, 1st ed., Wiley, 1968,
Chapter 3, §14, Theorem 14.3, p. 116
([scan](https://ru.djvu.online/file/vaaIHv9IWlVeK)); the partition condition
expresses his modulus $w'_f(\delta)$ through a common positive cell gap. -/
theorem isCompact_iff_isComplete_rangeBounded_uniformAdmitsOscillationPartition
    {K : Set (CadlagPath unitInterval ℝ)} :
    IsCompact K ↔
      IsComplete K ∧
        ((∃ bound : ℝ, 0 ≤ bound ∧ ∀ path ∈ K, ∀ t, |path t| ≤ bound) ∧
          ∀ tolerance > 0, ∃ gap > 0, ∀ path ∈ K,
            ∃ partition : OscillationPartition, gap < partition.mesh ∧
              ∃ oscillation < tolerance,
                OscillationBoundedOnPartition partition path oscillation) := by
  constructor
  · intro hK
    refine ⟨hK.isComplete, ?_, ?_⟩
    · obtain ⟨bound, hbound, hrange⟩ := isBounded_pathRange_of_isCompact hK 0
      exact ⟨bound, hbound, fun path hpath t => by
        simpa [Real.dist_eq] using hrange path hpath t⟩
    · intro tolerance htolerance
      obtain ⟨gap, hgap, hpartitions⟩ :=
        exists_uniform_admitsOscillationPartition_of_isCompact_of_pos hK htolerance
      refine ⟨gap, hgap, ?_⟩
      intro path hpath
      obtain ⟨partition, hmesh, oscillation, hoscil, hbound⟩ := hpartitions path hpath
      exact ⟨partition, hmesh, oscillation, hoscil, hbound⟩
  · rintro ⟨hcomplete, ⟨hrange, hpartitions⟩⟩
    obtain ⟨bound, hbound, hpathBound⟩ := hrange
    let rangeSet : Set ℝ := Set.Icc (-bound) bound
    have hrangeSet : IsCompact rangeSet := isCompact_Icc
    have hpathRange : ∀ path ∈ K, ∀ t, path t ∈ rangeSet := by
      intro path hpath t
      exact abs_le.mp (hpathBound path hpath t)
    have htotallyBounded : TotallyBounded K :=
      totallyBounded_of_uniform_admitsOscillationPartition
        ⟨rangeSet, hrangeSet, hpathRange⟩ hpartitions
    exact (isCompact_iff_totallyBounded_isComplete).2 ⟨htotallyBounded, hcomplete⟩

/-- Relative compactness of an arbitrary path family is characterized by
completeness of its closure, uniformly bounded ranges, and uniform
small-oscillation partitions with positive common gaps. This is the closure
form of the finite-partition criterion in Patrick Billingsley,
*Convergence of Probability Measures*, 1st ed., Wiley, 1968, Chapter 3, §14,
Theorem 14.3, p. 116
([scan](https://ru.djvu.online/file/vaaIHv9IWlVeK)); the partition condition
expresses his modulus $w'_f(\delta)$ through a common positive cell gap. -/
theorem isCompact_closure_iff_isComplete_closure_rangeBounded_uniformAdmitsOscillationPartition
    {K : Set (CadlagPath unitInterval ℝ)} :
    IsCompact (closure K) ↔
      IsComplete (closure K) ∧
        ((∃ bound : ℝ, 0 ≤ bound ∧ ∀ path ∈ K, ∀ t, |path t| ≤ bound) ∧
          ∀ tolerance > 0, ∃ gap > 0, ∀ path ∈ K,
            ∃ partition : OscillationPartition, gap < partition.mesh ∧
              ∃ oscillation < tolerance,
                OscillationBoundedOnPartition partition path oscillation) := by
  constructor
  · intro hK
    refine ⟨hK.isComplete, ?_, ?_⟩
    · obtain ⟨bound, hbound, hrange⟩ := isBounded_pathRange_of_isCompact hK 0
      exact ⟨bound, hbound, fun path hpath t => by
        simpa [Real.dist_eq] using hrange path (subset_closure hpath) t⟩
    · intro tolerance htolerance
      obtain ⟨gap, hgap, hpartitions⟩ :=
        exists_uniform_admitsOscillationPartition_of_isCompact_of_pos hK htolerance
      refine ⟨gap, hgap, ?_⟩
      intro path hpath
      exact hpartitions path (subset_closure hpath)
  · rintro ⟨hcomplete, ⟨hrange, hpartitions⟩⟩
    obtain ⟨bound, hbound, hpathBound⟩ := hrange
    let rangeSet : Set ℝ := Set.Icc (-bound) bound
    have hrangeSet : IsCompact rangeSet := isCompact_Icc
    have hpathRange : ∀ path ∈ K, ∀ t, path t ∈ rangeSet := by
      intro path hpath t
      exact abs_le.mp (hpathBound path hpath t)
    have htotallyBounded : TotallyBounded K :=
      totallyBounded_of_uniform_admitsOscillationPartition
        ⟨rangeSet, hrangeSet, hpathRange⟩ hpartitions
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htotallyBounded.closure, hcomplete⟩

end Skorokhod

end
