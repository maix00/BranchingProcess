/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.Block
import BranchProc.Probability.Process.RandomWalk.Path.Block.Corridor.Measure
import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.Basic
import BranchProc.Probability.Process.RandomWalk.Path.Corridor.Horizontal.Core
import BranchProc.Probability.Sequence.IID.Basic
import BranchProc.Probability.Process.RandomWalk.Path.Block.Corridor.FiniteBridge
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Bridge.Events

namespace BranchProc
/-!
# Source corridor cells and finite bridge geometry

## Internal proof declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.SourceBridgeCenter`:
  the one-use subtype of interior centers used for the finite cover in
  equation (34).

The definitions and lemmas used by `Bridge/Lemmas/Comparison.lean` are:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.sourcePrefixCell`: blocks whose partial sums stay in $(-s,s)$ and whose
  normalized endpoint lies in $(x-r,x+r)$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.sourceBridgeCell`: blocks whose partial sums stay in
  $((-1-x)s,(1-x)s)$ and whose normalized endpoint lies in
  $(y-x-r,y-x+r)$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_sourceFiniteCenterCover`: for $0<r<2$, a finite family of centers
  in $(-1,1)$ has radius-$r$ intervals covering $[-1,1]$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.measurableSet_sourcePrefixCell` and `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.measurableSet_sourceBridgeCell`:
  both block-cell events are measurable.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.sourceBridge_glue`: a prefix cell and its translated bridge cell imply
  membership in the terminal-left endpoint corridor event.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.sourceFiniteBridgeGeometry_of_centerCover`: the finite center cover and
  endpoint-margin inequalities construct the corresponding
  `FiniteBridgeGeometry` for the source base and endpoint events.

The concrete cells encode equation (34), Theorem 3, Section 4, p. 764 of the
1974 Russian original by A. A. Mogul'skii, “Small deviations in the sample
function space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974),
755–765; English translation, “Small Deviations in a Space of Trajectories,”
*Theory of Probability and Its Applications* 19(4) (1975), 726–736, DOI
10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

/-- Interior centers for the finite cover in the equation-(34) comparison. -/
abbrev SourceBridgeCenter := {x : ℝ // -1 < x ∧ x < 1}

/-- Prefix cells for Mogul'skii's equation (34), Theorem 3, Section 4, p. 764
of the 1974 Russian original cited at the top of this file: the prefix stays
in the unit corridor, and its normalized endpoint lies in the bin around `x`. -/
def sourcePrefixCell (length : ℕ) (scale radius x : ℝ) :
    Set (Fin length → ℝ) :=
  {block | InOpenPartialSumCorridor (-scale) scale block ∧
    Fin.partialSum block (Fin.last length) / scale ∈ Set.Ioo (x - radius) (x + radius)}

/-- The source bridge cell starts its increments at zero, but its corridor is
translated by the chosen prefix center. -/
def sourceBridgeCell (length : ℕ) (scale radius x y : ℝ) :
    Set (Fin length → ℝ) :=
  {block | InOpenPartialSumCorridor ((-1 - x) * scale) ((1 - x) * scale) block ∧
    Fin.partialSum block (Fin.last length) / scale ∈
      Set.Ioo (y - x - radius) (y - x + radius)}

lemma exists_sourceFiniteCenterCover
    {radius : ℝ} (hradius : 0 < radius) (hradiusTwo : radius < 2) :
    ∃ F : Finset SourceBridgeCenter,
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        ∃ x ∈ F, z ∈ Set.Ioo (x.1 - radius) (x.1 + radius) := by
  let W : SourceBridgeCenter → Set ℝ := fun x =>
    Set.Ioo (x.1 - radius) (x.1 + radius)
  have hopen : ∀ x : SourceBridgeCenter, IsOpen (W x) := fun _ => isOpen_Ioo
  have hcover : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ x : SourceBridgeCenter, W x := by
    intro z hz
    let q : ℝ := 1 - radius / 2
    have hqpos : 0 < q := by dsimp [q]; linarith
    have hqle : q ≤ 1 := by dsimp [q]; linarith
    have hzabs : |z| ≤ 1 := abs_le.mpr hz
    have hxabs : |q * z| < 1 := by
      calc
        |q * z| = q * |z| := abs_mul q z ▸ by rw [abs_of_pos hqpos]
        _ ≤ q := mul_le_of_le_one_right hqpos.le hzabs
        _ < 1 := by dsimp [q]; linarith
    have hxmem : -1 < q * z ∧ q * z < 1 := abs_lt.mp hxabs
    let x : SourceBridgeCenter := ⟨q * z, hxmem⟩
    have hclose : |z - x.1| < radius := by
      have hdiff : z - q * z = (radius / 2) * z := by
        dsimp [q]
        ring
      rw [show z - x.1 = z - q * z by rfl, hdiff]
      calc
        |radius / 2 * z| = radius / 2 * |z| := by
          rw [abs_mul, abs_of_pos (div_pos hradius (by norm_num : (0 : ℝ) < 2))]
        _ ≤ radius / 2 := mul_le_of_le_one_right
          (div_nonneg hradius.le (by norm_num)) hzabs
        _ < radius := by linarith
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change x.1 - radius < z ∧ z < x.1 + radius
    have habs := abs_lt.mp hclose
    constructor <;> linarith
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover W hopen hcover
  refine ⟨F, ?_⟩
  intro z hz
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hF hz)
  obtain ⟨hxin, hxW⟩ := Set.mem_iUnion.mp hx
  exact ⟨x, hxin, by simpa [W] using hxW⟩

/-- The finite source corridor cells are measurable in their product
coordinate sigma algebra. -/
lemma measurableSet_sourcePrefixCell
    (length : ℕ) (scale radius x : ℝ) :
    MeasurableSet (sourcePrefixCell length scale radius x) := by
  rw [show sourcePrefixCell length scale radius x =
      {block | InOpenPartialSumCorridor (-scale) scale block} ∩
        {block | Fin.partialSum block (Fin.last length) / scale ∈
          Set.Ioo (x - radius) (x + radius)} by
    ext block
    rfl]
  exact measurableSet_inOpenPartialSumCorridor (-scale) scale |>.inter <|
    measurableSet_Ioo.preimage (by fun_prop)

lemma measurableSet_sourceBridgeCell
    (length : ℕ) (scale radius x y : ℝ) :
    MeasurableSet (sourceBridgeCell length scale radius x y) := by
  rw [show sourceBridgeCell length scale radius x y =
      {block | InOpenPartialSumCorridor ((-1 - x) * scale) ((1 - x) * scale) block} ∩
        {block | Fin.partialSum block (Fin.last length) / scale ∈
          Set.Ioo (y - x - radius) (y - x + radius)} by
    ext block
    rfl]
  exact measurableSet_inOpenPartialSumCorridor _ _ |>.inter <|
    measurableSet_Ioo.preimage (by fun_prop)

/-- The finite terminal-left cells glue: after a prefix endpoint lies in the bin at
`x`, the shifted bridge stays inside the widened corridor and ends in the
terminal-left endpoint window. -/
lemma sourceBridge_glue
    {n prefixLength bridgeLength : ℕ}
    (hpartition : prefixLength + bridgeLength = n)
    {scale radius ε c b x y : ℝ}
    (hscale : 0 < scale) (hradius : 0 < radius)
    (h2rε : 2 * radius < ε)
    (h2rc : 2 * radius < y - c) (h2rb : 2 * radius < b - y)
    (increment : ℕ → ℝ)
    (hprefix : Combinatorics.Sequence.blockCoordinates 0 prefixLength increment ∈
      sourcePrefixCell prefixLength scale radius x)
    (hbridge : Combinatorics.Sequence.blockCoordinates prefixLength bridgeLength increment ∈
      sourceBridgeCell bridgeLength scale radius x y) :
    increment ∈ sourceEndpointCorridorEvent scale ε c b n := by
  rcases hprefix with ⟨hpreTube, hpreEnd⟩
  rcases hbridge with ⟨hbridgeTube, hbridgeEnd⟩
  have hpreEnd' :
      AdditivePath.displacement prefixLength increment / scale ∈
        Set.Ioo (x - radius) (x + radius) := by
    simpa [RandomWalk.partialSum_blockCoordinates,
      AdditivePath.blockSum_eq_displacement_natAdd] using hpreEnd
  have hbridgeEnd' :
      AdditivePath.blockSum prefixLength bridgeLength increment / scale ∈
        Set.Ioo (y - x - radius) (y - x + radius) := by
    simpa [RandomWalk.partialSum_blockCoordinates] using hbridgeEnd
  have hpartial (k : Fin n) :
      -(1 + ε) * scale < AdditivePath.displacement (k + 1) increment ∧
        AdditivePath.displacement (k + 1) increment < (1 + ε) * scale := by
    by_cases hk : (k : ℕ) + 1 ≤ prefixLength
    · have hidx : (k : ℕ) < prefixLength := by omega
      have h := hpreTube ⟨(k : ℕ) + 1, by omega⟩
      have hsum := RandomWalk.partialSum_blockCoordinates 0 increment
        (⟨(k : ℕ) + 1, by omega⟩ : Fin (prefixLength + 1))
      have hsum' : AdditivePath.displacement (k + 1) increment =
          Fin.partialSum
            (Combinatorics.Sequence.blockCoordinates 0 prefixLength increment)
              ⟨(k : ℕ) + 1, by omega⟩ := by
        rw [hsum]
        simp [AdditivePath.blockSum_eq_displacement_natAdd]
      have hsum'' : AdditivePath.displacement (k + 1) increment =
          AdditivePath.blockSum 0 (k + 1) increment := by
        rw [AdditivePath.blockSum_eq_displacement_natAdd]
        simp
      rw [hsum'']
      constructor <;> nlinarith [h.1, h.2, hscale, hradius, h2rε]
    · have hk' : prefixLength < (k : ℕ) + 1 := by omega
      have hrem : (k : ℕ) + 1 = prefixLength + ((k : ℕ) + 1 - prefixLength) := by omega
      have hremPos : 0 < (k : ℕ) + 1 - prefixLength := by omega
      have hjlt : (k : ℕ) + 1 - prefixLength - 1 < bridgeLength := by omega
      let j : Fin bridgeLength := ⟨(k : ℕ) + 1 - prefixLength - 1, hjlt⟩
      have hjval : j.val + 1 = (k : ℕ) + 1 - prefixLength := by
        dsimp [j]
        omega
      have hbridgeAt := hbridgeTube j.succ
      have hdisp : AdditivePath.displacement (k + 1) increment =
          AdditivePath.displacement prefixLength increment +
            AdditivePath.blockSum prefixLength (j.val + 1) increment := by
        rw [hrem, AdditivePath.displacement_add_eq_add_blockSum]
        rw [hjval]
      have hbridgeAt' :
          (-1 - x) * scale < AdditivePath.blockSum prefixLength (j.val + 1) increment ∧
            AdditivePath.blockSum prefixLength (j.val + 1) increment < (1 - x) * scale := by
        have hsum := RandomWalk.partialSum_blockCoordinates prefixLength increment j.succ
        rw [hsum] at hbridgeAt
        simpa [hjval] using hbridgeAt
      have hprelo := hpreEnd'.1
      have hprehi := hpreEnd'.2
      have hblo : (-1 - x) * scale <
          AdditivePath.blockSum prefixLength (j.val + 1) increment := by
        exact hbridgeAt'.1
      have hbhi : AdditivePath.blockSum prefixLength (j.val + 1) increment <
          (1 - x) * scale := by
        exact hbridgeAt'.2
      have hpreloRaw : (x - radius) * scale <
          AdditivePath.displacement prefixLength increment :=
        (lt_div_iff₀ hscale).mp hprelo
      have hprehiRaw : AdditivePath.displacement prefixLength increment <
          (x + radius) * scale :=
        (div_lt_iff₀ hscale).mp hprehi
      rw [hdisp]
      constructor
      · nlinarith [hpreloRaw, hblo, h2rε]
      · nlinarith [hprehiRaw, hbhi, h2rε]
  have hendpoint : AdditivePath.displacement n increment / scale ∈ Set.Ioc c b := by
    have hsum : AdditivePath.displacement n increment =
        AdditivePath.displacement prefixLength increment +
          AdditivePath.blockSum prefixLength bridgeLength increment := by
      rw [← hpartition, AdditivePath.displacement_add_eq_add_blockSum]
    have hsumDiv : AdditivePath.displacement n increment / scale =
        AdditivePath.displacement prefixLength increment / scale +
          AdditivePath.blockSum prefixLength bridgeLength increment / scale := by
      rw [hsum, add_div]
    rw [hsumDiv]
    have hlo := hpreEnd'.1
    have hhi := hpreEnd'.2
    have hblo := hbridgeEnd'.1
    have hbhi := hbridgeEnd'.2
    constructor
    · nlinarith [hlo, hblo, h2rc]
    · nlinarith [hhi, hbhi, h2rb]
  constructor
  · intro k
    have hk := hpartial k
    change -(1 / 2 : ℝ) * (2 * (1 + ε) * scale) <
        AdditivePath.displacement (k + 1) increment ∧
      AdditivePath.displacement (k + 1) increment <
        (1 - (1 / 2 : ℝ)) * (2 * (1 + ε) * scale)
    constructor <;> nlinarith [hk.1, hk.2]
  · exact hendpoint


/-- A terminal-left-specific finite cover of unit-corridor prefix endpoints gives the
finite-cell geometry required in equation (34). -/
noncomputable def sourceFiniteBridgeGeometry_of_centerCover
    (F : Finset SourceBridgeCenter)
    (radius : ℝ)
    (hFcover : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      ∃ x ∈ F, z ∈ Set.Ioo (x.1 - radius) (x.1 + radius))
    (scale : ℕ → ℝ) (bridgeLength : ℕ → ℕ)
    (ε c b y : ℝ)
    (hscale : ∀ n, 0 < scale n)
    (hbridgeLe : ∀ n, bridgeLength n ≤ n)
    (hradius : 0 < radius)
    (h2rε : 2 * radius < ε)
    (h2rc : 2 * radius < y - c) (h2rb : 2 * radius < b - y) :
    ProbabilityTheory.RandomWalk.FiniteBridgeGeometry SourceBridgeCenter F
      (fun n => n - bridgeLength n) bridgeLength
      (fun n => sourceBaseCorridorEvent (scale n) n)
      (fun n => sourceEndpointCorridorEvent (scale n) ε c b n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n x => sourcePrefixCell (n - bridgeLength n) (scale n) radius x.1
  · exact fun n x => sourceBridgeCell (bridgeLength n) (scale n) radius x.1 y
  · intro n x hx
    exact measurableSet_sourcePrefixCell _ _ _ _
  · intro n x hx
    exact measurableSet_sourceBridgeCell _ _ _ _ _
  · intro n increment hincrement
    change InOpenHorizontalTube (1 / 2) (2 * scale n) n increment at hincrement
    let m := n - bridgeLength n
    have hmle : m ≤ n := Nat.sub_le _ _
    have hprefixTube : InOpenHorizontalTube (1 / 2) (2 * scale n) m increment := by
      intro k
      have hk := hincrement ⟨k, lt_of_lt_of_le k.isLt hmle⟩
      exact hk
    have hsumBounds : ∀ k : Fin m,
        -scale n < AdditivePath.displacement (k + 1) increment ∧
          AdditivePath.displacement (k + 1) increment < scale n := by
      intro k
      have hk := hprefixTube k
      change -(1 / 2 : ℝ) * (2 * scale n) < _ ∧
        _ < (1 - (1 / 2 : ℝ)) * (2 * scale n) at hk
      constructor <;> nlinarith
    have hprefixCorridor : InOpenPartialSumCorridor (-scale n) (scale n)
        (Combinatorics.Sequence.blockCoordinates 0 m increment) := by
      apply (ProbabilityTheory.RandomWalk.inOpenPartialSumCorridor_iff_succ
        (neg_neg_of_pos (hscale n)) (hscale n)
        (Combinatorics.Sequence.blockCoordinates 0 m increment)).2
      intro k
      have hk := hsumBounds k
      have hsum := RandomWalk.partialSum_blockCoordinates 0 increment k.succ
      have hsum' : Fin.partialSum
          (Combinatorics.Sequence.blockCoordinates 0 m increment) k.succ =
          AdditivePath.displacement (k + 1) increment := by
        rw [hsum, AdditivePath.blockSum_eq_displacement_natAdd]
        simp
      rw [hsum']
      exact hk
    have hprefixEndpoint :
        Fin.partialSum (Combinatorics.Sequence.blockCoordinates 0 m increment)
          (Fin.last m) / scale n ∈ Set.Icc (-1) 1 := by
      have hlast : Fin.partialSum
          (Combinatorics.Sequence.blockCoordinates 0 m increment) (Fin.last m) =
            AdditivePath.displacement m increment := by
        rw [RandomWalk.partialSum_blockCoordinates,
          AdditivePath.blockSum_eq_displacement_natAdd]
        simp
      rw [hlast]
      by_cases hm : m = 0
      · rw [hm]
        simp [AdditivePath.displacement]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        have hlastBound : AdditivePath.displacement m increment ∈
            Set.Ioo (-scale n) (scale n) := by
          have hk := hsumBounds ⟨m - 1, by omega⟩
          have hindex : m - 1 + 1 = m := by omega
          rw [hindex] at hk
          exact hk
        constructor
        · have hlo : -1 < AdditivePath.displacement m increment / scale n :=
            (lt_div_iff₀ (hscale n)).2 (by nlinarith [hlastBound.1])
          exact hlo.le
        · have hhi : AdditivePath.displacement m increment / scale n < 1 :=
            (div_lt_iff₀ (hscale n)).2 (by nlinarith [hlastBound.2])
          exact hhi.le
    obtain ⟨x, hxF, hxbin⟩ := hFcover
      (Fin.partialSum
        (Combinatorics.Sequence.blockCoordinates 0 m increment) (Fin.last m) / scale n)
      hprefixEndpoint
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxF, ?_⟩⟩
    change Combinatorics.Sequence.blockCoordinates 0 m increment ∈
      sourcePrefixCell m (scale n) radius x.1
    exact ⟨hprefixCorridor, hxbin⟩
  · intro n x hx increment hpair
    rcases hpair with ⟨hpre, hbridge⟩
    have hpartition : (n - bridgeLength n) + bridgeLength n = n :=
      Nat.sub_add_cancel (hbridgeLe n)
    exact sourceBridge_glue hpartition (hscale n) hradius h2rε h2rc h2rb
      increment hpre hbridge


end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
