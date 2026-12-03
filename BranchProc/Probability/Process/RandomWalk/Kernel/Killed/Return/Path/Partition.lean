/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.Basic

namespace BranchProc

/-!
# Equal-block path interpretation of interval return kernels

## Public declarations

For positive block count and block length, the public theorem
`returnKernel_Icc_apply_univ_mul_eq_blockCorridors_endsIn` identifies a
return-kernel mass after `blocks * length` steps with the IID probability that
all points in every block stay in the outer interval and the final endpoint
lies in the return interval.

Writing `\(S_n=\sum_{i<n}\xi_i\)`, the identity is
`\(K_{[a,b],[c,d]}^{NL}(x,\Omega)=
\mathbb P_{iid}\{\forall j<N,\forall k\le L,\ x+S_{jL+k}\in[a,b],\
x+S_{NL}\in[c,d]\}\)`,
for `\(N=blocks\)` and `\(L=length\)` with positive values and
`\(x\in[a,b]\cap[c,d]\)`.
-/

open _root_.MeasureTheory _root_.Set

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- A killed real walk run for `blocks * length` steps and restricted to an
inner endpoint interval is exactly the equal-block outer-corridor event with
that endpoint constraint. -/
theorem returnKernel_Icc_apply_univ_mul_eq_blockCorridors_endsIn
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {outerLower outerUpper returnLower returnUpper initial : ℝ}
    (hinitialOuter : initial ∈ Set.Icc outerLower outerUpper)
    (hinitialReturn : initial ∈ Set.Icc returnLower returnUpper)
    {blocks length : ℕ} (hblocks : 0 < blocks) (hlength : 0 < length) :
    returnKernel ν
        (Set.Icc outerLower outerUpper) measurableSet_Icc
        (Set.Icc returnLower returnUpper) measurableSet_Icc
        (blocks * length)
        ⟨initial, hinitialReturn⟩ Set.univ =
      iidSequenceLaw ν {increment |
        (∀ j < blocks, ∀ k ≤ length,
          initial + AdditivePath.displacement (j * length + k) increment ∈
            Set.Icc outerLower outerUpper) ∧
        initial + AdditivePath.displacement (blocks * length) increment ∈
          Set.Icc returnLower returnUpper} := by
  rw [returnKernel_apply_univ_eq_staysIn_endsIn]
  congr 1
  ext increment
  change (StaysIn (Set.Icc outerLower outerUpper) (blocks * length)
      initial increment ∧
    initial + AdditivePath.displacement (blocks * length) increment ∈
      Set.Icc returnLower returnUpper) ↔ _
  rw [staysIn_Icc_iff_inClosedInterval
    outerLower outerUpper (blocks * length) initial
    hinitialOuter increment]
  rw [inClosedInterval_mul_iff_forall_block
    hblocks hlength outerLower outerUpper initial increment]
  rfl

end ProbabilityTheory.RandomWalk
