/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Basic
public import BranchProc.Topology.Order.RightContinuous

namespace BranchProc

/-!
# Range conditions for càdlàg paths

## Public declarations

- `BranchProc.CadlagPath.rangeIn`: the subset of paths whose values satisfy
  `∀ t, path t ∈ range`.
- `BranchProc.IsRightContinuous.range_subset_of_dense`: if `D` is dense, contains `⊤`, and a
  right-continuous path maps `D` into a closed set `S`, then `Set.range f ⊆ S`.

The path-set definition does not depend on a topology on the space of paths.
The dense-time result is supplied by `Topology.Order.RightContinuous`;
it uses right continuity and closedness of the target set.
The extension statement is
\[
  D\text{ dense},\quad \top\in D,\quad S\text{ closed},\quad
  f(D)\subseteq S,\quad f\text{ right-continuous}
  \quad\Longrightarrow\quad f(T)\subseteq S.
\]
-/

@[expose] public section

open _root_.Filter
open scoped _root_.Topology

namespace CadlagPath

variable {T E : Type*} [PartialOrder T] [TopologicalSpace T]
  [TopologicalSpace E]

/-- Càdlàg paths whose values all lie in a specified state-space set. -/
def rangeIn (range : Set E) : Set (CadlagPath T E) :=
  {path | ∀ t, path t ∈ range}

end CadlagPath

end
