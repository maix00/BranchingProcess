module

public import BranchProc.Topology.Order.DyadicUnitInterval

open BranchProc

@[expose] public section

open _root_.BranchProc.UniformGrid

example (k : ℕ) :
    UniformGrid.IsRefinement
      (DyadicGrid.grid (-3 : ℚ) 5 (by norm_num) k)
      (DyadicGrid.grid (-3 : ℚ) 5 (by norm_num) (k + 1)) :=
  DyadicGrid.isRefinement_succ (-3 : ℚ) 5 (by norm_num) k

example : Dense DyadicGrid.unitPoints :=
  DyadicGrid.dense_unitPoints

#print axioms BranchProc.DyadicGrid.isRefinement_succ
#print axioms BranchProc.DyadicGrid.point_lift
#print axioms BranchProc.DyadicGrid.countable_unitPoints
#print axioms BranchProc.DyadicGrid.dense_unitPoints
