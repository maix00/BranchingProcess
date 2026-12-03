module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Insert

public import BranchProc.Order.Interval.RationalGrid.Basic
public import BranchProc.Order.Interval.RationalGrid.Interval
public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval

open BranchProc

@[expose] public section

open _root_.BranchProc.UniformGrid

/-! Regression tests for finite rational grids beyond a fixed interval. -/

example :
    ∃ grid : UniformGrid ℝ,
      ∃ index : ({-2, 3} : Finset ℚ) → grid.Index,
        ∀ q, (q.1 : ℝ) = grid.point (index q) := by
  exact RationalGrid.exists_uniformGrid_of_finset _

example :
    ∃ grid : UniformGrid ℝ,
      ∃ index : (∅ : Finset ℚ) → grid.Index,
        ∀ q, (q.1 : ℝ) = grid.point (index q) := by
  exact RationalGrid.exists_uniformGrid_of_finset _

example : ∃ grid : UniformGrid ℝ, grid.left = 0 ∧ grid.right = 1 := by
  let coordinates : Finset RationalCoordinate.UnitInterval :=
    {⟨0, by norm_num⟩, ⟨(1 / 3 : ℚ), by
      constructor
      · exact div_nonneg (by norm_num) (by norm_num)
      · exact (div_le_one (by norm_num : (0 : ℚ) < 3)).2 (by norm_num)⟩,
      ⟨1, by norm_num⟩}
  obtain ⟨grid, hleft, hright, _, _⟩ :=
    RationalGrid.exists_uniformGrid_of_intervalFinset
      (left := 0) (right := 1) (by norm_num) coordinates
  exact ⟨grid, by simpa using hleft, by simpa using hright⟩
